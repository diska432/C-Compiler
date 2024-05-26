#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#include <cctype>
#include <utility>
#include <unordered_map>
#include <vector>
#include <map>
#include <climits>
#include <deque>
#include "wlp4data.h"
#include <functional>
#include <unordered_set>

// using namespace std;
std::unordered_set<std::string>nonterminals;
std::unordered_set<std::string>terminals;

struct pair_hash {
    template <class T1, class T2>
    std::size_t operator () (const std::pair<T1,T2> &p) const {
        auto h1 = std::hash<T1>{}(p.first);
        auto h2 = std::hash<T2>{}(p.second);
        return h1 ^ h2;  
    }
};

struct CFG_Rule {
  std::string LHS;
  std::vector<std::string> RHS;
};

struct Node { 
  // data stored at the node
  CFG_Rule cfgRule;
  std::string data; 
  std::string kind; //kind of token
  std::string type; //type of expression or terminal (int or int*)
  // vector of pointers to child subtrees; could also use smart pointers
  std::vector<Node*> children;
  // constructor for a leaf node
  Node(std::string type_, std::string data_) {
    kind = type_;
    data = data_;
  }
  Node(std::string data) : data(data) {}
  
  // explicit destructor; could also use smart pointers
  ~Node() {
    for( auto &c : children ) { delete c; }
  }

  void print(std::string prefix, std::ostream &out = std::cout) {
    // prints a representation of the tree, with each line indented by the given prefix
    if(nonterminals.find(data) != nonterminals.end()){
        out << data << " ";
        for(int k = 0; k < cfgRule.RHS.size(); k++){
            if(k != cfgRule.RHS.size() - 1){
                out << cfgRule.RHS[k] << " ";   
            } else {
                out << cfgRule.RHS[k];
            }

        }
        out << std::endl;
    } else {
        out << kind << " " <<  data <<  std::endl;
    }
    
    for(int i = 0; i < children.size(); i++){
      if(i != children.size()-1){
        // out << prefix << "|-";
        children[i]->print(prefix , out);
      } else{
        // out << prefix << "'-";
        children[i]->print(prefix , out);
      }
    }
  }

  Node* getChild(std::string str){
    for(int i = 0; i < children.size(); i++){
      if(children[i]->data == str){
        return children[i];
      }
    }
    return nullptr;
  }

  Node* getChild(std::string str, int n){
    int j = 0;
    for(int i = 0; i < children.size(); i++){
      if(children[i]->data == str){
        ++j;
        if(j == n){
          return children[i];
        }
      }
    }
    return nullptr;
  }
};

struct DFA {
  std::unordered_map<std::pair<int, std::string>, int, pair_hash>transitions;
  std::unordered_map<std::pair<int, std::string>, int, pair_hash>reductions;
  std::vector<int> stateStack;
  std::vector<Node*> treeStack;
  std::vector<CFG_Rule> rules;
};

struct Variable {
  std::string name;
  std::string type;
  Variable(){
    type = "undefined";
  }
  Variable(Node* root){
    if(root->cfgRule.LHS == "dcl"){
      if(root->children[0]->children.size() == 1){ //INT
        type = root->children[0]->children[0]->data;  //int
      } else if(root->children[0]->children.size() == 2){ //INT STAR
        type = root->children[0]->children[0]->data;    //int
        type += root->children[0]->children[1]->data;   //int*
      }
      name = root->children[1]->data; //assign name to data (if ID then its a, b...)
    }
  }
};

struct VariableTable {
  std::unordered_map<std::string, Variable>table;
  void Add(Variable var){
    for(auto it: table){
      if(it.first == var.name){
        std::cerr << "ERROR: duplicate variable declaration" << std::endl;
        return;
      }
    }
    table[var.name] = var;
  }
  Variable Get(std::string str){
    if(table.find(str) != table.end()){
      return table[str];
    } else {
      std::cerr << "ERROR: use of undeclared variable" << std::endl;
    }
  }
};

void fillSymbols(Node* root, VariableTable& symbolTable);
void fillSignature(Node *root, std::vector<std::string>&signature, VariableTable &symbolTable);
void checkDclLogic(Node* root);

struct Procedure {
  std::string name;
  std::vector<std::string>signature;
  VariableTable symbolTable;
  Procedure(){
    name = "undefined";
  }
  Procedure(Node* root){
    if(root->cfgRule.LHS == "procedure" ){

      name = root->children[1]->data; //name is whatever ID the procedure has
      //fill signature
      for(int i = 0; i < root->children.size(); i++){
        if(root->children[i]->data == "params" && root->children[i]->children.size() != 0){
          fillSignature(root->children[i]->getChild("paramlist"), signature, symbolTable);
        }
      }
      //fill symbol table
      for(int i = 0; i < root->children.size(); i++){
        if(root->children[i]->data == "dcls"){
          fillSymbols(root->children[i], symbolTable);
        }
      }

      //check logic for dcls 
      for(int i = 0; i < root->children.size(); i++){
        if(root->children[i]->cfgRule.LHS == "dcls"){
          checkDclLogic(root->children[i]);
        }
      }
    } else if(root->cfgRule.LHS == "main"){
      name = root->children[1]->data; //name is wain
      int countDcl = 0;
      //fill signature
      for(int i = 0; i < root->children.size(); i++){
        if(root->children[i]->data == "RPAREN"){
          break;
        }
        if(root->children[i]->data == "dcl"){
          if(root->children[i]->children[0]->children.size() == 1){ //int
            signature.push_back(root->children[i]->children[0]->children[0]->data); //push back int
          } else {
            std::string param = root->children[i]->children[0]->children[0]->data;
            param += root->children[i]->children[0]->children[1]->data; //push back int*
            signature.push_back(param);
          }
          
        }
      }
      if(signature.size() > 1 && signature[1] != "int"){ 
        std::cerr << "ERROR: second dcl in main must derive int" << std::endl;
      }
      
      //fill symbol table
      for(int i = 0; i < root->children.size(); i++){
        if(root->children[i]->data == "dcl"){
            Variable x(root->children[i]);  //call constructor for variable
            symbolTable.Add(x);   //add dcl of params to table
        }
        if(root->children[i]->data == "dcls"){
          fillSymbols(root->children[i], symbolTable); //recursive function to check every dcl child of dcls and fill symbol table
        }
      }
      //check logic for dcls 
      for(int i = 0; i < root->children.size(); i++){
        if(root->children[i]->cfgRule.LHS == "dcls"){
          checkDclLogic(root->children[i]);
        }
      }
    }
  }
};

struct ProcedureTable {
  std::unordered_map<std::string, Procedure>procTable;
  void Add(Procedure proc){
    if(procTable.find(proc.name) != procTable.end()){
      std::cerr << "ERROR: duplicate procedure declaration" << std::endl;
      return;
    }
    procTable[proc.name] = proc;
  }

  Procedure Get(std::string str){
    if(procTable.find(str) != procTable.end()){
      return procTable[str];
    } else {
      std::cerr << "ERROR: use of undeclared procedure" << std::endl;
    }
  }
};

DFA cfgDFA; //global dfa for our cfg
ProcedureTable globalTable; //global procedure table
std::unordered_map<std::string, int>offsetTable; //global offset table
int loopCounter = 1; //global loop counter
bool foundInit = 0; //global bool for finding out if we need to init for new or delete
std::string firstParamMain = ""; //need to find the type of first parameter in main

void DFAprint(std::string in);
void readCFGRules();
void readReductions();
void readTransitions();
void reduceTrees(std::vector<Node*> &treeStack, CFG_Rule cfgRule);
void reduceStates(CFG_Rule cfgRule);
void shift(std::deque<std::pair<std::string, std::string>>&dqTokens, int& err);
void tokensToTrees( std::deque<std::pair<std::string, std::string>>&dqTokens);
void parseLoop(std::deque<std::pair<std::string, std::string>>&dqTokens, int& err);

void collectProcedures(Node* procedures);
void annotateTypes(Node *root, Procedure currentProc);
void checkStatements(Node *root);
void checkTest(Node *root);
void Add(int d, int s, int t);
void Sub(int d, int s, int t);
void Mult(int s, int t);
void Multu(int s, int t);
void Div(int s, int t);
void Divu(int s, int t);
void Mfhi(int d);
void Mflo(int d);
void Lis(int d);
void Slt(int d, int s, int t);
void Sltu(int d, int s, int t);
void Jr(int s);
void Jalr(int s);
void Beq(int s, int t, std::string label);
void Beq(int s, int t, int i);
void Bne(int s, int t, std::string label);
void Bne(int s, int t, int i);
void Lw(int s, int t, int i);
void Sw(int s, int t, int i);
void Word(int i);
void Word(std::string label);
void Label(std::string name);
void push(int s);
void pop(int d);
void pop();
void constant(int c);
void setFP();
void codeGen(Node* root);
void genCodeStatements(Node *root, std::unordered_map<std::string,int>&localOffsetTable);
void genCodeStatement(Node *root, std::unordered_map<std::string,int>&localOffsetTable);
void genCodeLvalue(Node* root, std::string rhs, Node *parent, std::unordered_map<std::string,int>&localOffsetTable);

void genCodeExpr(Node *root, std::unordered_map<std::string,int>&localOffsetTable);
void genCodeTerm(Node *root, std::unordered_map<std::string,int>&localOffsetTable);
void genCodeFactor(Node *root, std::unordered_map<std::string,int>&localOffsetTable);
void genCodeTest(Node *root, std::unordered_map<std::string,int>&localOffsetTable);
void traverseDcls(Node *root, int n, int& count);
void addOffset(Node *root, int n, int count);
void checkifNull(std::string returnLabel);
void countParams(Node *root, int& count);
void pushParams(Node *root, int n, int& count, std::unordered_map<std::string, int>&localOffsetTable);
void addLocalOffset(Node *root, int n, int count, std::unordered_map<std::string,int>&localOffsetTable);
void traverseLocalDcls(Node *root, int n, int& count, std::unordered_map<std::string,int>&localOffsetTable);
void genCodeArglist(Node* root, int& count, std::unordered_map<std::string,int>&localOffsetTable);

int main() {
  try {
    std::string str = "";
    char c;
    while(std::cin.get(c)){
      str += c;
    }
    DFAprint(str);
  } catch(std::runtime_error &e) {
    std::cerr << "ERROR: " << e.what() << "\n";
    return 1;
  }
  return 0;
}

void DFAprint(std::string in){                                                //used to be std::istream &in
  std::string total;
  for(char c: in){
    total += c;
  }
  // cout << total << endl;
  std::map<std::pair<std::string, char>, std::string> mymap;
  char lf = 10, cr = 13, tab = 9, space = 32, dot = 46, zero = 48, comma = 44;
  mymap[{"start", '('}] = "LPAREN!";
  mymap[{"start", ')'}] = "RPAREN!";
  mymap[{"start", '{'}] = "LBRACE!";
  mymap[{"start", '}'}] = "RBRACE!";
  mymap[{"start", '['}] = "LBRACK!";
  mymap[{"start", ']'}] = "RBRACK!";

  mymap[{"start", ','}] = "COMMA!";
  mymap[{"start", ';'}] = "SEMI!";
  mymap[{"start", '+'}] = "PLUS!";
  mymap[{"start", '-'}] = "MINUS!";
  mymap[{"start", '='}] = "BECOMES!";
  mymap[{"start", '*'}] = "STAR!";
  mymap[{"start", '%'}] = "PCT!";
  mymap[{"start", '&'}] = "AMP!";
  mymap[{"start", '!'}] = "excl";
  mymap[{"start", '/'}] = "SLASH!";
  mymap[{"SLASH!", '/'}] = "?COMMENT";

  mymap[{"start", '<'}] = "LT!";
  mymap[{"start", '>'}] = "GT!";
  mymap[{"LT!", '='}] = "LE!";
  mymap[{"GT!", '='}] = "GE!";
  mymap[{"BECOMES!", '='}] = "EQ!";
  mymap[{"excl", '='}] = "NE!";

  mymap[{"start", space}] = "?WHITESPACE";
  mymap[{"start", tab}] = "?WHITESPACE";
  mymap[{"start", lf}] = "?WHITESPACE";
  mymap[{"start", cr}] = "?WHITESPACE";
  mymap[{"start", ' '}] = "?WHITESPACE";
  mymap[{"start", '\t'}] = "?WHITESPACE";
  mymap[{"start", '\n'}] = "?WHITESPACE";

  mymap[{"?WHITESPACE", space}] = "?WHITESPACE";
  mymap[{"?WHITESPACE", tab}] = "?WHITESPACE";
  mymap[{"?WHITESPACE", lf}] = "?WHITESPACE";
  mymap[{"?WHITESPACE", cr}] = "?WHITESPACE";
  mymap[{"?WHITESPACE", ' '}] = "?WHITESPACE";
  mymap[{"?WHITESPACE", '\t'}] = "?WHITESPACE";
  mymap[{"?WHITESPACE", '\n'}] = "?WHITESPACE";
  
  for(int i = 0; i <= 127; i++){
    char c = i;
    if(i != 10 && i != 13){
        mymap[{"?COMMENT", c}] = "?COMMENT";
    }
  }

  for(int i = 0; i <= 9; i++){
    char c = i + 48;
    mymap[{"start", c}] = "NUM!";
    mymap[{"NUM!", c}] = "NUM!";
    mymap[{"ID!", c}] = "ID!";
  }
  for(int i = 0; i < 26; i++){
    char c1 = i + 65;
    char c2 = i + 97;
    mymap[{"start", c1}] = "ID!";
    mymap[{"start", c2}] = "ID!";
    mymap[{"ID!", c1}] = "ID!";
    mymap[{"ID!", c2}] = "ID!";
  }
  std::vector<std::pair<std::string, std::string>>v;
  std::string temp = "",  state = "start";
  for(int i = 0; i < total.size(); i++){
    if(mymap.find({state, total[i]}) != mymap.end()){
      temp += total[i];
      state = mymap[{state, total[i]}];
    } else {
      i--;
      if(state[0] == '?'){
        temp = "";
        state = "start";
      } else if(state[state.size()-1] == '!'){
        std::string token;
        for(char c: state){
          if(c != '!'){
            token += c;
          }
        }
        if(token == "ZERO"){                                        //ZERO token is invalid so have to convert it to DECINT
            token = "DECINT";
        }
        if(token == "ID"){
            if(temp == "int"){
                token = "INT";
            } else if(temp == "wain"){
                token = "WAIN";
            } else if(temp == "if"){
                token = "IF";
            } else if(temp == "else"){
                token = "ELSE";
            } else if(temp == "while"){
                token = "WHILE";
            } else if(temp == "println"){
                token = "PRINTLN";
            } else if(temp == "return"){
                token = "RETURN";
            } else if(temp == "new"){
                token = "NEW";
            } else if(temp == "delete"){
                token = "DELETE";
            } else if(temp == "NULL"){
                token = "NULL";
            }
        }
        v.push_back({token, temp});                                 
        temp = "";
        state = "start";
      } else {
        std::cerr << "ERROR: Simplifed maximal munch failed after not tokenizing from current state: " << state << std::endl;
        return;
      }
    }
  }
  if(temp != "" && state[0] != '?'){                                     //at the end of munching there is still something in temp so we don't really tokenize the last token
    if(state[state.size()-1] != '!'){
      std::cerr << "ERROR: Simplified maximal munch failed after not tokenizing from current state: " << state << std::endl;
      return;
    }
    std::string token = "";
    for(char c: state){                               //add everything to token except for !
      if(c != '!'){
        token += c;
      }
    }
    v.push_back({token, temp});                       //push back to vector a pair of token and temp 
    state = "start";
    temp = "";
  }
  for(int i = 0; i < v.size(); i++){
    if(v[i].first == "NUM"){
        int nonzero = 0;
        while(v[i].second[nonzero] == zero){
            if(nonzero){
                std::cerr << "ERROR: Numeric literal " << v[i].second << " has useless leading zeroes" << std::endl;
                return;
            }
            nonzero++;
        }
        if(nonzero && v[i].second.size() > nonzero){
            std::cerr << "ERROR: Numeric literal " << v[i].second << " has useless leading zeroes" << std::endl;
            return;
        }
        std::string decString = v[i].second.substr(nonzero, v[i].second.size() - nonzero);
        if(decString.size() == 0){                                                   //check if size of nonzero digit is zero so that stoll doesn't throw invalid_arugment
            continue;
        }
        if(decString.size() > 18){                                                   //check for length of nonzero digit string so that stoll doesn't break
            std::cerr << "ERROR: Nummeric literal " << decString << " out of range" << std::endl;
            return;
        }
        long long int decNum = stoll(decString);                                     //convert string decint to long long using stoll
        // cout << "decimal number: " << decNum << endl;
        if(decNum > INT_MAX){                                    //shouldn't be less than INT_MIN or greater than UINT_MAX
            std::cerr << "ERROR: Numeric literal " << decNum << " out of range" << std::endl;
            return;
        }
    }
  }
  std::deque<std::pair<std::string, std::string>>dqTokens;
  for(auto it: v){                                //convert sequence of tokens and lexemes into deque
    dqTokens.push_back(it);
  }

  dqTokens.push_front({"BOF", "BOF"});
  dqTokens.push_back({"EOF", "EOF"});     //augment input adding BOF and EOF tokens into deque of tokens
  readCFGRules();
  readTransitions();
  readReductions();
  cfgDFA.stateStack.push_back(0);  //state stack should initially contain 0 

  std::string terminalString[] = {"BOF", "BECOMES", "COMMA", "ELSE", "EOF", "EQ", "GE", "GT", "ID", "IF", "INT", "LBRACE", "LE", "LPAREN", "LT", "MINUS", "NE", "NUM", "PCT", "PLUS", "PRINTLN", "RBRACE", "RETURN", "RPAREN", "SEMI", "SLASH", "STAR", "WAIN", "WHILE", "AMP", "LBRACK", "RBRACK", "NEW", "DELETE", "NULL"};
  for(int i = 0; i < 35; i++){
    terminals.insert(terminalString[i]);
}
    int err = 0;
    while(dqTokens.size() > 0){
        if(err){
            break;
        }
        parseLoop(dqTokens, err);
    }
    reduceTrees(cfgDFA.treeStack, cfgDFA.rules[0]);
    reduceStates(cfgDFA.rules[0]);
    for(int i = 0; i < cfgDFA.treeStack.size(); i++){
        Node *newnode = cfgDFA.treeStack[i];
        if(newnode->getChild("procedures")){
            collectProcedures(newnode->getChild("procedures"));
        }
    }
    //import print, init, new, delete procedures
    std::cout << ".import print\n"; 
    std::cout << ".import init\n"; 
    std::cout << ".import new\n"; 
    std::cout << ".import delete\n"; 
    //$4 should always be initialized to 4
    std::cout << "lis $4\n";
    std::cout << ".word 4\n";
    //$11 should always be initialized to 1
    std::cout << "lis $11\n";
    std::cout << ".word 1\n";

    if(foundInit){
      
      push(29); //save $29
      push(31); //save $31
      push(1); //push argument in $1 onto stack
      push(2); //save $2
      if(globalTable.procTable["wain"].signature[0] == "int"){
        Add(2,0,0);
      }
      Lis(14); //lis $5
      Word("init");//.word init
      Jalr(14); //jalr $5
      pop(2); // retrieve $2
      pop(1); //retrive argument into $1
      pop(31); //retrieve $31
      pop(29); //retrieve $29
    }
    
    
    // main should always be executed first
    Beq(0, 0, "wain");
    for(int i = 0; i < cfgDFA.treeStack.size(); i++){
        if(cfgDFA.treeStack[i]->getChild("procedures")){
            codeGen(cfgDFA.treeStack[i]->getChild("procedures"));
        }
    }
    //cleanup
    for(int i = 0; i < cfgDFA.treeStack.size(); i++){
        Node *newnode = cfgDFA.treeStack[i];
        delete newnode;
    }
}

void codeGen(Node* root){
    for(int i = 0; i < root->children.size(); i++){
        //look for main procedure
        if(root->children[i]->data == "main"){
            std::cout << "wain:\n";
            int count = 0; //used for counting offset for args i'th arg is 4*(n-i)
            int n = 2; //main always has two parameters
            for(int j = 0; j < root->children[i]->children.size(); j++){
                if(root->children[i]->children[j]->data == "dcl"){
                    if(count == 0){ //push $1 onto stack
                        if(root->children[i]->children[j]->children[1]->type == "int"){
                          firstParamMain = "int";
                        } else {
                          firstParamMain = "int*";
                        }
                        push(1);                     
                    } else if(count == 4){ //push $2 onto stack
                        push(2);
                    }
                    addOffset(root->children[i]->children[j], n, count);
                    count += 4;
                }
            }
            setFP(); //set frame pointer
            for(int j = 0; j < root->children[i]->children.size(); j++){
                if(root->children[i]->children[j]->data == "dcls"){
                    traverseDcls(root->children[i]->children[j], n ,count);
                }
                if(root->children[i]->children[j]->data == "statements"){
                    genCodeStatements(root->children[i]->children[j], offsetTable);
                }
                if(root->children[i]->children[j]->data == "expr"){
                    genCodeExpr(root->children[i]->children[j], offsetTable);
                }
            }
            for(auto it: offsetTable){
              pop();
            }
            Jr(31);
        } else if(root->children[i]->data == "procedure"){
          //output P in font of the procedure label
          std::cout << "P";
          for(int j = 0; j < root->children[i]->children.size(); j++){
            if(root->children[i]->children[j]->kind == "ID"){
              std::cout << root->children[i]->children[j]->data << ":\n";
            }
          }
          int count = 0;
          int n = 0;
          std::unordered_map<std::string, int>localOffsetTable;
          for(int j = 0; j < root->children[i]->children.size(); j++){
            if(root->children[i]->children[j]->data == "params"){
              if(root->children[i]->children[j]->children.size() != 0 && root->children[i]->children[j]->children[0]->data == "paramlist"){
                //n should be the total number of parameters in a procedure
                countParams(root->children[i]->children[j]->children[0], n);
                //fill the local offset table
                pushParams(root->children[i]->children[j]->children[0], n, count, localOffsetTable);
              }
            }
          }
          setFP(); //setup the local frame pointer
          for(int j = 0; j < root->children[i]->children.size(); j++){
              if(root->children[i]->children[j]->data == "dcls"){
                  traverseLocalDcls(root->children[i]->children[j], n, count, localOffsetTable);
              }
              if(root->children[i]->children[j]->data == "statements"){                    
                  genCodeStatements(root->children[i]->children[j], localOffsetTable);
              }
              if(root->children[i]->children[j]->data == "expr"){
                  genCodeExpr(root->children[i]->children[j], localOffsetTable);
              }
          }
          //cleanup the stack
          for(int i = 0; i < localOffsetTable.size() - n; i++){
            pop(); //we should only pop the non-params so pop size - n times
          }
          Jr(31); //jr $31
        } else if(root->children[i]->data == "procedures"){
          codeGen(root->children[i]); //recursive call to generate code for procedures
        }
    }
}

void genCodeStatements(Node *root, std::unordered_map<std::string,int>&localOffsetTable){
    if(root == nullptr || root->children.size() == 0) return; // base case
    for(int i = 0; i < root->children.size(); i++){
        if(root->children[i]->data == "statements"){
            genCodeStatements(root->children[i], localOffsetTable); //recursive call for statements children
        }
    }
    std::string temp = "";
    for(int i = 0; i < root->cfgRule.RHS.size(); i++){
        temp += root->cfgRule.RHS[i];
        if(i != root->cfgRule.RHS.size() - 1){
            temp += " ";
        }
    }
    if(temp == "" || temp == ".EMPTY"){
        return; //shouldn't be possible but just in case we find empty
    } else if(temp == "statements statement"){
        genCodeStatement(root->getChild("statement"), localOffsetTable);
    } 
    
}

void genCodeStatement(Node *root, std::unordered_map<std::string,int>&localOffsetTable){
    std::string temp = "";
    for(int i = 0; i < root->cfgRule.RHS.size(); i++){
        temp += root->cfgRule.RHS[i];
        if(i != root->cfgRule.RHS.size() - 1){
            temp += " ";
        }
    }
    if(temp == "lvalue BECOMES expr SEMI"){
        genCodeLvalue(root->getChild("lvalue"), temp, root, localOffsetTable);
    } else if(temp == "IF LPAREN test RPAREN LBRACE statements RBRACE ELSE LBRACE statements RBRACE"){
        ++loopCounter; //increment loopCounter to generate unique labels
        std::string elselabel = "end" + std::to_string(loopCounter-1);
        std::string endlabel = "endif" + std::to_string(loopCounter-1);
        genCodeTest(root->getChild("test"), localOffsetTable); //generate code for test
        genCodeStatements(root->getChild("statements"), localOffsetTable); //generate code for if statement
        Beq(0, 0, endlabel); //if we get here that means if was already executed so we skip the else part
        std::cout << elselabel << ":" << std::endl;
        genCodeStatements(root->getChild("statements", 2), localOffsetTable); //generate code for else statement
        std::cout << endlabel << ":" << std::endl;
    } else if(temp == "WHILE LPAREN test RPAREN LBRACE statements RBRACE"){
        std::cout << "loop" << loopCounter++ << ":" << std::endl; //output loop counter and post increment
        std::string endlabel = "end" + std::to_string(loopCounter-1);
        std::string looplabel = "loop" + std::to_string(loopCounter-1);
        genCodeTest(root->getChild("test"), localOffsetTable); //generate code for test
        genCodeStatements(root->getChild("statements"), localOffsetTable); //generate code for statement inside the while loop
        Beq(0, 0, looplabel);
        std::cout << endlabel << ":\n";
    } else if(temp == "PRINTLN LPAREN expr RPAREN SEMI"){
      genCodeExpr(root->getChild("expr"), localOffsetTable); //assume $3 now has a value
      
      Add(1, 3, 0); //put the value in $3 into $1 because print expects the value in $1
      push(3);
      push(29); //save $29
      push(31); //save $31
      push(1); //push argument in $1 onto stack
      Lis(5); //lis $5
      Word("print");//.word print
      Jalr(5); //jalr $5
      pop(1); //retrive argument into $1
      pop(31); //retrieve $31
      pop(29); //retrieve $29
      pop(3);
    }else if(temp == "DELETE LBRACK RBRACK expr SEMI"){

      genCodeExpr(root->getChild("expr"), localOffsetTable); //$3 now has 
      Beq(3, 11, "skipDealloc" + std::to_string(loopCounter+1)); //if returned value in $3 is NULL (1) then we skip

      Add(1, 3, 0); //$1 is now the address
      push(29); //save $29
      push(31); //save $31
      push(1); //push argument in $1 onto stack
      Lis(5); //lis $5
      Word("delete");//.word delete
      Jalr(5); //jalr $5
      pop(1); //retrive argument into $1
      pop(31); //retrieve $31
      pop(29); //retrieve $29

      std::cout << "skipDealloc" + std::to_string(loopCounter+1) << ":\n";
      ++loopCounter;
    } 
}

void genCodeLvalue(Node* root, std::string rhs, Node *parent, std::unordered_map<std::string,int>&localOffsetTable){
    std::string temp = "";
    for(int i = 0; i < root->cfgRule.RHS.size(); i++){
        temp += root->cfgRule.RHS[i];
        if(i != root->cfgRule.RHS.size() - 1){
            temp += " ";
        }
    }
    if(temp == "ID" && rhs == "lvalue BECOMES expr SEMI"){
        genCodeExpr(parent->getChild("expr"), localOffsetTable); //code expr from (lvalue BECOMES expr SEMI)
        int offset;
        for(int j = 0; j < root->children.size(); j++){
          if(root->children[j]->kind == "ID"){
            offset = localOffsetTable[root->children[j]->data];
          }
        }
        Sw(29, 3, offset); //sw into $29 with that offset
    } else if(temp == "STAR factor" && rhs == "lvalue BECOMES expr SEMI"){
        genCodeFactor(root->getChild("factor"), localOffsetTable); //code (factor)
        push(3); //push $3 onto stack
        genCodeExpr(parent->getChild("expr"), localOffsetTable); //code (expr from lvalue BECOMES expr SEMI)
        pop(5); //pop from stack into $5
        Sw(5, 3,0); //store $3 at address of $5
    } else if(temp == "LPAREN lvalue RPAREN"){
        genCodeLvalue(root->getChild("lvalue"), rhs, parent, localOffsetTable);
    } else if(temp == "ID" && rhs == "AMP lvalue"){
        int offset;
        for(int j = 0; j < root->children.size(); j++){
          if(root->children[j]->kind == "ID"){
            offset = localOffsetTable[root->children[j]->data];
          }
        }
        constant(offset); //$3 now has offset
        Add(3,29,3); //add $29 to $3 and store in $3
    } else if(temp == "STAR factor" && rhs == "AMP lvalue"){
        genCodeFactor(root->getChild("factor"), localOffsetTable); //AMP STAR factor = &*, so we just generate code for factor
    }
}

void genCodeExpr(Node *root, std::unordered_map<std::string,int>&localOffsetTable){
    std::string temp = "";
    for(int i = 0; i < root->cfgRule.RHS.size(); i++){
        temp += root->cfgRule.RHS[i];
        if(i != root->cfgRule.RHS.size() - 1){
            temp += " ";
        }
    }
    if(temp == "term"){
        genCodeTerm(root->getChild("term"), localOffsetTable);
    } else {
         //generate code for expr child
        genCodeExpr(root->getChild("expr"), localOffsetTable);
        push(3); //before proceeding to term need to push expr onto stack
        genCodeTerm(root->getChild("term"), localOffsetTable);    
        pop(5) ; //pop left expr into $5
        if(temp == "expr PLUS term"){
            if(root->getChild("expr")->type == "int" && root->getChild("term")->type == "int"){
                Add(3,5,3); //add if both are int
            } else if(root->getChild("expr")->type == "int" && root->getChild("term")->type == "int*"){
                Mult(5, 4); //mult $5(expr) by 4
                Mflo(5) ; //mflo $5
                Add(3,5,3); //add the new offset to $3 (term which is int*)
            } else if(root->getChild("expr")->type == "int*" && root->getChild("term")->type == "int"){
                Mult(3, 4); //mult $3(term) by 4
                Mflo(3) ; //mflo $3
                Add(3,5,3); //add the new offset to to $5(expr which is int*) and store it in $3
            }
        } else if(temp == "expr MINUS term"){
            if(root->getChild("expr")->type == "int" && root->getChild("term")->type == "int"){
                Sub(3,5,3); //sub $5 (expr) from $3(term)
            } else if(root->getChild("expr")->type == "int*" && root->getChild("term")->type == "int*"){
                Sub(3, 5, 3); //sub first
                Div(3, 4) ; //div result by 4
                Mflo(3); //store result in $3
            } else if(root->getChild("expr")->type == "int*" && root->getChild("term")->type == "int"){
                Mult(3, 4); //mult $3, $4
                Mflo(3); //mflo $3
                Sub(3, 5, 3); //subtract from $5(expr which is int*) the new offset and store in $3
            }
            
        }
    }  
}

void genCodeTerm(Node *root, std::unordered_map<std::string,int>&localOffsetTable){
    std::string temp = "";
    for(int i = 0; i < root->cfgRule.RHS.size(); i++){
        temp += root->cfgRule.RHS[i];
        if(i != root->cfgRule.RHS.size() - 1){
            temp += " ";
        }
    }
    if(temp == "factor"){
        genCodeFactor(root->getChild("factor"), localOffsetTable);
    } else {
        genCodeTerm(root->getChild("term"), localOffsetTable); //generate code for term child
        push(3); //push the result of term onto stack
        genCodeFactor(root->getChild("factor"), localOffsetTable); //generate code for factor child
        pop(5); //pop the left result off the stack into $5
        if(temp == "term STAR factor"){
            Mult(5, 3); //star stands for mult
            Mflo(3); //result is in $3
        } else if(temp == "term SLASH factor"){
            Div(5, 3); //slash stands for div
            Mflo(3); //result is in $3
        } else if(temp == "term PCT factor"){
            Div(5, 3); //PCT stands for div
            Mfhi(3); //mfhi stores remainder in $3
        }
    } 
}

void genCodeFactor(Node *root, std::unordered_map<std::string,int>&localOffsetTable){
    std::string temp = "";
    for(int i = 0; i < root->cfgRule.RHS.size(); i++){
        temp += root->cfgRule.RHS[i];
        if(i != root->cfgRule.RHS.size() - 1){
            temp += " ";
        }
    }
    if(temp == "ID"){
        for(int i = 0; i < root->children.size(); i++){
            if(root->children[i]->kind == "ID"){
                int offset = localOffsetTable[root->children[i]->data];
                //output offset
                std::cout << "lw $3, " << offset << "($29)\n";
            }
        }
    } else if(temp == "NUM"){
        for(int i = 0; i < root->children.size(); i++){
            if(root->children[i]->kind == "NUM"){
                constant(stoi(root->children[i]->data)); //put the number into $3 with call to constant
            }
        }
    } else if(temp == "LPAREN expr RPAREN"){
        genCodeExpr(root->getChild("expr"), localOffsetTable); //recurse on the expr child
    } else if(temp == "NULL"){
        constant(1); //$3 has a constant 1;
        push(3);    //push $3 onto stack
        pop(5);     //pop top of stack into $5 (value of 1)
        Add(3,5,0); //$0 is always 0, so $3 = $5 (value of 1)
    } else if(temp == "AMP lvalue"){
        genCodeLvalue(root->getChild("lvalue"), temp, root, localOffsetTable);
    } else if(temp == "STAR factor"){
        genCodeFactor(root->getChild("factor"), localOffsetTable);
        Lw(3, 3,0); //lw $3, 0($3)
    } else if(temp == "NEW INT LBRACK expr RBRACK"){
      // if(foundInit == 0){
      //   foundInit = 1;
      //   if(firstParamMain == "int"){
      //     Add(2, 0, 0); //pass the value 0 into $2 if type of first param is int
      //   }
      //   push(29); //save $29
      //   push(31); //save $31
      //   push(1); //push argument in $1 onto stack
      //   push(2); //save $2
      //   Lis(5); //lis $5
      //   Word("init");//.word init
      //   Jalr(5); //jalr $5
      //   pop(2); // retrieve $2
      //   pop(1); //retrive argument into $1
      //   pop(31); //retrieve $31
      //   pop(29); //retrieve $29
      // }

      genCodeExpr(root->getChild("expr"), localOffsetTable); //$3 now has size of the array
      
      
      push(29); //save $29
      push(31); //save $31
      push(1); //push argument in $1 onto stack
      Add(1, 3, 0); //$1 is now size
      Lis(5); //lis $5
      Word("new");//.word new
      Jalr(5); //jalr $5
      pop(1); //retrive argument into $1
      pop(31); //retrieve $31
      pop(29); //retrieve $29

      Bne(3, 0, "calledFromNew"+ std::to_string(loopCounter+1)); //if $3 is zero, the alloc failed, need to change $3 to 1
      checkifNull("calledFromNew"+ std::to_string(loopCounter+1));
      std::cout << "calledFromNew" + std::to_string(loopCounter+1) << ":\n";
    } else if(temp == "ID LPAREN RPAREN"){
      push(29); //save $29
      push(31); //save $31
      int count = 0;
      //every procedure starts with a P
      std::string procName = "P";
      procName += root->children[0]->data;
      Lis(5); //lis $5
      Word(procName); //.word procedure we wanna jump to
      Jalr(5); //jalr($5)
      pop(31); //restore $31
      pop(29); //restore $29
    } else if(temp == "ID LPAREN arglist RPAREN"){
      int count = 0;
      push(29); //save $29
      push(31); //save $31
      genCodeArglist(root->getChild("arglist"), count, localOffsetTable); //generate code for arglist
      //every procedure starts with a P
      std::string procName = "P";
      procName += root->children[0]->data;
      Lis(5); //lis $5
      Word(procName); //.word procedure we wanna jump to
      Jalr(5); //jalr($5)
      while(count){
        //pop all the arguments we pushed;
        pop();
        --count;
      }
      pop(31); //restore $31
      pop(29); //restore $29
    }
}

void genCodeArglist(Node* root, int& count, std::unordered_map<std::string,int>&localOffsetTable){
  if(root == nullptr || root->children.size() == 0) return;
  std::string temp = "";
  for(int i = 0; i < root->cfgRule.RHS.size(); i++){
      temp += root->cfgRule.RHS[i];
      if(i != root->cfgRule.RHS.size() - 1){
          temp += " ";
      }
  }
  if(temp == "expr"){
    genCodeExpr(root->getChild("expr"), localOffsetTable);
    push(3); //push every expr argument
    ++count;
  } else if(temp == "expr COMMA arglist"){
    genCodeExpr(root->getChild("expr"), localOffsetTable);
    push(3); //push every expr  argument
    ++count;
    genCodeArglist(root->getChild("arglist"), count, localOffsetTable);
  }
}

void genCodeTest(Node *root, std::unordered_map<std::string,int>&localOffsetTable){
    std::string temp = "";
    for(int i = 0; i < root->cfgRule.RHS.size(); i++){
        temp += root->cfgRule.RHS[i];
        if(i != root->cfgRule.RHS.size() - 1){
            temp += " ";
        }
    }
    genCodeExpr(root->getChild("expr"), localOffsetTable); //3 has result of left expr
    push(3); //push result of left expr onto stack;
    genCodeExpr(root->getChild("expr", 2), localOffsetTable); //3 now has result of second expr
    pop(5); //pop left expr into 5;
    if(root->getChild("expr")->type == "int"){
      //tried eq and ne backwards let's see what happens
        if(temp == "expr EQ expr"){
            Slt(7, 5, 3); //$7 = 1 if $5 < $3
            Slt(8, 3, 5); //$8 = 1 if $3 < $5
            Add(9, 7, 8); //$9 = $7 + $8
            Bne(9, 0, "end" + std::to_string(loopCounter-1)); //if $9 != 0 we need to end
        } else if(temp == "expr NE expr"){
            Slt(7, 5, 3); //$7 = 1 if $5 < $3
            Slt(8, 3, 5); //$8 = 1 if $3 < $5
            Add(9, 7, 8); //$9 = $7 + $8
            Beq(9, 0, "end" + std::to_string(loopCounter-1)); //if $9 == 0 we need to end
         
        } else if(temp == "expr LT expr"){
            Slt(7, 5, 3) ; //if $5 < $3, then $7 = 1
            Bne(7, 11, "end" + std::to_string(loopCounter-1)); //if $7 != 1 then we branch to corresponding end
        } else if(temp == "expr LE expr"){
            Slt(7, 5, 3); //$7 = 1 if $5 < $3
            Slt(8, 3, 5); //$8 = 1 if $3 < $5
            Add(9, 7, 8); //$9 = $7 + $8
            Bne(9, 0, "check" + std::to_string(loopCounter-1)); //if $9 != 0 we should still check less than
            Beq(0,0, "skip" + std::to_string(loopCounter-1)); //if $9 == 0 we can still loop
            std::cout << "check" + std::to_string(loopCounter-1)<<":";
            Bne(7, 11, "end" + std::to_string(loopCounter-1)); //if $7 != 1 then we end
            std::cout << "skip" + std::to_string(loopCounter-1) << ":";
        } else if(temp == "expr GT expr"){
            Slt(7, 3, 5) ; //if $5 < $3, then $7 = 1
            Bne(7, 11, "end" + std::to_string(loopCounter-1)); //if $7 == 1 then we branch to corresponding end
        } else if(temp == "expr GE expr"){
            Slt(7, 5, 3); //$7 = 1 if $5 < $3
            Slt(8, 3, 5); //$8 = 1 if $3 < $5
            Add(9, 7, 8); //$9 = $7 + $8
            Bne(9, 0, "check" + std::to_string(loopCounter-1)); //if $9 != 0 we should still check less than
            Beq(0,0, "skip" +std::to_string(loopCounter-1)); //if $9 == 0 we can still loop
            std::cout << "check" + std::to_string(loopCounter-1) <<":";
            Bne(8, 11, "end" + std::to_string(loopCounter-1)); //if $5 < $3, then we branch to end
            std::cout << "skip" + std::to_string(loopCounter-1) << ":";
        }
    } else {
        if(temp == "expr EQ expr"){
           Sltu(7, 5, 3); //$7 = 1 if $5 < $3
            Sltu(8, 3, 5); //$8 = 1 if $3 < $5
            Add(9, 7, 8); //$9 = $7 + $8
            Bne(9, 0, "end" + std::to_string(loopCounter-1)); //if $9 != 0 we need to end
        } else if(temp == "expr NE expr"){
            Sltu(7, 5, 3); //$7 = 1 if $5 < $3
            Sltu(8, 3, 5); //$8 = 1 if $3 < $5
            Add(9, 7, 8); //$9 = $7 + $8
            Beq(9, 0, "end" + std::to_string(loopCounter-1)); //if $9 == 0 we need to end
            
            
        } else if(temp == "expr LT expr"){
            Sltu(7, 5, 3) ; //if $5 < $3, then $7 = 1
            Bne(7, 11, "end" + std::to_string(loopCounter-1)); //if $7 != 1 then we branch to corresponding end
        } else if(temp == "expr LE expr"){
            Sltu(7, 5, 3); //$7 = 1 if $5 < $3
            Sltu(8, 3, 5); //$8 = 1 if $3 < $5
            Add(9, 7, 8); //$9 = $7 + $8
            Bne(9, 0, "check" + std::to_string(loopCounter-1)); //if $9 != 0 we should still check less than
            Beq(0,0, "skip" + std::to_string(loopCounter-1)); //if $9 == 0 we can still loop
            std::cout << "check" + std::to_string(loopCounter-1) <<":";
            Bne(7, 11, "end" + std::to_string(loopCounter-1)); //if $7 != 1 then we end
            std::cout << "skip" + std::to_string(loopCounter-1)<< ":";
        } else if(temp == "expr GT expr"){
            Sltu(7, 5, 3) ; //if $5 < $3, then $7 = 1
            Beq(7, 11, "end" + std::to_string(loopCounter-1)); //if $7 == 1 then we branch to corresponding end
        } else if(temp == "expr GE expr"){
            Sltu(7, 5, 3); //$7 = 1 if $5 < $3
            Sltu(8, 3, 5); //$8 = 1 if $3 < $5
            Add(9, 7, 8); //$9 = $7 + $8
            Bne(9, 0, "check" +std::to_string(loopCounter-1)); //if $9 != 0 we should still check less than
            Beq(0,0, "skip" + std::to_string(loopCounter-1)); //if $9 == 0 we can still loop
            std::cout << "check" + std::to_string(loopCounter-1) <<":";
            Beq(7, 11, "end" +std::to_string(loopCounter-1)); //if $5 < $3, then we branch to end
            std::cout << "skip" + std::to_string(loopCounter-1)<< ":";
        }
    }
    
}

void traverseDcls(Node *root, int n, int& count){
    if(root == nullptr || root->children.size() == 0) return; //base case
    for(int i = 0; i < root->children.size(); i++){
        if(root->children[i]->data == "dcls"){
            traverseDcls(root->children[i], n, count); //recursive call for cdls
        }
        if(root->children[i]->data == "dcl" ){
            addOffset(root->children[i], n, count); //add to global offset table
            count += 4; //offset count 
        }
        if(root->children[i]->kind == "NUM"){
            constant(stoi(root->children[i]->data)); //create a constant corresponding to NUM
            push(3); //push 3 because constant is stored in $3
        }
        if(root->children[i]->kind == "NULL"){
            constant(1); //if NULL then store a 1
            push(3); //push 3 because constant is stored in $3
        }
    }
}

void traverseLocalDcls(Node *root, int n, int& count, std::unordered_map<std::string,int>&localOffsetTable){
  if(root == nullptr || root->children.size() == 0) return; //base case
    for(int i = 0; i < root->children.size(); i++){
        if(root->children[i]->data == "dcls"){
            traverseLocalDcls(root->children[i], n, count, localOffsetTable); //recursive call for cdls
        }
        if(root->children[i]->data == "dcl" ){
            addLocalOffset(root->children[i], n, count, localOffsetTable); //add to global offset table
            count += 4; //offset count 
        }
        if(root->children[i]->kind == "NUM"){
            constant(stoi(root->children[i]->data)); //create a constant corresponding to NUM
            push(3); //push 3 because constant is stored in $3
        }
        if(root->children[i]->kind == "NULL"){
            constant(1); //if NULL then store a 1
            push(3); //push 3 because constant is stored in $3
        }
    }
}

void addOffset(Node *root, int n, int count){
  offsetTable[root->children[1]->data] = (4 * n) - count;
}

void countParams(Node *root, int& count){
  if(root == nullptr || root->children.size() == 0) return;
  for(int i = 0; i < root->children.size(); i++){
    if(root->children[i]->data == "paramlist"){
      countParams(root->children[i], count);
    }
  }
  ++count;
}
void pushParams(Node *root, int n, int& count, std::unordered_map<std::string, int>&localOffsetTable){
  if(root == nullptr || root->children.size() == 0) return;
  for(int i = 0; i < root->children.size(); i++){
    if(root->children[i]->data == "dcl"){
      addLocalOffset(root->children[i], n, count, localOffsetTable);
      count += 4;
    } else if(root->children[i]->data == "paramlist"){
      pushParams(root->children[i], n, count, localOffsetTable);
    }
  }
}

void addLocalOffset(Node *root, int n, int count, std::unordered_map<std::string,int>&localOffsetTable){
  localOffsetTable[root->children[1]->data] = (4 *n) - count;
}

// void print(){
//     std::cout << "\n"
//     "print:\n"
//     "sw $4, -4($30)\n"
//     "sw $5, -8($30)\n"
//     "sw $6, -12($30)\n"
//     "sw $7, -16($30)\n"
//     "sw $8, -20($30)\n"
//     "sw $14, -24($30)\n"
//     "sw $11, -28($30)\n"
//     "sw $12, -32($30)\n"
//     "sw $13, -36($30)\n"
//     "sw $20, -40($30)\n"
//     "sw $22, -44($30)\n"
//     "sw $23, -48($30)\n"
//     "sw $24, -52($30)\n"
//     "lis $4\n"
//     ".word 52\n"
//     "sub $30, $30, $4\n"
//     "lis $4\n"
//     ".word 4\n"
//     "lis $5\n"
//     ".word 1     ; $5 = 1\n"
//     "lis $14\n"
//     ".word 10\n"
//     "add $8, $0, $0 ;$8 = counter of chars\n"
//     "add $6, $0, $0 ; initialize $6\n" 
//     "lis $20\n"
//     ".word 0xffff000c    ;output\n"
//     "lis $22\n"
//     ".word 0x0A  ;line feed in $22\n"
//     "lis $23\n"
//     ".word 0x2D ; minus character\n"
//     "lis $24\n"
//     ".word 48\n"
//     "add $11, $3, $0 ;store a copy of $3 into $11\n"
//     "beq $11, $0, printZero \n"
//     "slt $7, $11, $0 ; if ($11 < 0) $7 = 1\n"
//     "beq $7, $5, printMinus ;we print a minus sign in front of digits if $7 = 1\n"
//     "loop:\n"
//         "beq $11, $0, loop2\n"
//         "div $11, $14\n"
//         "mflo $11    ; $11 /= 10\n"
//         "mfhi $12    ; $12 is the remainder \n"
//         ";add $12, $12, $24   ;$12 = ascii character\n"
//         "sw $12, -4($30)\n" 
//         "sub $30, $30, $4\n"
//         "add $6, $6, $5\n"
//         "beq $0, $0, loop\n"
//     "loop2:\n"
//         "beq $6, $0, end\n"
//         "add $30, $30, $4\n"
//         "lw $13, -4($30)\n"
//         "beq $7, $5, setNegative ; if $7 was set to 1, then our values are negative\n"
//     "printchar: \n"
//         "add $13, $13, $24\n"
//         "sw $13, 0($20)\n"
//         "sub $6, $6, $5\n"
//         "beq $0, $0, loop2\n"
//     "end:\n"
//         "sw $22, 0($20)\n"
//         "lis $4\n"
//         ".word 52\n"
//         "add $30, $30, $4\n"
//         "lw $4, -4($30)\n"
//         "lw $5, -8($30)\n"
//         "lw $6, -12($30)\n"
//         "lw $7, -16($30)\n"
//         "lw $8, -20($30)\n"
//         "lw $14, -24($30)\n"
//         "lw $11, -28($30)\n"
//         "lw $12, -32($30)\n"
//         "lw $13, -36($30)\n"
//         "lw $20, -40($30)\n"
//         "lw $22, -44($30)\n"
//         "lw $23, -48($30)\n"
//         "lw $24, -52($30)\n"
//         "jr $31\n"
//     "printZero:\n"
//         "sw $24, 0($20)\n"
//         "beq $0, $0, end\n"
//     "printMinus:\n"
//         "sw $23, 0($20)\n"
//         "beq $0, $0, loop\n"
//     "setNegative:\n"
//         "sub $13, $0, $13    ; $13 = 0  -$13\n"
//         "beq $0, $0, printchar\n";
// }

void parseLoop(std::deque<std::pair<std::string, std::string>>&dqTokens, int& err){
    if(err){
        return;
    }
    int currentTop = cfgDFA.stateStack[cfgDFA.stateStack.size()-1];         //look up the current top of the state stack
    std::string kind = dqTokens.front().first;                              //kind of the the first token in unread input
    
    while(cfgDFA.reductions.find({currentTop,kind}) != cfgDFA.reductions.end()){    //repeat the reduction lookup until we are no longer in a reduce state
        reduceTrees(cfgDFA.treeStack, cfgDFA.rules[cfgDFA.reductions[{currentTop, kind}]]); //passing the rule at index to which reduction points to
        reduceStates(cfgDFA.rules[cfgDFA.reductions[{currentTop, kind}]]);
        currentTop = cfgDFA.stateStack[cfgDFA.stateStack.size()-1];         //look up the current top of the state stack
        kind = dqTokens.front().first;                              //kind of the the first token in unread input
    }
    shift(dqTokens, err);
}   
void readCFGRules(){
  std::stringstream CFG_stream(WLP4_CFG);
  std::string line;
  
  while(std::getline(CFG_stream, line)){
    CFG_Rule newRule;
    if(line == ".CFG"){
      continue;
    }
    std::string lhs = "", rhs = "";
    int i = 0;
    while(i < line.size()){
      if(line[i] == ' '){
        ++i;
        break;
      }
      lhs += line[i];
      i++;
    }
    
    newRule.LHS = lhs;
    nonterminals.insert(lhs);
    while(i < line.size()){
      if(line[i] == ' '){
        newRule.RHS.push_back(rhs);
        rhs = "";
      } else {
        rhs += line[i];
      }
      i++;
    }
    if(rhs != ""){
      newRule.RHS.push_back(rhs);
    }
    cfgDFA.rules.push_back(newRule);
  }
}
void readTransitions(){
  std::stringstream transitions_stream(WLP4_TRANSITIONS);
  
  std::string line;
  while(std::getline(transitions_stream, line)){
    if(line == ".TRANSITIONS"){
      continue;
    }
    std::string initialState, transition, finalState;
    int i = 0;
    while(i < line.size()){
      if(line[i] == ' '){
        ++i;
        break;
      }
      initialState += line[i];
      i++;
    }
    while(i < line.size()){
      if(line[i] == ' '){
        ++i;
        break;
      }
      transition += line[i];
      i++;
    }
    while(i < line.size()){
      finalState += line[i];
      i++;
    }
    cfgDFA.transitions[{stoi(initialState), transition}] = stoi(finalState);
  }
}
void readReductions(){
  std::stringstream reductions_stream(WLP4_REDUCTIONS);
  std::string line;
  while(std::getline(reductions_stream, line)){
    if(line == ".REDUCTIONS"){
      continue;
    }
    std::string initialState, lookahead, rule;
    int i = 0;
    while(i < line.size()){
      if(line[i] == ' '){
        ++i;
        break;
      }
      initialState += line[i];
      i++;
    }
    while(i < line.size()){
      if(line[i] == ' '){
        ++i;
        break;
      }
      rule += line[i];
      i++;
    }
    while(i < line.size()){
      lookahead += line[i];
      i++;
    }
    cfgDFA.reductions[{stoi(initialState), lookahead}] = stoi(rule);
  }
}
void reduceTrees(std::vector<Node*> &treeStack, CFG_Rule cfgRule){
  Node* newnode = new Node(cfgRule.LHS);
  newnode->cfgRule = cfgRule;
  int len = cfgRule.RHS.size();
  if(cfgRule.RHS[0] != ".EMPTY"){
    for(int i = treeStack.size() - len; i < treeStack.size(); i++){
        if(i < 0) continue;
        newnode->children.push_back(treeStack[i]);          //copy the last len trees from the tree stack
    }
    int duplen = len;
    while(duplen){          //pop the last len trees from the stack
        treeStack.pop_back();
        duplen--;
    }
  } 
  
  
  treeStack.push_back(newnode);
}
void reduceStates(CFG_Rule cfgRule){
  int len = cfgRule.RHS.size();
  if(cfgRule.RHS[0] == ".EMPTY"){
    len = 0;
  }
  int duplen = len;
  while(duplen){
    cfgDFA.stateStack.pop_back();
    duplen--;
  }
  
  int topStack = cfgDFA.stateStack[cfgDFA.stateStack.size() - 1]; //look at the current top of the stack;
  std::string lhs = cfgRule.LHS;
  int transition = cfgDFA.transitions[{topStack, lhs}];       //look up the transition from the mapping of transitions
  cfgDFA.stateStack.push_back(transition);                    //add new transition to state stack
}
void shift(std::deque<std::pair<std::string, std::string>>&dqTokens, int& err){
  std::string frontData = dqTokens.front().second;       //node has the first token of unread input
  std::string kind = dqTokens.front().first;
  Node* newnode = new Node(frontData); 
  if(terminals.find(kind) != terminals.end()){
    newnode->kind = kind;
  } 
  cfgDFA.treeStack.push_back(newnode);
  int topStack = cfgDFA.stateStack[cfgDFA.stateStack.size() - 1]; //current top of the state stack
  
  if(cfgDFA.transitions.find({topStack, kind}) != cfgDFA.transitions.end()){
    cfgDFA.stateStack.push_back(cfgDFA.transitions[{topStack, kind}]);
  } else {
    std::cerr << "ERROR: no transition from current " << topStack << " using token of kind " << kind << std::endl;
    err = 1;
    return; 
  }
  dqTokens.pop_front(); //consume first token from unread input
}

//temporary function to check if we can convert tokens to trees
void tokensToTrees(std::deque<std::pair<std::string, std::string>>&dqTokens){
  for(auto it: dqTokens){
    if(it.first == "BOF" || it.first == "EOF"){
        continue;
    }

    Node* newnode = new Node(it.first, it.second);
    cfgDFA.treeStack.push_back(newnode);
    
  }
}
void fillSymbols(Node* root, VariableTable& symbolTable){
  if(root == nullptr) return;
  if(root->data == "dcl"){
    Variable x(root);  //call constructor for variable
    symbolTable.Add(x);   //add dcl of params to table
  }
  //recursive call to fill symbols
  if(root->data == "dcls"){
    for(int i = 0; i < root->children.size(); i++){
      fillSymbols(root->children[i], symbolTable);
    }
  }
}
void fillSignature(Node *root, std::vector<std::string>&signature, VariableTable &symbolTable){
  if(root->data == "paramlist"){
    for(int i = 0; i < root->children.size(); i++){
      if(root->children[i]->data == "dcl"){
        //add variable to symbol table
        Variable x(root->children[i]); 
        symbolTable.Add(x);
        //check for types of these declarations
        if(root->children[0]->children[0]->children.size() == 1){ //int
          std::string type = root->children[0]->children[0]->children[0]->data; //type = int
          signature.push_back(type);
        } else { //int*
          std::string type = root->children[0]->children[0]->children[0]->data;
          type += root->children[0]->children[0]->children[1]->data; //type = int*
          signature.push_back(type);
        }
      }
      if(root->children[i]->data == "paramlist"){
        fillSignature(root->children[i], signature, symbolTable);
      }
    }
  }
}
void fillArglist(Node *root, std::vector<std::string>&arglistTypes){
  if(root->data == "arglist"){
    for(int i = 0; i < root->children.size(); i++){
      if(root->children[i]->data == "expr"){
        arglistTypes.push_back(root->getChild("expr")->type);
      } else if(root->children[i]->data == "arglist"){
        fillArglist(root->children[i], arglistTypes);
      }
    }
  }
}
void collectProcedures(Node* procedures){
  //base case
  if(procedures == nullptr) return;
  
  //procedure or main
  if(procedures->getChild("procedure")){
    Procedure proc(procedures->getChild("procedure"));
    globalTable.Add(proc);
    annotateTypes(procedures->getChild("procedure"), proc);
    //check if return expr has type int
    for(int i = 0; i < procedures->getChild("procedure")->children.size(); i++){
      if(procedures->getChild("procedure")->children[i]->data == "expr" && procedures->getChild("procedure")->children[i]->type != "int"){
        std::cerr << "ERROR: expr in the sequence derived from procedure must have type int" << std::endl;
        return;
      }
    }
    //check all statements and tests in procedure
    for(int i = 0; i < procedures->getChild("procedure")->children.size(); i++){
      if(procedures->getChild("procedure")->children[i]->cfgRule.LHS == "statement"){
        checkStatements(procedures->getChild("procedure")->children[i]);
      } else if(procedures->getChild("procedure")->children[i]->cfgRule.LHS == "test"){
        checkTest(procedures->getChild("procedure")->children[i]);
      }
    }
  } else if(procedures->getChild("main")){
    Procedure proc(procedures->getChild("main"));
    globalTable.Add(proc);
    annotateTypes(procedures->getChild("main"), proc);
    
    //check if return expr has type int
    for(int i = 0; i < procedures->getChild("main")->children.size(); i++){
      if(procedures->getChild("main")->children[i]->data == "expr" && procedures->getChild("main")->children[i]->type != "int"){
        std::cerr << "ERROR: expr in the sequence derived from procedure must have type int" << std::endl;
        return;
      }
    }
    //check all statements and tests in the main procedure
    for(int i = 0; i < procedures->getChild("main")->children.size(); i++){
      if(procedures->getChild("main")->children[i]->cfgRule.LHS == "statements"){
        checkStatements(procedures->getChild("main")->children[i]);
      } else if(procedures->getChild("main")->children[i]->cfgRule.LHS == "test"){
        checkTest(procedures->getChild("main")->children[i]);
      }
    }
  }
  //recursive call if we have more procedures
  if(procedures->getChild("procedures")){
    collectProcedures(procedures->getChild("procedures"));
  }
  
}
void annotateTypes(Node *root, Procedure currentProc){
  //base case
  if(root == nullptr) return;
  //recursively annotate all children for current procedure
  for(int i = 0; i < root->children.size(); i++){
    annotateTypes(root->children[i], currentProc);
  }
  //check if token of id is in the symbolTable of variables
  if(root->kind == "ID"){
    if(currentProc.symbolTable.table.find(root->data) != currentProc.symbolTable.table.end()){
      root->type = currentProc.symbolTable.table[root->data].type; //get type of corresponding variable
      return;
    }
  }
  
 
  if(root->kind == "NUM"){
    root->type = "int";
    return;
  } else if(root->kind == "NULL"){
    root->type = "int*";
    return;
  }

  if(root->cfgRule.LHS == "expr" ){
    std::string temp = "";
    for(int j = 0; j < root->cfgRule.RHS.size(); j++){
      if(j == root->cfgRule.RHS.size()-1){
        temp += root->cfgRule.RHS[j];
      } else {
        temp += root->cfgRule.RHS[j] + " ";
      }
    }
    if(temp == "term"){
      root->type = root->getChild("term")->type;
    } else if(temp == "expr PLUS term"){
      if(root->getChild("expr")->type == "int" && root->getChild("term")->type == "int"){
        root->type = "int";
        return;
      } else if(root->getChild("expr")->type == "int*" && root->getChild("term")->type == "int"){
        root->type = "int*";
        return;
      } else if(root->getChild("expr")->type == "int" && root->getChild("term")->type == "int*"){
        root->type = "int*";
        return;
      } else if(root->getChild("expr")->type == "int*" && root->getChild("term")->type == "int*"){
        std::cerr << "ERROR: cannot add two int* in expr PLUS term" << std::endl;
        root->type = "";
        return;
      } 
    } else if(temp == "expr MINUS term"){
      if(root->getChild("expr")->type == "int*" && root->getChild("term")->type == "int"){
        root->type = "int*";
        return;
      } else if(root->getChild("expr")->type == "int" && root->getChild("term")->type == "int"){
        root->type = "int";
        return;
      } else if(root->getChild("expr")->type == "int" && root->getChild("term")->type == "int*"){
        std::cerr << "ERROR: cannot subtract int* from int in expr MINUS term" << std::endl;
        root->type = "";
        return;
      } else if(root->getChild("expr")->type == "int*" && root->getChild("term")->type == "int*"){
        root->type = "int";
        return;
      } 
    }
  } else if(root->cfgRule.LHS == "factor" ){
    // temp is the derivation (rhs)
    std::string temp = "";
    for(int j = 0; j < root->cfgRule.RHS.size(); j++){
      if(j == root->cfgRule.RHS.size()-1){
        temp += root->cfgRule.RHS[j];
      } else {
        temp += root->cfgRule.RHS[j] + " ";
      }
    }
    if(temp == "LPAREN expr RPAREN"){
      root->type = root->getChild("expr")->type;
      return;
    } else if(temp == "NUM"){
      root->type = "int";
      return;
    } else if(temp == "NULL"){
      root->type = "int*";
      return;
    } else if(temp == "AMP lvalue"){
      //make sure when we get child lvalue we assign types correctly
      for(int j = 0; j < root->getChild("lvalue")->children.size(); j++){
        if(root->getChild("lvalue")->children[j]->data == "lvalue"){
          root->getChild("lvalue")->type = root->getChild("lvalue")->children[j]->type;
        }
      }
      //if lvalue type is not int then we can't & of not int -> we throw error
      if(root->getChild("lvalue")->type != "int"){
        std::cerr << "ERROR: lvalue must be int when preceded by AMP" <<std::endl;
        return;
      }
      root->type = "int*";
    } else if(temp == "STAR factor"){
      if(root->getChild("factor")->type != "int*"){
        std::cerr <<"ERROR: factor STAR factor is not int*" <<std::endl;
        return;
      }
      root->type = "int";
      return;
    } else if(temp == "NEW INT LBRACK expr RBRACK"){
      foundInit = 1;
      if(root->getChild("expr")->type != "int"){
        std::cerr << "ERROR: epxr is not int in NEW INT LBRACK expr RBRACK" << std::endl;
        return;
      }
      root->type = "int*";
      return;
    } else if(temp == "ID LPAREN RPAREN"){
      for(int j = 0; j < root->children.size(); j++){
        if(root->children[j]->kind == "ID"){
          //check for id's lexeme in the table
          if(currentProc.symbolTable.table.find(root->children[j]->data) !=currentProc.symbolTable.table.end()){
            std::cerr << "ERROR: Check that the ID's lexeme is not in the local VariableTable for the current procedure" << std::endl;
            return;
          }
          //check for id in global procedure table
          if(globalTable.procTable.find(root->children[j]->data) == globalTable.procTable.end()){
            std::cerr << "ERROR: didn't find ID in global procedure table, this is undeclared procedure" << std::endl;
            return;
          }
          //check that parameters should be empty
          if(globalTable.procTable[root->children[j]->data].signature.size() > 0){
            std::cerr << "ERROR: procedure with ID of ID LPAREN RPAREN must have empty signature" << std::endl;
            return;
          }
        }
      }
      root->type = "int";
      return;
    } else if(temp == "ID LPAREN arglist RPAREN"){
      //check for arglist
      std::vector<std::string>arglistTypes;
      fillArglist(root->getChild("arglist"), arglistTypes);
      for(int j = 0; j < root->children.size(); j++){
        if(root->children[j]->kind == "ID"){
          //check for id's lexeme in the table
          if(currentProc.symbolTable.table.find(root->children[j]->data) !=currentProc.symbolTable.table.end()){
            std::cerr << "ERROR: Check that the ID's lexeme is not in the local VariableTable for the current procedure" << std::endl;
            return;
          }
          //check for id in global procedure table
          if(globalTable.procTable.find(root->children[j]->data) == globalTable.procTable.end()){
            std::cerr << "ERROR: didn't find ID in global procedure table, this is undeclared procedure" << std::endl;
            return;
          }
          //check that the procedure we are calling has the same amount of parameters as we are trying to pass
          if(globalTable.procTable[root->children[j]->data].signature.size() != arglistTypes.size()){
            std::cerr << "ERROR: arglist doesn't have the same number of params as signature" << std::endl;
            return;
          }
          //check that we pass same parameters as we are supposed into the procedure we are calling
          for(int k = 0; k <globalTable.procTable[root->children[j]->data].signature.size(); k++){
            if(arglistTypes[k] != globalTable.procTable[root->children[j]->data].signature[k]){
              std::cerr << "ERROR: arglist type does not match signature type" << std::endl;
              return;
            }
          }
        }
      }
    
      root->type = "int";
      return;
    } else if(temp == "ID"){
      // factor has the same type as the derived id 
      for(int j = 0; j < root->children.size(); j++){
        if(root->children[j]->kind  == "ID"){
          if(root->children[j]->type== ""){
            std::cerr << "ERROR: the derived ID of factor -> ID must have a type" <<  std::endl;
            return;
          }
          root->type = root->children[j]->type;
          return;
        } 
      }
    }
  } else if(root->cfgRule.LHS == "lvalue" ){
    // temp is rhs (derivation)
    std::string temp = "";
    for(int j = 0; j < root->cfgRule.RHS.size(); j++){
      if(j == root->cfgRule.RHS.size()-1){
        temp += root->cfgRule.RHS[j];
      } else {
        temp += root->cfgRule.RHS[j] + " ";
      }
    }
    if(temp == "ID"){
      //lvalue has the same type as the derived id
      for(int j = 0; j < root->children.size(); j++){
        if(root->children[j]->kind == "ID"){
          if(root->children[j]->type == ""){
            std::cerr << "ERROR: the derived ID of lvalue -> ID must have a type" << std::endl;
            return;
          }
          root->type = root->children[j]->type;
          return;
        }
      }
    } else if(temp == "STAR factor"){
      //we can only dereference pointers
      if(root->getChild("factor")->type != "int*"){
        std::cerr <<"ERROR: lvalue STAR factor is not int*" <<std::endl;
        return;
      }
      root->type = "int";
      return;
    } else if(temp == "LPAREN lvalue RPAREN"){
      //lvalue has the same type as derived lvalue
      root->type = root->getChild("lvalue")->type;
      return;
    }
  } else if(root->cfgRule.LHS == "term"){
    //temp is the derivation (rhs)
    std::string temp = "";
    for(int j = 0; j < root->cfgRule.RHS.size(); j++){
      if(j == root->cfgRule.RHS.size()-1){
        temp += root->cfgRule.RHS[j];
      } else {
        temp += root->cfgRule.RHS[j] + " ";
      }
    }
    if(temp == "factor"){
      //assign derived factor type to current type
      root->type = root->getChild("factor")->type;
      return;
    } else {
      if(root->getChild("term")->type != "int" || root->getChild("factor")->type != "int"){
        std::cerr <<"ERROR: term -> term ... factor does not have type int" << std::endl;
        return;
      }
      root->type = "int";
      return;
    }
  } else if(root->cfgRule.LHS == "test"){
    //check that all comparisons have same types on both sides of the expression
    if(root->getChild("expr")->type != root->getChild("expr", 2)->type  ){
      std::cerr << "ERROR: types in comparison are not equal" << std::endl;
      return;
    }
  }
}
void checkStatements(Node *root){
  // base case 
  if(root->children.size() == 0 || root == nullptr) return;
  std::string temp = "";
  for(int i = 0; i < root->cfgRule.RHS.size(); i++){
    temp += root->cfgRule.RHS[i];
    if(i != root->cfgRule.RHS.size() - 1){
      temp += " "; 
    } 
  }
  //if rhs is statements statement then we need to check both
  if(temp == "statements statement"){
    checkStatements(root->getChild("statements"));
    checkStatements(root->getChild("statement"));
  }
  //recursively call statements to make sure we check every statement
  for(int i = 0; i < root->children.size(); i++){
    if(root->children[i]->data == "statements"){
      checkStatements(root->children[i]);
    } 
  }
  if(temp == "lvalue BECOMES expr SEMI"){
    //check that assignment has the same type
    if(root->getChild("lvalue")->type != root->getChild("expr")->type){
      std::cerr << "ERROR: When statement derives lvalue BECOMES expr SEMI, the derived lvalue and the derived expr must have the same type." << std::endl;
      return;
    }
  } else if(temp == "PRINTLN LPAREN expr RPAREN SEMI"){
    //we can only print integers
    if(root->getChild("expr")->type != "int"){
      std::cerr << "ERROR: When statement derives PRINTLN LPAREN expr RPAREN SEMI, the derived expr must have type int." << std::endl;
      return;
    }
  } else if(temp == "DELETE LBRACK RBRACK expr SEMI"){
    //we can only delete pointers
    if(root->getChild("expr")->type != "int*"){
      std::cerr << "ERROR: When statement derives DELETE LBRACK RBRACK expr SEMI, the derived expr must have type int*." << std::endl;
      return;
    }
  }
}
void checkTest(Node *root){
  //checking if <, >, ==, !=, >=, <= all have the same types on each side 
  if(root->getChild("expr")->type != root->getChild("expr", 2)->type){
    std::cerr << "ERROR: Whenever test directly derives a sequence containing two exprs, they must both have the same type." << std::endl;
    return;
  }
}
void checkDclLogic(Node* root){
  //base case if dcls is empty
  if(root == nullptr || root->children.size() == 0) return;
  //recursively call every dcls child in to make sure we check every declaration
  for(int i = 0; i < root->children.size(); i++){
    if(root->children[i]->data == "dcls"){
      checkDclLogic(root->children[i]);
    }
  }
  if(root->cfgRule.LHS == "dcls"){
    //temp has the the entire derivation (the right hand side of the rule)
    std::string temp = "";
    for(int j = 0; j < root->cfgRule.RHS.size(); j++){
      temp += root->cfgRule.RHS[j];
      if(j != root->cfgRule.RHS.size() - 1){
        temp += " " ;
      }
    }
    //if int is declared make sure the children type only has int
    //if int* is declared then there will be two children "int" and "*"
    if(temp == "dcls dcl BECOMES NUM SEMI"){
      if(root->getChild("dcl")->children[0]->children.size() != 1){
        std::cerr << "ERROR: When dcls derives dcls dcl BECOMES NUM SEMI, the derived dcl must derive a sequence containing a type that derives INT." << std::endl;
      } 
    } else if(temp == "dcls dcl BECOMES NULL SEMI"){
      if(root->getChild("dcl")->children[0]->children.size() != 2){
        std::cerr << "ERROR:When dcls derives dcls dcl BECOMES NULL SEMI, the derived dcl must derive a sequence containing a type that derives INT STAR. " << std::endl;
      }
    }
  }
}

void Add(int d, int s, int t) { 
  std::cout << "add $" << d << ", $" << s << ", $" << t << "\n"; 
}
void Sub(int d, int s, int t){
    std::cout << "sub $" << d << ", $" << s << ", $" << t << "\n"; 
}
void Mult(int s, int t){
    std::cout << "mult $" << s << ", $" << t  << "\n"; 
}
void Multu(int s, int t){
    std::cout << "multu $" << s << ", $" << t  << "\n"; 
}
void Div(int s, int t){
    std::cout << "div $" << s << ", $" << t  << "\n"; 
}
void Divu(int s, int t){
    std::cout << "divu $" << s << ", $" << t  << "\n"; 
}
void Mfhi(int d){
    std::cout << "mfhi $" << d  << "\n"; 
}
void Mflo(int d){
    std::cout << "mflo $" << d  << "\n"; 
}
void Lis(int d){
    std::cout << "lis $" << d  << "\n"; 
}
void Slt(int d, int s, int t) { 
  std::cout << "slt $" << d << ", $" << s << ", $" << t << "\n"; 
}
void Sltu(int d, int s, int t) { 
  std::cout << "sltu $" << d << ", $" << s << ", $" << t << "\n"; 
}
void Jr(int s) { 
  std::cout << "jr $"  << s << "\n"; 
}
void Jalr(int s) { 
  std::cout << "jalr $"  << s << "\n"; 
}
void Beq(int s, int t, std::string label) { 
  std::cout << "beq $" << s << ", $" << t << ", " + label + "\n"; 
}
void Beq(int s, int t, int i) { 
  std::cout << "beq $" << s << ", $" << t << ", " << i << "\n"; 
}
void Bne(int s, int t, std::string label) { 
  std::cout << "bne $" << s << ", $" << t << ", " + label + "\n"; 
}
void Bne(int s, int t, int i) { 
  std::cout << "bne $" << s << ", $" << t << ", " << i << "\n"; 
}
void Lw(int s, int t, int i) { 
  std::cout << "lw $" << t << ", " << i << "($" << s  << ")\n"; 
}
void Sw(int s, int t, int i) { 
  std::cout << "sw $" << t << ", " << i << "($" << s  << ")\n"; 
}
void Word(int i) {
  std::cout << ".word " << i << "\n";
}
void Word(std::string label) {
  std::cout << ".word " + label + "\n";
}
void Label(std::string name) {
  std::cout << name + ":\n";
}
void push(int s){
    std::cout << "sw $" << s << ", -4($30)\n";
    std::cout << "sub $30, $30, $4\n";
}
void pop(int d){
    std::cout << "add $30, $30, $4\n";
    std::cout << "lw $" << d << ", -4($30)\n";
}
void pop(){
    std::cout << "add $30, $30, $4\n"; 
}
void constant(int c){
    std::cout << "lis $3\n";
    std::cout << ".word " << c << "\n";
}
void setFP(){
    std::cout << "sub $29, $30, $4\n" ; 
}
void checkifNull(std::string returnLabel){
  Add(3, 11, 0); //$3 should store 1 if NULL
  Beq(0, 0, returnLabel);
}