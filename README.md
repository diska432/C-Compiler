# C Compiler

This is a compiler for a subset of C language implemented with a **MIPS assembler**. 
It breaks down the input into tokens by using a scanner. 
These tokens are passed to a parser that creates a parse tree. 
The parse tree then goes through a context sensitive analysis to create the final parse tree symbol table.
Next, the symbol table goes to code generation that creates a MIPS Machine language program.
As a result, MIPS program is implemented in **C++** and returned as output.
