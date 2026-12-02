# ABM validation with Confidence Sets of Nonlinear Models 

## The agent-based model (ABM)

It is the DSK stock-flow-consistent model - Dystopian Schumpeter meeting Keynes Model. 
The implementation was taken from the original authors and adapted for the purpose of calibration.
The original code can be found at https://github.com/CoMoS-SA/Reissl_2025 

The validation needs 1000 parameter configurations simulated 1000 times each. The most relevant changes to the code are optimizations made to run the code faster.
Some of them include:

- Optimized compilation instead of debug compilation.
- Refactoring of loops and how they access memory in the economy dynamics.
- Removal of redundant computations.
- Removal of not used computations.
- More efficient branching for parallelization.

Every change leaves the model's output identical to the published code's, byte for byte. The unit tests compile the original repo's code and compare it to our modified version. A change is accepted only if it is byte-identical (on the same machine). See the docs for more details on the changes and tests of the ABM.

## Built on et_al
The statistical engine of this project is [et_al](https://github.com/AlfredoDiodati/et_al.) nothing general is implemented here. You can think of this repo as only the application of et_al for this task.
