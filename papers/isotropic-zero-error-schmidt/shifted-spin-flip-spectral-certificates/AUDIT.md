# Audit
Baseline c28a66e4de795c33e34a5f5fb727ba4010426dc2 (prior clipping 027f50c).
- Analytical arbitrary y displacement and rank-clipping proof; established prefix/branch parity inequalities retained.
- Three complete exact interval covers at 32.0001: verify.py Python Fraction 499 nodes; pair.cpp C++ 637 nodes, pair-prefix vertex bound; fixed_tight.cpp conservative C++ 1,903,917 nodes, component endpoint bounds alone. Both C++ programs built with -O3 -std=c++17 -fsanitize=undefined, no sanitizer errors. Every unresolved indivisible box causes failure; all trees close. Numerical optimization for target selection only.
- witness.py exact rational confirmation of S, C, m*, and all three strict mass bounds.
- PDF compiled twice; 2 pages visually inspected, author Ximing Wang / South China University of Technology and metadata verified.
- Parent O/91 provisional unchanged (23/23/18/14/8/5) based on original exact regularized laws and distinct results. This scoped strengthening is not a new O. No Lean, release, external peer review or general endpoint result.

Reproduce:
python3 verify.py
g++ -O3 -std=c++17 -fsanitize=undefined pair.cpp -o /tmp/pair && /tmp/pair
g++ -O3 -std=c++17 -fsanitize=undefined fixed_tight.cpp -o /tmp/fixed && /tmp/fixed
python3 witness.py
bd85f78eabe61af8f72e6a417d390ad1b554fc1af82ffe02db1449388f887daa  paper.tex
3340cff1f7718d3528ef4930668ef2395411f7cb522e700f657d815502d2ccfb  paper.pdf
f40753b3d2d87c2eb2fb8b16453e133b8b4cfa54198a45fad4289a71da751c52  verify.py
2806323b4e854c305478fad032a13b261f5f2e0b40de445a266b701f71ec0adc  pair.cpp
2b111ee230bb368c1524918f8d417e63708eb57b0bc6da5b8de2e5cdc083e23f  fixed_tight.cpp
fe27ce9a3ed764c44e022c58d413171d631671f0b06c7ce8ddb70fdacb75cc00  witness.py
905322c27e32fcebd12b90b4321bb6538b98261522b9b6f328ffce8db0c1e95e  verify.log
