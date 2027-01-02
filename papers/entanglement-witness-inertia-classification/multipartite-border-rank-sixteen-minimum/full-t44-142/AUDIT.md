# Exact audit

Previous main 3fb182a3bcaa9d33e049bb15ec0ab1d0eb653be1; earlier original stable-profile source at 50c0a3766c134142f4b68a69b30d20c9b82b501c. Initial stable profile count 16,831 independently verified in the preceding run; new four-base hierarchical refinement 15,203. Exact two-prime 167 nonempty four-cube ideals, 5 reverse checks per prime; inherited six-variable degree census 7,828,353 nonempty ideals, 16,412 keys, independent nested fold byte-identical. Types 224,054, FV moment 36,491, row-filter 524. Python five-chunk global search numbered 105+105+105+105+104 types, 24+6+11+26+12 feasible cases. C++ independent full row-domain search gave precisely the same 79 cases (canonicalized whitespace and sort, complete equality). All B pair counts >=18. Low-pair-only alternative: 32,713 types, 121 rows, 260 FV, 127 locally feasible, 59 row-feasible, zero global cases. The independent rank-hyperplane census uses all cubic spans and includes every higher face with allowed subfaces, so no inference from high-face row coincidence is needed.

The certificate archive includes derived inputs, independent global solver, complete source for the profile and FV sieve, and both exact rank checks. Unzip and run bash cert/reproduce.sh for final decision replay; add --full for regenerating the profile and moment inputs from scratch. The full pipeline was executed stage by stage across the two successive rounds; the extracted final replay checks the complete list and both fields. Initial and refined rank counts are not claims of Lean or external review.

Fresh extracted final replay PASS:

types 524 pair compatible 524 row checks 9922 nodes 64764756 feasible type 53 fv 1591 allrows 1322 full 79 satnodes 64487
p 1000003 nodes 373728 basis 321461 hyperplanes 241851 dot 30956928 max ideal 38 hard 0
34:233412 35:459 36:7665 37:210 38:105 
h 0 26:1 
h 1 26:21 
h 2 26:210 
h 3 26:1330 
h 4 25:5985 
h 5 24:20349 
p 1000033 nodes 373728 basis 321461 hyperplanes 241866 dot 30958848 max ideal 38 hard 0
34:233430 35:456 36:7665 37:210 38:105 
h 0 26:1 
h 1 26:21 
h 2 26:210 
h 3 26:1330 
h 4 25:5985 
h 5 24:20349 
A rank12 >=96, B rank4=32; opposing values give 98+44
TOTAL 107/111; REMAIN 45,46,47,48: EIGHT-VARIABLE SEVEN-LINK
