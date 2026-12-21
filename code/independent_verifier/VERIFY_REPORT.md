# VERIFY_REPORT (independent verifier; own code in this folder: lib.py graphs.py v12.py v2.py v3.py v3b.py v4.py v5.py)
Method: exact Fractions for all entropies/witness checks (brute force over all vertex subsets); HiGHS LP with lazy cut generation for the
decomposability LP, every LP solution rationalised and rechecked exactly. 20 rays of the n=5 cone: Bell(10), PT4(5), Star(2,1,1,1,1)(5); each
confirmed to satisfy all SA+MMI instances and to have tight-constraint rank 14 (extreme).

## SUMMARY
1 G9: PASS   2 H9(d): PASS   3a PASS 3b PASS 3c PASS   4 PASS (restricted ray sets, see caveat)   5 PASS

## out_item1.txt
```
G9 entropies (mask->S): {1: '3', 2: '3', 3: '6', 4: '3', 5: '6', 6: '6', 7: '3'}
S(i)= ['3', '3', '3', '3']  S(ij) all six= ['6', '6', '6', '6', '6', '6']
I3= -6  w_r= 3  all pairwise MI zero: True
distinct edge-disjoint 4-spider edge-sets: 112
spider-packing LP optimum (float): 2.0000000000000004
exact dual cert (y=1/2 on 4 hub edges, sum= 2 ) covers all spiders: True
witness spiders: 12  total weight 2  max edge load 1  hub loads ['1', '1', '1', '1']  cube loads set ['2/3']
walk-packing LP optimum (float): 2.666666666666667  8/3= 2.6666666666666665  lambda: [ 0.5     0.6667  0.5     1.     -0.    ]
min total walk length from each center: {4: 6, 5: 6, 6: 6, 7: 6, 8: 8} -> dual y=1/6 on all 16 edges gives bound 16/6 = 8/3
 center 4 flow to opposite terminal 3 = 2/3 (need 2/3)
 center 5 flow to opposite terminal 2 = 2/3 (need 2/3)
 center 6 flow to opposite terminal 1 = 2/3 (need 2/3)
 center 7 flow to opposite terminal 0 = 2/3 (need 2/3)
walk witness: total weight 8/3 max load 1 min load 1 all loads==1: True
```
## out_item2.txt
```
d=1: entropy vector matches (2,2,2,1,3) additive on all 15 bipartitions: True
d=4/3: entropy vector matches (2,2,2,1,3) additive on all 15 bipartitions: True
d=2: entropy vector matches (2,2,2,1,3) additive on all 15 bipartitions: True
d=13/10: entropy vector matches (2,2,2,1,3) additive on all 15 bipartitions: True
d=1 table (T mask->S): {1: '2', 2: '2', 3: '4', 4: '2', 5: '4', 6: '4', 7: '4', 8: '1', 9: '3', 10: '3', 11: '5', 12: '3', 13: '5', 14: '5', 15: '3'}
U1 [0, 1, 5] delta = ['06', '17', '45', '58']
U2 [0, 2, 6] delta = ['05', '27', '46', '68']
U3 [1, 2, 7] delta = ['15', '26', '47', '78']
W0 [0, 4, 5, 6] delta = ['15', '26', '47', '58', '68']
W1 [1, 4, 5, 7] delta = ['05', '27', '46', '58', '78']
W2 [2, 4, 6, 7] delta = ['06', '17', '45', '68', '78']
d=4/3: c1+c2==c_d: True
  c1 -> r1 S==target on all 15 bipartitions: True >=: True
  c2 -> r2 S==target on all 15 bipartitions: True >=: True
d=3/2: c1+c2==c_d: True
  c1 -> r1 S==target on all 15 bipartitions: True >=: True
  c2 -> r2 S==target on all 15 bipartitions: True >=: True
d=2: c1+c2==c_d: True
  c1 -> r1 S==target on all 15 bipartitions: True >=: True
  c2 -> r2 S==target on all 15 bipartitions: True >=: True
d=5: c1+c2==c_d: True
  c1 -> r1 S==target on all 15 bipartitions: True >=: True
  c2 -> r2 S==target on all 15 bipartitions: True >=: True
d=1.3 same recipe:
  c1 S==target on all 15 bipartitions: True >=: True
  c2 S==target on all 15 bipartitions: False >=: False
t*=1/12 witness: max_e (c1+c2)/c = 13/12
  c1 >= r1? S==target on all 15 bipartitions: False >=: True
  c2 -> r2 S==target on all 15 bipartitions: True >=: True
```
## out_item3ac.txt
```
20 rays: all satisfy SA+MMI, each has tight-constraint rank 14 (extreme): True  count 20
== (a) H9(1) and deletions
H9(1): t*=0.083333333 ~ 1/12 | NOT decomposable; witness at t=1/12 exact recheck=OK
  delete edge 05: t*=0.000000000 ~ 0 | decomposable; exact rational recheck=OK; rays={'Bell14': '1/2', 'Bell24': '1/2', 'PT4(omit0)': '1/2', 'PT4(omit3)': '1/2', 'Star2(heavy4)': '1/2'}
  delete edge 06: t*=0.000000000 ~ 0 | decomposable; exact rational recheck=OK; rays={'Bell14': '1/2', 'Bell24': '1/2', 'PT4(omit0)': '1/2', 'PT4(omit3)': '1/2', 'Star2(heavy4)': '1/2'}
  delete edge 15: t*=0.000000000 ~ 0 | decomposable; exact rational recheck=OK; rays={'Bell04': '1/2', 'Bell24': '1/2', 'PT4(omit1)': '1/2', 'PT4(omit3)': '1/2', 'Star2(heavy4)': '1/2'}
  delete edge 17: t*=0.000000000 ~ 0 | decomposable; exact rational recheck=OK; rays={'Bell04': '1/2', 'Bell24': '1/2', 'PT4(omit1)': '1/2', 'PT4(omit3)': '1/2', 'Star2(heavy4)': '1/2'}
  delete edge 26: t*=0.000000000 ~ 0 | decomposable; exact rational recheck=OK; rays={'Bell04': '1/2', 'Bell14': '1/2', 'PT4(omit2)': '1/2', 'PT4(omit3)': '1/2', 'Star2(heavy4)': '1/2'}
  delete edge 27: t*=0.000000000 ~ 0 | decomposable; exact rational recheck=OK; rays={'Bell04': '1/2', 'Bell14': '1/2', 'PT4(omit2)': '1/2', 'PT4(omit3)': '1/2', 'Star2(heavy4)': '1/2'}
  delete edge 45: t*=0.000000000 ~ 0 | decomposable; exact rational recheck=OK; rays={'Bell01': '1/2', 'PT4(omit0)': '1/2', 'PT4(omit1)': '1/2', 'PT4(omit3)': '1'}
  delete edge 46: t*=0.000000000 ~ 0 | decomposable; exact rational recheck=OK; rays={'Bell02': '1/2', 'PT4(omit0)': '1/2', 'PT4(omit2)': '1/2', 'PT4(omit3)': '1'}
  delete edge 47: t*=0.000000000 ~ 0 | decomposable; exact rational recheck=OK; rays={'Bell12': '1/2', 'PT4(omit1)': '1/2', 'PT4(omit2)': '1/2', 'PT4(omit3)': '1'}
  delete edge 85: t*=0.000000000 ~ 0 | decomposable; exact rational recheck=OK; rays={'Bell01': '1/2', 'Bell04': '1/2', 'Bell14': '1/2', 'Bell24': '1/2', 'PT4(omit0)': '1/2', 'PT4(omit1)': '1/2', 'PT4(omit3)': '1/2'}
  delete edge 86: t*=0.000000000 ~ 0 | decomposable; exact rational recheck=OK; rays={'Bell02': '1/2', 'Bell04': '1/2', 'Bell14': '1/2', 'Bell24': '1/2', 'PT4(omit0)': '1/2', 'PT4(omit2)': '1/2', 'PT4(omit3)': '1/2'}
  delete edge 87: t*=0.000000000 ~ 0 | decomposable; exact rational recheck=OK; rays={'Bell04': '1/2', 'Bell12': '1/2', 'Bell14': '1/2', 'Bell24': '1/2', 'PT4(omit1)': '1/2', 'PT4(omit2)': '1/2', 'PT4(omit3)': '1/2'}
  delete edge 38: t*=0.000000000 ~ 0 | decomposable; exact rational recheck=OK; rays={'Bell04': '1/2', 'Bell14': '1/2', 'Bell24': '1/2', 'PT4(omit3)': '3/2'}
== (c) thresholds
H9(d=1): t*=0.083333333 ~ 1/12 | NOT decomposable; witness at t=1/12 exact recheck=OK
H9(d=11/10): t*=0.056910569 ~ 7/123 | NOT decomposable; witness at t=7/123 exact recheck=OK
H9(d=13/10): t*=0.007751938 ~ 1/129 | NOT decomposable; witness at t=1/129 exact recheck=OK
H9(d=4/3): t*=0.000000000 ~ 0 | decomposable; exact rational recheck=OK; rays={'PT4(omit3)': '1', 'Star2(heavy4)': '1'}
H9(d=3/2): t*=0.000000000 ~ 0 | decomposable; exact rational recheck=OK; rays={'PT4(omit3)': '1', 'Star2(heavy4)': '1'}
H9(d=2): t*=0.000000000 ~ 0 | decomposable; exact rational recheck=OK; rays={'PT4(omit3)': '1', 'Star2(heavy4)': '1'}
```
## out_item3b.txt
```
pendant-normalised H9(1), pendant cap=deg(t): |V|=14 |E|=18; entropy vector unchanged: True
   decomposition LP: t*=0.083333333 ~ 1/12 | NOT decomposable; witness at t=1/12 exact recheck=OK
pendant-normalised H9(1), pendant cap=10: |V|=14 |E|=18; entropy vector unchanged: True
   decomposition LP: t*=0.083333333 ~ 1/12 | NOT decomposable; witness at t=1/12 exact recheck=OK
pendant-normalised H9(1), pendant cap=3: |V|=14 |E|=18; entropy vector unchanged: True
   decomposition LP: t*=0.083333333 ~ 1/12 | NOT decomposable; witness at t=1/12 exact recheck=OK
pendant-normalised H9(1), pendant cap=100: |V|=14 |E|=18; entropy vector unchanged: True
   decomposition LP: t*=0.083333333 ~ 1/12 | NOT decomposable; witness at t=1/12 exact recheck=OK
pendant-normalised H9(4/3): t*=0.000000000 ~ 0 | decomposable; exact rational recheck=OK; rays={'PT4(omit3)': '1', 'Star2(heavy4)': '1'}
```
## out_item4.txt
```
n=6: H_10 |V|=10 |E|=14; S(T)=S_H9(T cap [5]) + #Bell(3,A_k) cut for all 31 bipartitions: True
  restricted rays (20 embedded + Bell(3,A_k) k>=5): 21
   t* = 0.08333333333333337 ~ 1/12 (0.0s)
  generous family: all star networks with weights in 0..2: 629 distinct ray-vectors (includes all Bells, PT4s, Star2s, PT6...)
   t* = 0.08333333333333326 ~ 1/12 (0.5s)
n=7: H_11 |V|=11 |E|=15; S(T)=S_H9(T cap [5]) + #Bell(3,A_k) cut for all 63 bipartitions: True
  restricted rays (20 embedded + Bell(3,A_k) k>=5): 22
   t* = 0.08333333333333337 ~ 1/12 (0.1s)
  generous family: all star networks with weights in 0..2: 2010 distinct ray-vectors (includes all Bells, PT4s, Star2s, PT6...)
   t* = 0.08333333333333331 ~ 1/12 (2.6s)
```
## out_item5.txt
```
G9^(5): |V|=9 |E|= 16
G9^(5) (terminals 0,1,2,3,4): t*=0.055555556 ~ 1/18 | NOT decomposable; witness at t=1/18 exact recheck=OK
  paper claims 1/18 = 0.05555555555555555
G10: |V|= 10 |E|= 17 terms [0, 1, 2, 3, 9]
  entropies S(i): ['3', '3', '3', '3']
G10: t*=0.025641026 ~ 1/39 | NOT decomposable; witness at t=1/39 exact recheck=OK
  paper claims 1/39 = 0.02564102564102564
G9^(5) minus {04,14,24} with terminals reordered (0,1,2,4,3): t*=0.083333333 ~ 1/12 | NOT decomposable; witness at t=1/12 exact recheck=OK
```

## CAVEATS
- Item 4: the full ray set of C_6 / C_7 was NOT enumerated. Checked (i) entropy identity S_{H_{n+4}}(T)=S_{H9}(T∩[5])+#Bell(3,A_k) exactly on all bipartitions, (ii) LP over 20 embedded rays + Bell(3,A_k): t*=1/12;
  (iii) LP over a much larger family (all star networks with weights 0..2: 629 vectors at n=6, 2010 at n=7): t*=1/12 >0. Non-star extremal rays of C_6 are not covered.
- Infeasibility claims at t=0 rest on floating HiGHS optimum (t*=1/12, 1/129 etc. well above tolerance) plus an exactly-verified feasible witness at that t; no exact dual certificate was produced for the lower bounds.
- Paper's "H9(d) for d in [1,4/3)": t* values found: d=1:1/12, 11/10:7/123, 13/10:1/129, 4/3:0. Note: nothing in the checks contradicts the paper.
