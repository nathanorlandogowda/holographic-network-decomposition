# Decomposing networks into extremal rays of the holographic entropy cone

Manuscript, Lean 4 file and verification code for results on the two network decomposition conjectures of
Cui, Hayden, He, Headrick, Stoica and Walter, *Bit threads and holographic monogamy*, Commun. Math. Phys. 376
(2020), [doi:10.1007/s00220-019-03510-8](https://doi.org/10.1007/s00220-019-03510-8), arXiv:1808.05234.

> *Preprint, not peer reviewed.* Version 1.1 replaces the v1.0 manuscript with a revised manuscript (SIAM format)
> and corrects an overclaim in v1.0; see "Changes in v1.1" below.

## Results

Convention: as in Cui et al., *n* is the number of terminals, so the cone C_5 has 20 extremal rays
(10 Bell pairs, 5 four-partite perfect tensors, 5 weighted stars).

| Claim | Status |
|---|---|
| Conjecture 1 (n = 4): every four-terminal network decomposes entropy-additively into six Bell-pair subnetworks and one perfect-tensor subnetwork; the decomposition is computable by a linear program | PROVEN (by hand, Section 3); arithmetic steps checked in Lean |
| Conjecture 2, entropy-additive reading, fails for every n >= 5 (network H_9: 9 vertices, 13 unit edges; sharp capacity threshold 4/3; also after subdivision and in the normal form of Cui et al.) | PROVEN (by hand, Sections 4-5); face and capacity lemmas checked in Lean over any ordered commutative ring; cut values checked exhaustively |
| Hence the entropy-additive form holds if and only if n <= 4 | PROVEN |
| Conjecture 2, literal reading (only capacities add up): true for every n; every network with a nonzero cut function splits into at most n(n-1)/2 Bell-pair subnetworks | PROVEN (by hand, Section 6); construction checked by two separate scripts in `code/literal_reading/` |
| Smallest enlargement of H_9's capacities that allows a decomposition is 1/12; all 13 single-edge deletions decompose | COMPUTED (exact rational checks); the bound t >= 1/12 is proved |

## Changes in v1.1

- v1.0 claimed that Conjecture 2 "holds if and only if n <= 4" without qualification. Cui et al.'s definition of
  a decomposition only requires the capacities to add up. Under that literal reading H_9 decomposes (for example
  into four Bell-pair subnetworks), so the counterexample refutes only the entropy-additive reading. v1.1 states
  both readings, proves that the literal reading always holds (with Bell pairs only), and claims only what is proved.
- New: capacity obstruction for decompositions with capacities summing to at most c, robustness under the normal
  form of Cui et al., path certificates for every bipartition at the threshold, a figure of the threshold split.
- Honest Lean scope: the flow-theoretic parts of the n = 4 proof (Papernov-Seymour, flow decomposition,
  compactness) are proved in the manuscript only.

## Repository structure

- `paper/holographic_network_decomposition.tex`, `.pdf`, `siamart1116.cls`: the manuscript.
- `lean/NetworkDecomposition.lean`: core Lean 4.36.0, no external libraries, no `sorry`, standard axioms.
- `code/verify_network_decomposition.py`: the original verification suite (v1.0).
- `code/certificates/`: exact-rational checks of the decompositions and of every path certificate printed in the
  manuscript (`check_tex_certs.py` parses the LaTeX source).
- `code/literal_reading/`: two separately written exact checks of the Bell-pair construction for the literal reading, and a hand-built edge case.
- `code/independent_verifier/`: a separately written verifier (exact rationals; HiGHS LPs whose solutions are
  rechecked exactly) with its outputs and report.

## Reproducing

```powershell
cd lean; lean NetworkDecomposition.lean; cd ..
cd code/certificates; python -I certs.py; python -I check_tex_certs.py ../../paper/holographic_network_decomposition.tex; cd ../..
cd code/literal_reading; python -I literal_decomp.py; python -I check_literal_independent.py 1 1000; python -I hand_case.py; cd ../..
cd code/independent_verifier; python -I v12.py; python -I v2.py; python -I v3.py; python -I v3b.py; python -I v4.py; python -I v5.py
```

The verifier needs `scipy` (HiGHS). No proof in the manuscript depends on a linear program.

## AI use

Gemini Neon (Google) and Claude Opus 5.5 / Sonnet 5.5 (Anthropic) assisted with the search, the proofs, drafting,
the verification code and internal review. The author directed the work, reviewed it and takes full
responsibility for the content.

## License

MIT.
