# Network Decomposition into Extremal Rays of the Holographic Entropy Cone Holds If and Only If n <= 4

This repository contains the self-contained unified manuscript, pure core Lean 4.36.0 formalization, and independent Python verification suite settling both network decomposition conjectures (Conjecture 1 / `discconjn4` and Conjecture 2 / `nconedeconj`) of Cui, Hayden, He, Headrick, Stoica, and Walter (*Commun. Math. Phys.* 376, 2020, [doi:10.1007/s00220-019-03510-8](https://doi.org/10.1007/s00220-019-03510-8), `arXiv:1808.05234`).

**Main Classification (Theorem 1):** Conjecture 2 holds for all finite undirected edge-weighted networks with $n \ge 2$ boundary vertices **if and only if $n \le 4$**.

> *Preprint, not peer reviewed.* This unified manuscript merges and makes self-contained two earlier companion priority preprints archived on Zenodo: `10.5281/zenodo.25471977` ($n = 4$ proof and $G_9$ spider-packing obstruction) and `10.5281/zenodo.25473245` ($n \ge 5$ planar bipartite counterexamples $H_9(d)$ and $H_{n+4}$).

## Verification Status

| Claim | Status | Scope / Companion Evidence |
| --- | --- | --- |
| Universal cut submodularity, posimodularity, minimal-cut disjointness, and MMI (Lemma 1) | `PROVEN BY HAND` / `CHECKED IN LEAN 4` | Proved universally for all finite undirected nonnegative-weighted graphs in Section 2 and `lean/NetworkDecomposition.lean`. |
| Conjecture 1 at $n = 4$: existence, acyclic pairwise flows, boundary subsets (Theorem 2(1), Corollary 1) | `PROVEN BY HAND` / `CHECKED BY COMPUTER` / `CHECKED IN LEAN 4` | Full proof in Section 3 (Papernov–Seymour + conformal path filtering + compactness). Lean formalizes the asymmetric $K_4$ cut identities, peeling invariance, path-filtering bound, and sandwich equality; Python verifies 98 constructive peeling instances (797 steps). |
| Compact $26|E|$-variable polynomial-time LP & rationality at $n = 4$ (Theorem 2(2)) | `PROVEN BY HAND` / `CHECKED BY COMPUTER` | Proved in Section 3; Python verifies all 133 connected Graph Atlas graphs ($n \in \{5, 6\}$), 8 famous graphs, and 20 boundary-subset contractions. |
| $G_9$ $4$-spider packing obstructions: $2 < 3$ (edge-disjoint) and $8/3 < 3$ (center-routed) (Theorem 3) | `PROVEN BY HAND` / `CHECKED IN LEAN 4` / `CHECKED BY COMPUTER` | Proved in Section 4; fully verified in Lean 4 (all 256 cuts, bipartiteness, universal walk lower bound $\ge 6$, explicit optimal packings) and exact rational Python. |
| $H_9(d)$ counterexample ($d \in [1, 4/3)$), $t^*(H_9(1)) = 1/12$, sharp threshold $d = 4/3$, edge-minimality & subdivision invariance (Theorem 4) | `PROVEN BY HAND` / `CHECKED IN LEAN 4` / `CHECKED BY COMPUTER` | Proved in Section 5; Lean proves two-ray face uniqueness, $U/W$-cut identities, and $4 \le 3d$ universally over any linearly ordered commutative ring (including $\mathbb{R}, \mathbb{Q}$), plus exhaustive 255-cut checks of $H_9(1)$ and $d = 4/3$; Python verifies all 13 deletions, subdivision invariance, and $G_9^{(5)}, G_{10}$. |
| Connected planar bipartite counterexamples $H_{n+4}$ for all $n \ge 5$ (Theorem 5, Theorem 1) | `PROVEN BY HAND` / `CHECKED IN LEAN 4` / `CHECKED BY COMPUTER` | Proved in Section 6; Lean formalizes the universal pendant-bridge cut-splitting identity (`pendant_bridge_cut_split`); Python verifies $H_{n+4}$ and independent-boundary subdivisions for $n \in \{6, 7\}$. |
| Half-integrality of $n = 4$ decompositions for integer capacities | `CONJECTURED` / `CHECKED BY COMPUTER` | Open problem (Section 7); holds on 151/151 strictly mixed integer networks in MILP census. |
| Minimum vertex count ($8$ vs. $9$) of an $n = 5$ counterexample | `CONJECTURED` / `CHECKED BY COMPUTER` | Open problem (Section 7); all 965 connected Graph Atlas graphs on $6$ and $7$ vertices decompose with $t^* = 0$. |

### Explicit Lean 4 Scope
`lean/NetworkDecomposition.lean` compiles cleanly under pure core **Lean 4.36.0** with zero external dependencies, zero `sorry`, and standard axioms only (27 verified theorems). It formalizes all universal cut inequalities, algebraic $K_4$ locking/peeling identities, the complete $G_9$ spider-packing analysis, the universal ring-level two-ray face uniqueness and $4 \le 3d$ hub-edge obstruction on $H_9(d)$, all 255-cut checks on $H_9(1)$ and $H_9(4/3)$, and the universal pendant-bridge cut-splitting identity. It does **not** formalize the Papernov–Seymour four-terminus multicommodity flow theorem, conformal flow-to-path decomposition, polytope compactness, or the cone face isomorphism $\mathcal{C}_5 \hookrightarrow \mathcal{C}_n$, each of which is proved in full in the manuscript.

## Repository Structure

- `paper/holographic_network_decomposition.tex` and `paper/holographic_network_decomposition.pdf` — Self-contained manuscript with crossing-free TikZ figures of $G_9$ and $H_9(d)$.
- `lean/NetworkDecomposition.lean` — Combined pure Lean 4.36.0 companion verification (27 theorems).
- `code/verify_network_decomposition.py` — Independent 8-suite exact-rational and LP/MILP verification script.
- `.zenodo.json` — Zenodo archive metadata linking back to the original Cui et al. (2020) paper and both earlier companion priority preprints.

## Reproducing the Verification

```powershell
# 1. Verify all 27 Lean 4 theorems (Lean 4.36.0, zero external packages)
lean lean/NetworkDecomposition.lean

# 2. Run all 8 independent Python verification suites
python code/verify_network_decomposition.py

# 3. Compile the manuscript PDF
tectonic paper/holographic_network_decomposition.tex
```

## AI Disclosure

AI tools were used to assist with the computations, verification code, and drafting. The author takes full responsibility for the content.

## License

MIT License (see `LICENSE`).
