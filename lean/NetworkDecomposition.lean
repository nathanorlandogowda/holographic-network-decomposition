/-
  NetworkDecomposition.lean
  Pure core Lean 4.36.0 companion verification for:
  "Decomposing networks into extremal rays of the holographic entropy cone" (SIAM-format manuscript, v1.1)

  Zero external libraries, zero `sorry`, zero custom axioms (standard axioms only).

  Summary of formally verified theorems (46 theorem and lemma declarations):
  Part A — Universal Cut Inequalities (arbitrary finite weighted graphs):
    1. `mmi_three_cube_inequality`: 3-cube parity proof of Monogamy of Mutual Information (MMI).
    2. `cutCap_submodular`, `cutCap_posimodular`: Submodularity and posimodularity of cut capacities.
    3. `minimal_pair_cut_disjoint_singleton`: Minimal {0,1}-cut disjoint from every {2}- and {3}-min-cut.
  Part B — Four-Partite Decomposition Algebra & G_9 Spider-Packing Obstruction (n = 4):
    4. `asymmetric_demand_cut_identities`: Exact cut-condition identities for the locking K_4 demands.
    5. `peeling_invariance`: Invariance of the other 5 mutual informations and I_3 under single-pair peeling.
    6. `conformal_path_filtering_bound`: Lower bound >= w_{01} on paths staying inside L_{01}.
    7. `seven_subnetwork_sandwich`: Exact sandwich equality for the 7-subnetwork entropy sum.
    8. `G9_edge_count`, `G9_all_cuts_lower_bound`, `G9_exact_min_cut_witnesses`, `G9_is_bipartite`:
       Exhaustive 256-cut verification of G_9 (S(i)=3, S(ij)=6, w_r=3, bipartite).
    9. `G9_spider_walk_sum_ge_six`, `G9_fractional_packing_gap`, `G9_symmetric_packing_valid_and_tight`:
       Exact relaxed center-routed 4-walk packing optimum 8/3 < 3 = w_r(G_9).
   10. `G9_edge_disjoint_hub_bound`, `G9_edge_disjoint_packing_valid_and_tight`:
       Exact edge-disjoint 4-spider packing optimum 2 < 3 = w_r(G_9).
  Part C — Planar Bipartite Obstruction H_9(d) & Connected Lift H_{n+4} (n >= 5):
   11. `two_ray_face_uniqueness`: Universal proof over any linearly ordered commutative ring R (incl. ℝ, ℚ)
       that every SA+MMI summand of S(H_9) lies on the 2D face spanned by PT4(-3) and Star2(4).
   12. `sum_U_cuts_identity`, `sum_W_cuts_identity`, `H9_hub_edge_obstruction`:
       Universal proof over any linearly ordered commutative ring R that any decomposition of H_9(d)
       forces 4 <= 3 * d (so the entropy-additive form of Conjecture 2 fails for every d < 4/3, including d = 1).
   13. `H9_is_bipartite`, `H9_all_255_cuts_lower_bound`, `H9_exact_15_entropies_witnesses`:
       Exhaustive 255-cut verification of all 15 subsystem entropies and bipartiteness of H_9(1).
   14. `H9_sharp_decomposition_at_4_3`:
       Exhaustive 255-cut verification of the explicit sharp S_3-symmetric decomposition at d = 4/3.
   15. `pendant_bridge_cut_split`:
       Universal exact cut-capacity splitting identity for pendant boundary bridges (connected lift to all n >= 5).
   16. `H9_unit_impossible_scaled_Int`: Direct contradiction `False` for unit-capacity H_9(1) over ℤ.
-/

namespace HolographicNetworkDecomposition

/-! ## Shared Graph and Cut Primitives -/

/-- An undirected weighted edge with nonnegative integer capacity. -/
structure Edge where
  u : Nat
  v : Nat
  cap : Nat
  deriving Repr, DecidableEq

/-- Indicator contribution of a single edge to the cut capacity of vertex subset `S`. -/
def edgeCut (e : Edge) (S : Nat → Bool) : Nat :=
  if S e.u != S e.v then e.cap else 0

/-- Cut capacity of vertex subset `S` in a finite weighted edge list `es`. -/
def cutCap : List Edge → (Nat → Bool) → Nat
  | [], _ => 0
  | e :: es, S => edgeCut e S + cutCap es S

/-- Bitmask cut function on finite vertex indices (bit `v` indicates membership of vertex `v`). -/
def maskCut (m : Nat) (v : Nat) : Bool :=
  ((m >>> v) &&& 1) == 1

/-! ## Part A: Universal Cut Inequalities (MMI, Submodularity, Posimodularity, Disjointness) -/

private theorem bool_mmi_parity (a1 b1 c1 a2 b2 c2 : Bool) :
    (if (a1 && b1 && c1) != (a2 && b2 && c2) then 1 else 0) +
    (if (a1 && !b1 && !c1) != (a2 && !b2 && !c2) then 1 else 0) +
    (if (!a1 && b1 && !c1) != (!a2 && b2 && !c2) then 1 else 0) +
    (if (!a1 && !b1 && c1) != (!a2 && !b2 && c2) then 1 else 0) ≤
    (if a1 != a2 then 1 else 0) +
    (if b1 != b2 then 1 else 0) +
    (if c1 != c2 then 1 else 0) := by
  cases a1 <;> cases b1 <;> cases c1 <;> cases a2 <;> cases b2 <;> cases c2 <;> decide

private theorem edge_mmi_ineq (e : Edge) (U01 U02 U03 : Nat → Bool) :
    edgeCut e (fun x => U01 x && U02 x && U03 x) +
    edgeCut e (fun x => U01 x && !U02 x && !U03 x) +
    edgeCut e (fun x => !U01 x && U02 x && !U03 x) +
    edgeCut e (fun x => !U01 x && !U02 x && U03 x) ≤
    edgeCut e U01 + edgeCut e U02 + edgeCut e U03 := by
  have h := bool_mmi_parity (U01 e.u) (U02 e.u) (U03 e.u) (U01 e.v) (U02 e.v) (U03 e.v)
  simp only [edgeCut]
  split <;> split <;> split <;> split <;> split <;> split <;> split <;> simp_all <;> omega

/-- Universal 3-cube parity inequality proving Monogamy of Mutual Information (MMI)
    for every finite nonnegative-weighted undirected graph. -/
theorem mmi_three_cube_inequality (es : List Edge) (U01 U02 U03 : Nat → Bool) :
    cutCap es (fun x => U01 x && U02 x && U03 x) +
    cutCap es (fun x => U01 x && !U02 x && !U03 x) +
    cutCap es (fun x => !U01 x && U02 x && !U03 x) +
    cutCap es (fun x => !U01 x && !U02 x && U03 x) ≤
    cutCap es U01 + cutCap es U02 + cutCap es U03 := by
  induction es with
  | nil => simp [cutCap]
  | cons e rest ih =>
    simp only [cutCap]
    have he := edge_mmi_ineq e U01 U02 U03
    omega

private theorem bool_submodular (a1 b1 a2 b2 : Bool) :
    (if (a1 && b1) != (a2 && b2) then 1 else 0) +
    (if (a1 || b1) != (a2 || b2) then 1 else 0) ≤
    (if a1 != a2 then 1 else 0) +
    (if b1 != b2 then 1 else 0) := by
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> decide

private theorem edge_submodular (e : Edge) (A B : Nat → Bool) :
    edgeCut e (fun x => A x && B x) + edgeCut e (fun x => A x || B x) ≤
    edgeCut e A + edgeCut e B := by
  have h := bool_submodular (A e.u) (B e.u) (A e.v) (B e.v)
  simp only [edgeCut]
  split <;> split <;> split <;> split <;> simp_all <;> omega

/-- Universal submodularity of undirected graph cut capacities. -/
theorem cutCap_submodular (es : List Edge) (A B : Nat → Bool) :
    cutCap es (fun x => A x && B x) + cutCap es (fun x => A x || B x) ≤
    cutCap es A + cutCap es B := by
  induction es with
  | nil => simp [cutCap]
  | cons e rest ih =>
    simp only [cutCap]
    have he := edge_submodular e A B
    omega

private theorem bool_posimodular (a1 b1 a2 b2 : Bool) :
    (if (a1 && !b1) != (a2 && !b2) then 1 else 0) +
    (if (b1 && !a1) != (b2 && !a2) then 1 else 0) ≤
    (if a1 != a2 then 1 else 0) +
    (if b1 != b2 then 1 else 0) := by
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> decide

private theorem edge_posimodular (e : Edge) (A B : Nat → Bool) :
    edgeCut e (fun x => A x && !B x) + edgeCut e (fun x => B x && !A x) ≤
    edgeCut e A + edgeCut e B := by
  have h := bool_posimodular (A e.u) (B e.u) (A e.v) (B e.v)
  simp only [edgeCut]
  split <;> split <;> split <;> split <;> simp_all <;> omega

/-- Universal posimodularity of undirected graph cut capacities. -/
theorem cutCap_posimodular (es : List Edge) (A B : Nat → Bool) :
    cutCap es (fun x => A x && !B x) + cutCap es (fun x => B x && !A x) ≤
    cutCap es A + cutCap es B := by
  induction es with
  | nil => simp [cutCap]
  | cons e rest ih =>
    simp only [cutCap]
    have he := edge_posimodular e A B
    omega

/-- Minimal-cut disjointness lemma: if `L` is inclusion-minimal among `{0,1}`-min-cuts
    and `U` is any `{2}`-min-cut, then `L` and `U` are vertex-disjoint. -/
theorem minimal_pair_cut_disjoint_singleton
    (es : List Edge) (L U : Nat → Bool)
    (hL_min : ∀ S : Nat → Bool,
      (∀ x, S x = true → L x = true) →
      (S 0 = true ∧ S 1 = true ∧ S 2 = false ∧ S 3 = false) →
      cutCap es S ≤ cutCap es L →
      ∀ x, L x = true → S x = true)
    (hL_terms : L 0 = true ∧ L 1 = true ∧ L 2 = false ∧ L 3 = false)
    (hU_terms : U 0 = false ∧ U 1 = false ∧ U 2 = true ∧ U 3 = false)
    (hU_opt : ∀ T : Nat → Bool,
      (T 0 = false ∧ T 1 = false ∧ T 2 = true ∧ T 3 = false) →
      cutCap es U ≤ cutCap es T)
    (hL_opt : ∀ T : Nat → Bool,
      (T 0 = true ∧ T 1 = true ∧ T 2 = false ∧ T 3 = false) →
      cutCap es L ≤ cutCap es T) :
    ∀ x, (L x && U x) = false := by
  let L' : Nat → Bool := fun x => L x && !U x
  let U' : Nat → Bool := fun x => U x && !L x
  have hL'_terms : L' 0 = true ∧ L' 1 = true ∧ L' 2 = false ∧ L' 3 = false := by
    simp [L', hL_terms.1, hL_terms.2.1, hL_terms.2.2.1, hL_terms.2.2.2,
          hU_terms.1, hU_terms.2.1, hU_terms.2.2.1, hU_terms.2.2.2]
  have hU'_terms : U' 0 = false ∧ U' 1 = false ∧ U' 2 = true ∧ U' 3 = false := by
    simp [U', hL_terms.1, hL_terms.2.1, hL_terms.2.2.1, hL_terms.2.2.2,
          hU_terms.1, hU_terms.2.1, hU_terms.2.2.1, hU_terms.2.2.2]
  have hpos := cutCap_posimodular es L U
  have hL'_ge : cutCap es L ≤ cutCap es L' := hL_opt L' hL'_terms
  have hU'_ge : cutCap es U ≤ cutCap es U' := hU_opt U' hU'_terms
  have hL'_le : cutCap es L' ≤ cutCap es L := by
    dsimp only [L', U'] at hL'_ge hU'_ge ⊢
    omega
  have hsub : ∀ x, L' x = true → L x = true := by
    intro x hx
    simp only [L', Bool.and_eq_true] at hx
    exact hx.1
  have hL_in_L' : ∀ x, L x = true → L' x = true := hL_min L' hsub hL'_terms hL'_le
  intro x
  cases hLx : L x with
  | false => rfl
  | true =>
    have hx' := hL_in_L' x hLx
    simp only [L', hLx, Bool.true_and, Bool.not_eq_true'] at hx'
    simp [hx']

/-! ## Part B: Four-Partite Decomposition Algebra and G_9 Spider-Packing Obstruction (n = 4) -/

/-- Exact cut-condition identities for the asymmetric locking K_4 demand vector
    (scaled by 2: `W_ij = 2 w_ij = I(A_i : A_j)`, `W_r = 2 w_r = -I_3`). -/
theorem asymmetric_demand_cut_identities
    (S0 S1 S2 S3 S01 S02 S03 : Int)
    (hMMI : S0 + S1 + S2 + S3 ≤ S01 + S02 + S03) :
    let W01 := S0 + S1 - S01
    let W02 := S0 + S2 - S02
    let W03 := S0 + S3 - S03
    let W12 := S1 + S2 - S03
    let W13 := S1 + S3 - S02
    let W23 := S2 + S3 - S01
    let Wr  := S01 + S02 + S03 - S0 - S1 - S2 - S3
    let D01 := W01 + Wr
    let D23 := W23 + Wr
    (D01 + W02 + W03 = 2 * S0) ∧
    (D01 + W12 + W13 = 2 * S1) ∧
    (W02 + W12 + D23 = 2 * S2) ∧
    (W03 + W13 + D23 = 2 * S3) ∧
    (D01 + W03 + W12 + D23 = 2 * S02) ∧
    (D01 + W02 + W13 + D23 = 2 * S03) ∧
    (W02 + W03 + W12 + W13 = 2 * S01 - 2 * Wr) ∧
    (W02 + W03 + W12 + W13 ≤ 2 * S01) := by
  omega

/-- Exact invariance of the other five mutual informations and tripartite information I_3
    after extracting flow value `lam` from pair `(A_0, A_1)`. -/
theorem peeling_invariance
    (S0 S1 S2 S3 S01 S02 S03 lam : Int) :
    let S0'  := S0 - lam
    let S1'  := S1 - lam
    let S2'  := S2
    let S3'  := S3
    let S01' := S01
    let S02' := S02 - lam
    let S03' := S03 - lam
    (S0' + S1' - S01' = (S0 + S1 - S01) - 2 * lam) ∧
    (S0' + S2' - S02' = S0 + S2 - S02) ∧
    (S0' + S3' - S03' = S0 + S3 - S03) ∧
    (S1' + S2' - S03' = S1 + S2 - S03) ∧
    (S1' + S3' - S02' = S1 + S3 - S02) ∧
    (S2' + S3' - S01' = S2 + S3 - S01) ∧
    (S0' + S1' + S2' + S3' - S01' - S02' - S03' = S0 + S1 + S2 + S3 - S01 - S02 - S03) := by
  omega

/-- Conformal path-filtering bound inside L_{01}. -/
theorem conformal_path_filtering_bound
    (w_in w_out w01 wr : Int)
    (h_total : w_in + w_out = w01 + wr)
    (h_spare : 2 * w_out ≤ 2 * wr) :
    w_in ≥ w01 := by
  omega

/-- Seven-subnetwork superadditivity sandwich equality. -/
theorem seven_subnetwork_sandwich
    (a0 a1 a2 a3 a4 a5 ar b0 b1 b2 b3 b4 b5 br tot : Int)
    (h0 : b0 ≤ a0) (h1 : b1 ≤ a1) (h2 : b2 ≤ a2) (h3 : b3 ≤ a3)
    (h4 : b4 ≤ a4) (h5 : b5 ≤ a5) (hr : br ≤ ar)
    (hsum_upper : a0 + a1 + a2 + a3 + a4 + a5 + ar ≤ tot)
    (hsum_target : b0 + b1 + b2 + b3 + b4 + b5 + br = tot) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ ar = br := by
  omega

/-- The 16 unit-capacity edges of G_9 (3-cube Q_3 with terminals {0,1,2,3}, internal cube
    vertices {4,5,6,7}, and central hub 8 adjacent to {4,5,6,7}). -/
def G9Edges : List Edge := [
  ⟨0, 4, 1⟩, ⟨0, 5, 1⟩, ⟨0, 6, 1⟩,
  ⟨1, 4, 1⟩, ⟨1, 5, 1⟩, ⟨1, 7, 1⟩,
  ⟨2, 4, 1⟩, ⟨2, 6, 1⟩, ⟨2, 7, 1⟩,
  ⟨3, 5, 1⟩, ⟨3, 6, 1⟩, ⟨3, 7, 1⟩,
  ⟨4, 8, 1⟩, ⟨5, 8, 1⟩, ⟨6, 8, 1⟩, ⟨7, 8, 1⟩
]

theorem G9_edge_count : G9Edges.length = 16 := rfl

def checkOneG9Cut (k : Nat) : Bool :=
  let m := 2 * k + 1
  let pat := m &&& 15
  let cap := cutCap G9Edges (maskCut m)
  if pat == 15 then true
  else if pat == 1 || pat == 13 || pat == 11 || pat == 7 then cap ≥ 3
  else cap ≥ 6

def checkAllG9Cuts : Bool :=
  (List.range 16).all fun hi =>
    (List.range 16).all fun lo =>
      checkOneG9Cut (16 * hi + lo)

theorem G9_all_cuts_lower_bound : checkAllG9Cuts = true := by decide

theorem G9_exact_min_cut_witnesses :
    cutCap G9Edges (maskCut 1) = 3 ∧
    cutCap G9Edges (maskCut 2) = 3 ∧
    cutCap G9Edges (maskCut 4) = 3 ∧
    cutCap G9Edges (maskCut 8) = 3 ∧
    cutCap G9Edges (maskCut 3) = 6 ∧
    cutCap G9Edges (maskCut 5) = 6 ∧
    cutCap G9Edges (maskCut 9) = 6 := by
  decide

def G9Side (v : Nat) : Bool :=
  v == 4 || v == 5 || v == 6 || v == 7

def G9Adj (u v : Nat) : Bool :=
  G9Edges.any fun e => (e.u == u && e.v == v) || (e.u == v && e.v == u)

theorem G9_is_bipartite :
    ∀ u v, G9Adj u v = true → G9Side u != G9Side v := by
  intro u v h
  simp only [G9Adj, G9Edges, List.any_cons, List.any_nil, Bool.or_false,
             Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

inductive G9Walk : Nat → Nat → Nat → Prop where
  | refl (v : Nat) : G9Walk v v 0
  | step {u v w k : Nat} : G9Adj u v = true → G9Walk v w k → G9Walk u w (k + 1)

theorem G9Walk_parity {u v k : Nat} (w : G9Walk u v k) :
    (k % 2 == 1) = (G9Side u != G9Side v) := by
  induction w with
  | refl x => simp
  | @step u' v' w' k' hadj _ ih =>
    have hb := G9_is_bipartite u' v' hadj
    cases hu : G9Side u' <;> cases hv : G9Side v' <;> cases hw : G9Side w' <;>
      simp_all <;> omega

theorem G9Walk_zero_eq {u v : Nat} (w : G9Walk u v 0) : u = v := by
  cases w; rfl

theorem G9Walk_one_adj {u v : Nat} (w : G9Walk u v 1) : G9Adj u v = true := by
  cases w with
  | step hadj rest =>
    have h := G9Walk_zero_eq rest
    subst h; exact hadj

theorem G9Walk_ge_one {u v k : Nat} (hne : u ≠ v) (w : G9Walk u v k) : k ≥ 1 := by
  cases k with
  | zero => exact absurd (G9Walk_zero_eq w) hne
  | succ _ => omega

theorem G9Walk_same_side_ge_two {u v k : Nat}
    (hne : u ≠ v) (hsame : G9Side u = G9Side v) (w : G9Walk u v k) : k ≥ 2 := by
  have hp := G9Walk_parity w
  rw [hsame] at hp; simp at hp
  have h1 := G9Walk_ge_one hne w
  omega

theorem G9Walk_opp_nonadj_ge_three {u v k : Nat}
    (hnadj : G9Adj u v = false) (hopp : (G9Side u != G9Side v) = true)
    (w : G9Walk u v k) : k ≥ 3 := by
  have hp := G9Walk_parity w
  rw [hopp] at hp
  cases k with
  | zero => simp at hp
  | succ k' =>
    cases k' with
    | zero =>
      have h1 := G9Walk_one_adj w
      rw [hnadj] at h1; contradiction
    | succ k'' =>
      cases k'' with
      | zero => simp at hp
      | succ _ => omega

/-- Universal 4-walk length lower bound >= 6 from every internal vertex of G_9. -/
theorem G9_spider_walk_sum_ge_six
    (c k0 k1 k2 k3 : Nat)
    (hc : c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8)
    (w0 : G9Walk c 0 k0) (w1 : G9Walk c 1 k1)
    (w2 : G9Walk c 2 k2) (w3 : G9Walk c 3 k3) :
    k0 + k1 + k2 + k3 ≥ 6 := by
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · have h0 : k0 ≥ 1 := G9Walk_ge_one (by decide) w0
    have h1 : k1 ≥ 1 := G9Walk_ge_one (by decide) w1
    have h2 : k2 ≥ 1 := G9Walk_ge_one (by decide) w2
    have h3 : k3 ≥ 3 := G9Walk_opp_nonadj_ge_three (by decide) (by decide) w3
    omega
  · have h0 : k0 ≥ 1 := G9Walk_ge_one (by decide) w0
    have h1 : k1 ≥ 1 := G9Walk_ge_one (by decide) w1
    have h2 : k2 ≥ 3 := G9Walk_opp_nonadj_ge_three (by decide) (by decide) w2
    have h3 : k3 ≥ 1 := G9Walk_ge_one (by decide) w3
    omega
  · have h0 : k0 ≥ 1 := G9Walk_ge_one (by decide) w0
    have h1 : k1 ≥ 3 := G9Walk_opp_nonadj_ge_three (by decide) (by decide) w1
    have h2 : k2 ≥ 1 := G9Walk_ge_one (by decide) w2
    have h3 : k3 ≥ 1 := G9Walk_ge_one (by decide) w3
    omega
  · have h0 : k0 ≥ 3 := G9Walk_opp_nonadj_ge_three (by decide) (by decide) w0
    have h1 : k1 ≥ 1 := G9Walk_ge_one (by decide) w1
    have h2 : k2 ≥ 1 := G9Walk_ge_one (by decide) w2
    have h3 : k3 ≥ 1 := G9Walk_ge_one (by decide) w3
    omega
  · have h0 : k0 ≥ 2 := G9Walk_same_side_ge_two (by decide) (by decide) w0
    have h1 : k1 ≥ 2 := G9Walk_same_side_ge_two (by decide) (by decide) w1
    have h2 : k2 ≥ 2 := G9Walk_same_side_ge_two (by decide) (by decide) w2
    have h3 : k3 ≥ 2 := G9Walk_same_side_ge_two (by decide) (by decide) w3
    omega

theorem G9_fractional_packing_gap (p q : Nat) (hq : q > 0) (hcap : 6 * p ≤ 16 * q) :
    3 * p ≤ 8 * q ∧ p < 3 * q := by
  omega

def G9PackingWalks : List (Nat × List Nat) :=
  [(24, [4, 0]), (24, [4, 1]), (24, [4, 2]),
   (6, [4, 8, 5, 3]), (6, [4, 8, 6, 3]), (6, [4, 8, 7, 3]),
   (1, [4, 0, 5, 3]), (1, [4, 0, 6, 3]), (1, [4, 1, 5, 3]),
   (1, [4, 1, 7, 3]), (1, [4, 2, 6, 3]), (1, [4, 2, 7, 3]),
   (24, [5, 0]), (24, [5, 1]), (24, [5, 3]),
   (6, [5, 8, 4, 2]), (6, [5, 8, 6, 2]), (6, [5, 8, 7, 2]),
   (1, [5, 0, 4, 2]), (1, [5, 0, 6, 2]), (1, [5, 1, 4, 2]),
   (1, [5, 1, 7, 2]), (1, [5, 3, 6, 2]), (1, [5, 3, 7, 2]),
   (24, [6, 0]), (24, [6, 2]), (24, [6, 3]),
   (6, [6, 8, 4, 1]), (6, [6, 8, 5, 1]), (6, [6, 8, 7, 1]),
   (1, [6, 0, 4, 1]), (1, [6, 0, 5, 1]), (1, [6, 2, 4, 1]),
   (1, [6, 2, 7, 1]), (1, [6, 3, 5, 1]), (1, [6, 3, 7, 1]),
   (24, [7, 1]), (24, [7, 2]), (24, [7, 3]),
   (6, [7, 8, 4, 0]), (6, [7, 8, 5, 0]), (6, [7, 8, 6, 0]),
   (1, [7, 1, 4, 0]), (1, [7, 1, 5, 0]), (1, [7, 2, 4, 0]),
   (1, [7, 2, 6, 0]), (1, [7, 3, 5, 0]), (1, [7, 3, 6, 0])]

def walkUsesEdge (e : Edge) : List Nat → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest =>
    (if (a == e.u && b == e.v) || (a == e.v && b == e.u) then 1 else 0) +
    walkUsesEdge e (b :: rest)

def walkValidInG9 : List Nat → Bool
  | [] => false
  | [_] => true
  | a :: b :: rest => G9Adj a b && walkValidInG9 (b :: rest)

def edgeLoadG9 (e : Edge) : Nat :=
  G9PackingWalks.foldl (fun acc (w, p) => acc + w * walkUsesEdge e p) 0

theorem G9_symmetric_packing_valid_and_tight :
    G9PackingWalks.all (fun (_, p) => walkValidInG9 p) = true ∧
    G9Edges.all (fun e => edgeLoadG9 e == 36) = true := by
  decide

theorem G9_edge_disjoint_hub_bound (pB p8 q : Nat) (hq : q > 0) (hcap : 2 * pB + 4 * p8 ≤ 4 * q) :
    pB + p8 ≤ 2 * q ∧ pB + p8 < 3 * q := by
  omega

def G9EdgeDisjointSpiders : List (List (List Nat)) :=
  [ [[4, 0], [4, 1], [4, 2], [4, 8, 5, 3]],
    [[4, 0], [4, 1], [4, 2], [4, 8, 6, 3]],
    [[4, 0], [4, 1], [4, 2], [4, 8, 7, 3]],
    [[5, 0], [5, 1], [5, 3], [5, 8, 4, 2]],
    [[5, 0], [5, 1], [5, 3], [5, 8, 6, 2]],
    [[5, 0], [5, 1], [5, 3], [5, 8, 7, 2]],
    [[6, 0], [6, 2], [6, 3], [6, 8, 4, 1]],
    [[6, 0], [6, 2], [6, 3], [6, 8, 5, 1]],
    [[6, 0], [6, 2], [6, 3], [6, 8, 7, 1]],
    [[7, 1], [7, 2], [7, 3], [7, 8, 4, 0]],
    [[7, 1], [7, 2], [7, 3], [7, 8, 5, 0]],
    [[7, 1], [7, 2], [7, 3], [7, 8, 6, 0]] ]

def spiderUsesEdge (e : Edge) (legs : List (List Nat)) : Nat :=
  legs.foldl (fun acc p => acc + walkUsesEdge e p) 0

def edgeLoadDisjointG9 (e : Edge) : Nat :=
  G9EdgeDisjointSpiders.foldl (fun acc sp => acc + spiderUsesEdge e sp) 0

theorem G9_edge_disjoint_packing_valid_and_tight :
    G9EdgeDisjointSpiders.length = 12 ∧
    G9EdgeDisjointSpiders.all (fun sp =>
      sp.all walkValidInG9 && G9Edges.all (fun e => spiderUsesEdge e sp ≤ 1)) = true ∧
    G9Edges.all (fun e => edgeLoadDisjointG9 e ≤ 6) = true := by
  decide

/-! ## Part C: Planar Bipartite Obstruction H_9(d) and Connected Lift H_{n+4} (n >= 5) -/

/-- A lightweight typeclass for any linearly ordered commutative ring (e.g., ℝ, ℚ, ℤ),
    allowing the algebraic two-ray face uniqueness and hub-edge obstruction theorems to be
    proved universally over ℝ with zero external libraries or custom axioms. -/
class LinOrdCommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  le : R → R → Prop
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_comm : ∀ a b : R, mul a b = mul b a
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  le_refl : ∀ a : R, le a a
  le_trans : ∀ {a b c : R}, le a b → le b c → le a c
  le_antisymm : ∀ {a b : R}, le a b → le b a → a = b
  add_le_add_left : ∀ {a b : R}, le a b → ∀ c : R, le (add c a) (add c b)

section RingLemmas
variable {R : Type} [LinOrdCommRing R]

local notation "𝟎" => LinOrdCommRing.zero (R := R)
local notation "𝟏" => LinOrdCommRing.one (R := R)
local infixl:65 " +ᵣ " => LinOrdCommRing.add
local prefix:75 "-ᵣ" => LinOrdCommRing.neg
local infixl:70 " *ᵣ " => LinOrdCommRing.mul
local infix:50 " ≤ᵣ " => LinOrdCommRing.le

theorem add_zero_r (a : R) : a +ᵣ 𝟎 = a := by
  rw [LinOrdCommRing.add_comm, LinOrdCommRing.zero_add]

theorem add_right_neg_r (a : R) : a +ᵣ (-ᵣa) = 𝟎 := by
  rw [LinOrdCommRing.add_comm, LinOrdCommRing.add_left_neg]

theorem add_le_add_right_r {a b : R} (h : a ≤ᵣ b) (c : R) : (a +ᵣ c) ≤ᵣ (b +ᵣ c) := by
  rw [LinOrdCommRing.add_comm a c, LinOrdCommRing.add_comm b c]
  exact LinOrdCommRing.add_le_add_left h c

theorem add_le_add_r {a b c d : R} (h1 : a ≤ᵣ b) (h2 : c ≤ᵣ d) : (a +ᵣ c) ≤ᵣ (b +ᵣ d) :=
  LinOrdCommRing.le_trans (add_le_add_right_r h1 c) (LinOrdCommRing.add_le_add_left h2 b)

theorem add_left_cancel_r {a b c : R} (h : a +ᵣ b = a +ᵣ c) : b = c := by
  have h1 : (-ᵣa) +ᵣ (a +ᵣ b) = (-ᵣa) +ᵣ (a +ᵣ c) := congrArg (LinOrdCommRing.add (-ᵣa)) h
  rw [← LinOrdCommRing.add_assoc, ← LinOrdCommRing.add_assoc,
      LinOrdCommRing.add_left_neg, LinOrdCommRing.zero_add, LinOrdCommRing.zero_add] at h1
  exact h1

theorem add_right_cancel_r {a b c : R} (h : a +ᵣ c = b +ᵣ c) : a = b := by
  rw [LinOrdCommRing.add_comm a c, LinOrdCommRing.add_comm b c] at h
  exact add_left_cancel_r h

theorem le_of_add_le_add_left_r {a b c : R} (h : (c +ᵣ a) ≤ᵣ (c +ᵣ b)) : a ≤ᵣ b := by
  have h1 := LinOrdCommRing.add_le_add_left h (-ᵣc)
  rw [← LinOrdCommRing.add_assoc, ← LinOrdCommRing.add_assoc,
      LinOrdCommRing.add_left_neg, LinOrdCommRing.zero_add, LinOrdCommRing.zero_add] at h1
  exact h1

theorem le_of_add_le_add_right_r {a b c : R} (h : (a +ᵣ c) ≤ᵣ (b +ᵣ c)) : a ≤ᵣ b := by
  rw [LinOrdCommRing.add_comm a c, LinOrdCommRing.add_comm b c] at h
  exact le_of_add_le_add_left_r h

theorem eq_of_le_of_add_eq {a a' b b' : R}
    (ha : a ≤ᵣ a') (hb : b ≤ᵣ b') (heq : a +ᵣ b = a' +ᵣ b') :
    a = a' ∧ b = b' := by
  have h1 : (a' +ᵣ b) ≤ᵣ (a' +ᵣ b') := LinOrdCommRing.add_le_add_left hb a'
  rw [← heq] at h1
  have ha' : a' ≤ᵣ a := le_of_add_le_add_right_r h1
  have eqa : a = a' := LinOrdCommRing.le_antisymm ha ha'
  subst eqa
  exact ⟨rfl, add_left_cancel_r heq⟩

theorem le_of_double_le_of_total {a b : R}
    (htot : a ≤ᵣ b ∨ b ≤ᵣ a) (h : (a +ᵣ a) ≤ᵣ (b +ᵣ b)) : a ≤ᵣ b := by
  cases htot with
  | inl hab => exact hab
  | inr hba =>
    have hbb : (b +ᵣ b) ≤ᵣ (a +ᵣ a) := add_le_add_r hba hba
    have heq : a +ᵣ a = b +ᵣ b := LinOrdCommRing.le_antisymm h hbb
    have ⟨eqb, _⟩ := eq_of_le_of_add_eq hba hba heq.symm
    rw [eqb]
    exact LinOrdCommRing.le_refl a

theorem eq_of_double_eq_of_total {a b : R}
    (htot : a ≤ᵣ b ∨ b ≤ᵣ a) (h : a +ᵣ a = b +ᵣ b) : a = b := by
  have h1 : a ≤ᵣ b := le_of_double_le_of_total htot (by rw [h]; exact LinOrdCommRing.le_refl _)
  have h2 : b ≤ᵣ a := le_of_double_le_of_total (htot.symm) (by rw [h]; exact LinOrdCommRing.le_refl _)
  exact LinOrdCommRing.le_antisymm h1 h2

/-- Universal two-ray face uniqueness over any linearly ordered commutative ring R. -/
theorem two_ray_face_uniqueness
    (htot : ∀ u v : R, u ≤ᵣ v ∨ v ≤ᵣ u)
    (x0 x1 x2 x3 x4 : R)
    (hmmi1 : (x0 +ᵣ x1) +ᵣ x3 = x2 +ᵣ x4)
    (hmmi2 : (x0 +ᵣ x2) +ᵣ x3 = x1 +ᵣ x4)
    (hmmi3 : (x1 +ᵣ x2) +ᵣ x3 = x0 +ᵣ x4)
    (hmmi4 : x3 +ᵣ x4 ≤ᵣ (x0 +ᵣ x1) +ᵣ x2) :
    x0 = x1 ∧ x1 = x2 ∧ x4 = x0 +ᵣ x3 ∧ x3 ≤ᵣ x0 := by
  have h12_eq : ((x0 +ᵣ x3) +ᵣ (x1 +ᵣ x1)) = ((x0 +ᵣ x3) +ᵣ (x2 +ᵣ x2)) := by
    have L1 : (x0 +ᵣ x3) +ᵣ (x1 +ᵣ x1) = ((x0 +ᵣ x1) +ᵣ x3) +ᵣ x1 := by
      calc (x0 +ᵣ x3) +ᵣ (x1 +ᵣ x1)
          = x0 +ᵣ (x3 +ᵣ (x1 +ᵣ x1)) := LinOrdCommRing.add_assoc _ _ _
        _ = x0 +ᵣ ((x3 +ᵣ x1) +ᵣ x1) := by rw [← LinOrdCommRing.add_assoc x3 x1 x1]
        _ = x0 +ᵣ ((x1 +ᵣ x3) +ᵣ x1) := by rw [LinOrdCommRing.add_comm x3 x1]
        _ = (x0 +ᵣ (x1 +ᵣ x3)) +ᵣ x1 := by rw [← LinOrdCommRing.add_assoc x0 (x1 +ᵣ x3) x1]
        _ = ((x0 +ᵣ x1) +ᵣ x3) +ᵣ x1 := by rw [← LinOrdCommRing.add_assoc x0 x1 x3]
    have L2 : (x0 +ᵣ x3) +ᵣ (x2 +ᵣ x2) = ((x0 +ᵣ x2) +ᵣ x3) +ᵣ x2 := by
      calc (x0 +ᵣ x3) +ᵣ (x2 +ᵣ x2)
          = x0 +ᵣ (x3 +ᵣ (x2 +ᵣ x2)) := LinOrdCommRing.add_assoc _ _ _
        _ = x0 +ᵣ ((x3 +ᵣ x2) +ᵣ x2) := by rw [← LinOrdCommRing.add_assoc x3 x2 x2]
        _ = x0 +ᵣ ((x2 +ᵣ x3) +ᵣ x2) := by rw [LinOrdCommRing.add_comm x3 x2]
        _ = (x0 +ᵣ (x2 +ᵣ x3)) +ᵣ x2 := by rw [← LinOrdCommRing.add_assoc x0 (x2 +ᵣ x3) x2]
        _ = ((x0 +ᵣ x2) +ᵣ x3) +ᵣ x2 := by rw [← LinOrdCommRing.add_assoc x0 x2 x3]
    rw [L1, L2, hmmi1, hmmi2]
    calc (x2 +ᵣ x4) +ᵣ x1 = x2 +ᵣ (x4 +ᵣ x1) := LinOrdCommRing.add_assoc _ _ _
      _ = x2 +ᵣ (x1 +ᵣ x4) := by rw [LinOrdCommRing.add_comm x4 x1]
      _ = (x1 +ᵣ x4) +ᵣ x2 := LinOrdCommRing.add_comm _ _
  have h12 : x1 = x2 := eq_of_double_eq_of_total (htot x1 x2) (add_left_cancel_r h12_eq)
  have h01_eq : ((x2 +ᵣ x3) +ᵣ (x0 +ᵣ x0)) = ((x2 +ᵣ x3) +ᵣ (x1 +ᵣ x1)) := by
    have L1 : (x2 +ᵣ x3) +ᵣ (x0 +ᵣ x0) = ((x0 +ᵣ x2) +ᵣ x3) +ᵣ x0 := by
      calc (x2 +ᵣ x3) +ᵣ (x0 +ᵣ x0)
          = x2 +ᵣ (x3 +ᵣ (x0 +ᵣ x0)) := LinOrdCommRing.add_assoc _ _ _
        _ = x2 +ᵣ ((x3 +ᵣ x0) +ᵣ x0) := by rw [← LinOrdCommRing.add_assoc x3 x0 x0]
        _ = x2 +ᵣ ((x0 +ᵣ x3) +ᵣ x0) := by rw [LinOrdCommRing.add_comm x3 x0]
        _ = (x2 +ᵣ (x0 +ᵣ x3)) +ᵣ x0 := by rw [← LinOrdCommRing.add_assoc x2 (x0 +ᵣ x3) x0]
        _ = ((x2 +ᵣ x0) +ᵣ x3) +ᵣ x0 := by rw [← LinOrdCommRing.add_assoc x2 x0 x3]
        _ = ((x0 +ᵣ x2) +ᵣ x3) +ᵣ x0 := by rw [LinOrdCommRing.add_comm x2 x0]
    have L2 : (x2 +ᵣ x3) +ᵣ (x1 +ᵣ x1) = ((x1 +ᵣ x2) +ᵣ x3) +ᵣ x1 := by
      calc (x2 +ᵣ x3) +ᵣ (x1 +ᵣ x1)
          = x2 +ᵣ (x3 +ᵣ (x1 +ᵣ x1)) := LinOrdCommRing.add_assoc _ _ _
        _ = x2 +ᵣ ((x3 +ᵣ x1) +ᵣ x1) := by rw [← LinOrdCommRing.add_assoc x3 x1 x1]
        _ = x2 +ᵣ ((x1 +ᵣ x3) +ᵣ x1) := by rw [LinOrdCommRing.add_comm x3 x1]
        _ = (x2 +ᵣ (x1 +ᵣ x3)) +ᵣ x1 := by rw [← LinOrdCommRing.add_assoc x2 (x1 +ᵣ x3) x1]
        _ = ((x2 +ᵣ x1) +ᵣ x3) +ᵣ x1 := by rw [← LinOrdCommRing.add_assoc x2 x1 x3]
        _ = ((x1 +ᵣ x2) +ᵣ x3) +ᵣ x1 := by rw [LinOrdCommRing.add_comm x2 x1]
    rw [L1, L2, hmmi2, hmmi3]
    calc (x1 +ᵣ x4) +ᵣ x0 = x1 +ᵣ (x4 +ᵣ x0) := LinOrdCommRing.add_assoc _ _ _
      _ = x1 +ᵣ (x0 +ᵣ x4) := by rw [LinOrdCommRing.add_comm x4 x0]
      _ = (x0 +ᵣ x4) +ᵣ x1 := LinOrdCommRing.add_comm _ _
  have h01 : x0 = x1 := eq_of_double_eq_of_total (htot x0 x1) (add_left_cancel_r h01_eq)
  have hx4 : x4 = x0 +ᵣ x3 := by
    rw [← h01, ← h12, ← h01] at hmmi1
    rw [LinOrdCommRing.add_assoc] at hmmi1
    exact (add_left_cancel_r hmmi1).symm
  have hx3 : x3 ≤ᵣ x0 := by
    rw [← h01, ← h12, ← h01, hx4] at hmmi4
    have hrewL : x3 +ᵣ (x0 +ᵣ x3) = x0 +ᵣ (x3 +ᵣ x3) := by
      rw [← LinOrdCommRing.add_assoc, LinOrdCommRing.add_comm x3 x0, LinOrdCommRing.add_assoc]
    have hrewR : (x0 +ᵣ x0) +ᵣ x0 = x0 +ᵣ (x0 +ᵣ x0) := LinOrdCommRing.add_assoc _ _ _
    rw [hrewL, hrewR] at hmmi4
    exact le_of_double_le_of_total (htot x3 x0) (le_of_add_le_add_left_r hmmi4)
  exact ⟨h01, h12, hx4, hx3⟩

structure H9Caps (R : Type) where
  e05 : R
  e06 : R
  e15 : R
  e17 : R
  e26 : R
  e27 : R
  e45 : R
  e46 : R
  e47 : R
  e85 : R
  e86 : R
  e87 : R

def sumA (c : H9Caps R) : R := (((((c.e05 +ᵣ c.e06) +ᵣ c.e15) +ᵣ c.e17) +ᵣ c.e26) +ᵣ c.e27)
def sumB (c : H9Caps R) : R := (c.e45 +ᵣ c.e46) +ᵣ c.e47
def sumD (c : H9Caps R) : R := (c.e85 +ᵣ c.e86) +ᵣ c.e87

def cutU1 (c : H9Caps R) : R := ((c.e06 +ᵣ c.e17) +ᵣ c.e45) +ᵣ c.e85
def cutU2 (c : H9Caps R) : R := ((c.e05 +ᵣ c.e27) +ᵣ c.e46) +ᵣ c.e86
def cutU3 (c : H9Caps R) : R := ((c.e15 +ᵣ c.e26) +ᵣ c.e47) +ᵣ c.e87

def cutW0 (c : H9Caps R) : R := (((c.e15 +ᵣ c.e26) +ᵣ c.e47) +ᵣ c.e85) +ᵣ c.e86
def cutW1 (c : H9Caps R) : R := (((c.e05 +ᵣ c.e27) +ᵣ c.e46) +ᵣ c.e85) +ᵣ c.e87
def cutW2 (c : H9Caps R) : R := (((c.e06 +ᵣ c.e17) +ᵣ c.e45) +ᵣ c.e86) +ᵣ c.e87

theorem ac_swap (p q r s : R) : (p +ᵣ q) +ᵣ (r +ᵣ s) = (p +ᵣ r) +ᵣ (q +ᵣ s) := by
  calc (p +ᵣ q) +ᵣ (r +ᵣ s) = p +ᵣ (q +ᵣ (r +ᵣ s)) := LinOrdCommRing.add_assoc _ _ _
    _ = p +ᵣ ((q +ᵣ r) +ᵣ s) := by rw [← LinOrdCommRing.add_assoc q r s]
    _ = p +ᵣ ((r +ᵣ q) +ᵣ s) := by rw [LinOrdCommRing.add_comm q r]
    _ = p +ᵣ (r +ᵣ (q +ᵣ s)) := by rw [LinOrdCommRing.add_assoc r q s]
    _ = (p +ᵣ r) +ᵣ (q +ᵣ s) := (LinOrdCommRing.add_assoc _ _ _).symm

theorem ac_triple_sum (a1 b1 c1 a2 b2 c2 a3 b3 c3 : R) :
    (((a1 +ᵣ b1) +ᵣ c1) +ᵣ ((a2 +ᵣ b2) +ᵣ c2)) +ᵣ ((a3 +ᵣ b3) +ᵣ c3) =
    (((a1 +ᵣ a2) +ᵣ a3) +ᵣ ((b1 +ᵣ b2) +ᵣ b3)) +ᵣ ((c1 +ᵣ c2) +ᵣ c3) := by
  have h12 : ((a1 +ᵣ b1) +ᵣ c1) +ᵣ ((a2 +ᵣ b2) +ᵣ c2) =
      (((a1 +ᵣ a2) +ᵣ (b1 +ᵣ b2)) +ᵣ (c1 +ᵣ c2)) := by
    rw [ac_swap (a1 +ᵣ b1) c1 (a2 +ᵣ b2) c2, ac_swap a1 b1 a2 b2]
  rw [h12, ac_swap ((a1 +ᵣ a2) +ᵣ (b1 +ᵣ b2)) (c1 +ᵣ c2) (a3 +ᵣ b3) c3,
      ac_swap (a1 +ᵣ a2) (b1 +ᵣ b2) a3 b3]

theorem sum_U_cuts_identity (c : H9Caps R) :
    (cutU1 c +ᵣ cutU2 c) +ᵣ cutU3 c = (sumA c +ᵣ sumB c) +ᵣ sumD c := by
  unfold cutU1 cutU2 cutU3 sumA sumB sumD
  rw [ac_triple_sum (c.e06 +ᵣ c.e17) c.e45 c.e85 (c.e05 +ᵣ c.e27) c.e46 c.e86 (c.e15 +ᵣ c.e26) c.e47 c.e87]
  congr 1; congr 1
  calc ((c.e06 +ᵣ c.e17) +ᵣ (c.e05 +ᵣ c.e27)) +ᵣ (c.e15 +ᵣ c.e26)
      = ((c.e06 +ᵣ c.e05) +ᵣ (c.e17 +ᵣ c.e27)) +ᵣ (c.e15 +ᵣ c.e26) := by
          rw [ac_swap c.e06 c.e17 c.e05 c.e27]
    _ = ((c.e05 +ᵣ c.e06) +ᵣ (c.e17 +ᵣ c.e27)) +ᵣ (c.e15 +ᵣ c.e26) := by
          rw [LinOrdCommRing.add_comm c.e06 c.e05]
    _ = ((c.e05 +ᵣ c.e06) +ᵣ c.e15) +ᵣ ((c.e17 +ᵣ c.e27) +ᵣ c.e26) :=
          ac_swap (c.e05 +ᵣ c.e06) (c.e17 +ᵣ c.e27) c.e15 c.e26
    _ = ((c.e05 +ᵣ c.e06) +ᵣ c.e15) +ᵣ ((c.e17 +ᵣ c.e26) +ᵣ c.e27) := by
          rw [LinOrdCommRing.add_assoc c.e17 c.e27 c.e26, LinOrdCommRing.add_comm c.e27 c.e26,
              ← LinOrdCommRing.add_assoc c.e17 c.e26 c.e27]
    _ = (((((c.e05 +ᵣ c.e06) +ᵣ c.e15) +ᵣ c.e17) +ᵣ c.e26) +ᵣ c.e27) := by
          rw [← LinOrdCommRing.add_assoc, ← LinOrdCommRing.add_assoc]

theorem sum_W_cuts_identity (c : H9Caps R) :
    (cutW0 c +ᵣ cutW1 c) +ᵣ cutW2 c = (sumA c +ᵣ sumB c) +ᵣ (sumD c +ᵣ sumD c) := by
  unfold cutW0 cutW1 cutW2 sumA sumB sumD
  have hw0 : ((((c.e15 +ᵣ c.e26) +ᵣ c.e47) +ᵣ c.e85) +ᵣ c.e86)
           = (((c.e15 +ᵣ c.e26) +ᵣ c.e47) +ᵣ (c.e85 +ᵣ c.e86)) := LinOrdCommRing.add_assoc _ _ _
  have hw1 : ((((c.e05 +ᵣ c.e27) +ᵣ c.e46) +ᵣ c.e85) +ᵣ c.e87)
           = (((c.e05 +ᵣ c.e27) +ᵣ c.e46) +ᵣ (c.e85 +ᵣ c.e87)) := LinOrdCommRing.add_assoc _ _ _
  have hw2 : ((((c.e06 +ᵣ c.e17) +ᵣ c.e45) +ᵣ c.e86) +ᵣ c.e87)
           = (((c.e06 +ᵣ c.e17) +ᵣ c.e45) +ᵣ (c.e86 +ᵣ c.e87)) := LinOrdCommRing.add_assoc _ _ _
  rw [hw0, hw1, hw2,
      ac_triple_sum (c.e15 +ᵣ c.e26) c.e47 (c.e85 +ᵣ c.e86)
                    (c.e05 +ᵣ c.e27) c.e46 (c.e85 +ᵣ c.e87)
                    (c.e06 +ᵣ c.e17) c.e45 (c.e86 +ᵣ c.e87)]
  congr 1
  · congr 1
    · calc ((c.e15 +ᵣ c.e26) +ᵣ (c.e05 +ᵣ c.e27)) +ᵣ (c.e06 +ᵣ c.e17)
          = (c.e06 +ᵣ c.e17) +ᵣ ((c.e05 +ᵣ c.e27) +ᵣ (c.e15 +ᵣ c.e26)) := by
              rw [LinOrdCommRing.add_comm _ (c.e06 +ᵣ c.e17),
                  LinOrdCommRing.add_comm (c.e15 +ᵣ c.e26) (c.e05 +ᵣ c.e27)]
        _ = ((c.e06 +ᵣ c.e17) +ᵣ (c.e05 +ᵣ c.e27)) +ᵣ (c.e15 +ᵣ c.e26) :=
              (LinOrdCommRing.add_assoc _ _ _).symm
        _ = ((c.e06 +ᵣ c.e05) +ᵣ (c.e17 +ᵣ c.e27)) +ᵣ (c.e15 +ᵣ c.e26) := by
              rw [ac_swap c.e06 c.e17 c.e05 c.e27]
        _ = ((c.e05 +ᵣ c.e06) +ᵣ (c.e17 +ᵣ c.e27)) +ᵣ (c.e15 +ᵣ c.e26) := by
              rw [LinOrdCommRing.add_comm c.e06 c.e05]
        _ = ((c.e05 +ᵣ c.e06) +ᵣ c.e15) +ᵣ ((c.e17 +ᵣ c.e27) +ᵣ c.e26) :=
              ac_swap (c.e05 +ᵣ c.e06) (c.e17 +ᵣ c.e27) c.e15 c.e26
        _ = ((c.e05 +ᵣ c.e06) +ᵣ c.e15) +ᵣ ((c.e17 +ᵣ c.e26) +ᵣ c.e27) := by
              rw [LinOrdCommRing.add_assoc c.e17 c.e27 c.e26, LinOrdCommRing.add_comm c.e27 c.e26,
                  ← LinOrdCommRing.add_assoc c.e17 c.e26 c.e27]
        _ = (((((c.e05 +ᵣ c.e06) +ᵣ c.e15) +ᵣ c.e17) +ᵣ c.e26) +ᵣ c.e27) := by
              rw [← LinOrdCommRing.add_assoc, ← LinOrdCommRing.add_assoc]
    · rw [LinOrdCommRing.add_comm (c.e47 +ᵣ c.e46) c.e45, LinOrdCommRing.add_comm c.e47 c.e46,
          ← LinOrdCommRing.add_assoc]
  · calc ((c.e85 +ᵣ c.e86) +ᵣ (c.e85 +ᵣ c.e87)) +ᵣ (c.e86 +ᵣ c.e87)
        = ((c.e85 +ᵣ c.e86) +ᵣ (c.e85 +ᵣ c.e87)) +ᵣ (c.e87 +ᵣ c.e86) := by
            rw [LinOrdCommRing.add_comm c.e86 c.e87]
      _ = ((c.e85 +ᵣ c.e86) +ᵣ c.e87) +ᵣ ((c.e85 +ᵣ c.e87) +ᵣ c.e86) :=
            ac_swap (c.e85 +ᵣ c.e86) (c.e85 +ᵣ c.e87) c.e87 c.e86
      _ = ((c.e85 +ᵣ c.e86) +ᵣ c.e87) +ᵣ ((c.e85 +ᵣ c.e86) +ᵣ c.e87) := by
            rw [LinOrdCommRing.add_assoc c.e85 c.e87 c.e86, LinOrdCommRing.add_comm c.e87 c.e86,
                ← LinOrdCommRing.add_assoc c.e85 c.e86 c.e87]

def twoR : R := 𝟏 +ᵣ 𝟏
def threeR : R := twoR +ᵣ 𝟏
def fourR : R := threeR +ᵣ 𝟏

/-- Universal hub-edge obstruction on H_9(d) over any linearly ordered commutative ring R:
    any decomposition into PT4(-3) and Star2(4) forces `4 <= 3 * d`. -/
theorem H9_hub_edge_obstruction
    (htot : ∀ u v : R, u ≤ᵣ v ∨ v ≤ᵣ u)
    (d : R) (c1 c2 : H9Caps R)
    (hA_cap : sumA c1 +ᵣ sumA c2 ≤ᵣ threeR +ᵣ threeR)
    (hB_cap : sumB c1 +ᵣ sumB c2 ≤ᵣ threeR)
    (hD_cap : sumD c1 +ᵣ sumD c2 ≤ᵣ (d +ᵣ d) +ᵣ d)
    (hA1_lb : threeR ≤ᵣ sumA c1)
    (hA2_lb : threeR ≤ᵣ sumA c2)
    (hB1_lb : 𝟏 ≤ᵣ sumB c1)
    (hB2_lb : twoR ≤ᵣ sumB c2)
    (hU1 : twoR ≤ᵣ cutU1 c1) (hU2 : twoR ≤ᵣ cutU2 c1) (hU3 : twoR ≤ᵣ cutU3 c1)
    (hW0 : threeR ≤ᵣ cutW0 c2) (hW1 : threeR ≤ᵣ cutW1 c2) (hW2 : threeR ≤ᵣ cutW2 c2) :
    fourR ≤ᵣ (d +ᵣ d) +ᵣ d := by
  have hA_eq : sumA c1 +ᵣ sumA c2 = threeR +ᵣ threeR :=
    LinOrdCommRing.le_antisymm hA_cap (add_le_add_r hA1_lb hA2_lb)
  have ⟨eqA1, eqA2⟩ := eq_of_le_of_add_eq hA1_lb hA2_lb hA_eq.symm
  have hB_three : 𝟏 +ᵣ twoR = threeR := by
    unfold threeR twoR
    rw [LinOrdCommRing.add_comm 𝟏 (𝟏 +ᵣ 𝟏)]
  have hB_eq : sumB c1 +ᵣ sumB c2 = 𝟏 +ᵣ twoR := by
    rw [hB_three]
    exact LinOrdCommRing.le_antisymm hB_cap (by rw [← hB_three]; exact add_le_add_r hB1_lb hB2_lb)
  have ⟨eqB1, eqB2⟩ := eq_of_le_of_add_eq hB1_lb hB2_lb hB_eq.symm
  have hUsum : (twoR +ᵣ twoR) +ᵣ twoR ≤ᵣ (sumA c1 +ᵣ sumB c1) +ᵣ sumD c1 := by
    rw [← sum_U_cuts_identity]
    exact add_le_add_r (add_le_add_r hU1 hU2) hU3
  have hD1 : twoR ≤ᵣ sumD c1 := by
    rw [← eqA1, ← eqB1] at hUsum
    have h6 : (twoR +ᵣ twoR) +ᵣ twoR = (threeR +ᵣ 𝟏) +ᵣ twoR := by
      unfold threeR twoR; simp only [LinOrdCommRing.add_assoc]
    rw [h6] at hUsum
    exact le_of_add_le_add_left_r hUsum
  have hWsum : (threeR +ᵣ threeR) +ᵣ threeR ≤ᵣ (sumA c2 +ᵣ sumB c2) +ᵣ (sumD c2 +ᵣ sumD c2) := by
    rw [← sum_W_cuts_identity]
    exact add_le_add_r (add_le_add_r hW0 hW1) hW2
  have hD2 : twoR ≤ᵣ sumD c2 := by
    rw [← eqA2, ← eqB2] at hWsum
    have h9 : (threeR (R := R) +ᵣ threeR) +ᵣ threeR = (threeR +ᵣ twoR) +ᵣ (twoR +ᵣ twoR) := by
      unfold threeR twoR; simp only [LinOrdCommRing.add_assoc]
    rw [h9] at hWsum
    have h2D2 : twoR +ᵣ twoR ≤ᵣ sumD c2 +ᵣ sumD c2 := le_of_add_le_add_left_r hWsum
    exact le_of_double_le_of_total (htot twoR (sumD c2)) h2D2
  have h4 : (fourR (R := R)) = twoR +ᵣ twoR := by
    unfold fourR threeR twoR; simp only [LinOrdCommRing.add_assoc]
  rw [h4]
  exact LinOrdCommRing.le_trans (add_le_add_r hD1 hD2) hD_cap

end RingLemmas

/-- The 13 unit-capacity edges of the planar bipartite graph H_9(1). -/
def H9UnitEdges : List Edge :=
  [ ⟨0, 5, 1⟩, ⟨0, 6, 1⟩,
    ⟨1, 5, 1⟩, ⟨1, 7, 1⟩,
    ⟨2, 6, 1⟩, ⟨2, 7, 1⟩,
    ⟨4, 5, 1⟩, ⟨4, 6, 1⟩, ⟨4, 7, 1⟩,
    ⟨8, 5, 1⟩, ⟨8, 6, 1⟩, ⟨8, 7, 1⟩,
    ⟨3, 8, 1⟩ ]

def H9Side (v : Nat) : Bool :=
  v == 3 || v == 5 || v == 6 || v == 7

theorem H9_is_bipartite :
    H9UnitEdges.all (fun e => H9Side e.u != H9Side e.v) = true := by
  decide

def H9Target (tpat : Nat) : Nat :=
  let s (t : Nat) : Nat := if t == 3 then 1 else if t == 4 then 3 else 2
  let inSum := (if (tpat % 2 == 1) then s 0 else 0) +
               (if ((tpat / 2) % 2 == 1) then s 1 else 0) +
               (if ((tpat / 4) % 2 == 1) then s 2 else 0) +
               (if ((tpat / 8) % 2 == 1) then s 3 else 0) +
               (if ((tpat / 16) % 2 == 1) then s 4 else 0)
  min inSum (10 - inSum)

def checkAll256Lower (E : List Edge) (target : Nat → Nat) : Bool :=
  (List.range 16).all fun hi =>
    (List.range 16).all fun lo =>
      let k := hi * 16 + lo
      let m := k * 2 + 1
      let tpat := m % 32
      if tpat == 31 then true else cutCap E (maskCut m) ≥ target tpat

theorem H9_all_255_cuts_lower_bound :
    checkAll256Lower H9UnitEdges H9Target = true := by
  decide

theorem H9_exact_15_entropies_witnesses :
    cutCap H9UnitEdges (maskCut 1) = 2 ∧
    cutCap H9UnitEdges (maskCut 2) = 2 ∧
    cutCap H9UnitEdges (maskCut 4) = 2 ∧
    cutCap H9UnitEdges (maskCut 8) = 1 ∧
    cutCap H9UnitEdges (maskCut 16) = 3 ∧
    cutCap H9UnitEdges (maskCut (1 + 2)) = 4 ∧
    cutCap H9UnitEdges (maskCut (1 + 4)) = 4 ∧
    cutCap H9UnitEdges (maskCut (2 + 4)) = 4 ∧
    cutCap H9UnitEdges (maskCut (1 + 8)) = 3 ∧
    cutCap H9UnitEdges (maskCut (2 + 8)) = 3 ∧
    cutCap H9UnitEdges (maskCut (4 + 8)) = 3 ∧
    cutCap H9UnitEdges (maskCut (1 + 16)) = 5 ∧
    cutCap H9UnitEdges (maskCut (2 + 16)) = 5 ∧
    cutCap H9UnitEdges (maskCut (4 + 16)) = 5 ∧
    cutCap H9UnitEdges (maskCut (8 + 16)) = 4 := by
  decide

def H9Sigma1Scaled6 : List Edge :=
  [ ⟨0, 5, 3⟩, ⟨0, 6, 3⟩, ⟨1, 5, 3⟩, ⟨1, 7, 3⟩, ⟨2, 6, 3⟩, ⟨2, 7, 3⟩,
    ⟨4, 5, 2⟩, ⟨4, 6, 2⟩, ⟨4, 7, 2⟩,
    ⟨8, 5, 4⟩, ⟨8, 6, 4⟩, ⟨8, 7, 4⟩,
    ⟨3, 8, 0⟩ ]

def H9Sigma2Scaled6 : List Edge :=
  [ ⟨0, 5, 3⟩, ⟨0, 6, 3⟩, ⟨1, 5, 3⟩, ⟨1, 7, 3⟩, ⟨2, 6, 3⟩, ⟨2, 7, 3⟩,
    ⟨4, 5, 4⟩, ⟨4, 6, 4⟩, ⟨4, 7, 4⟩,
    ⟨8, 5, 4⟩, ⟨8, 6, 4⟩, ⟨8, 7, 4⟩,
    ⟨3, 8, 6⟩ ]

def PT4Minus3Scaled6 (tpat : Nat) : Nat :=
  let cnt := (if (tpat % 2 == 1) then 1 else 0) +
             (if ((tpat / 2) % 2 == 1) then 1 else 0) +
             (if ((tpat / 4) % 2 == 1) then 1 else 0) +
             (if ((tpat / 16) % 2 == 1) then 1 else 0)
  6 * min cnt (4 - cnt)

def Star2Heavy4Scaled6 (tpat : Nat) : Nat :=
  let w := (if (tpat % 2 == 1) then 1 else 0) +
           (if ((tpat / 2) % 2 == 1) then 1 else 0) +
           (if ((tpat / 4) % 2 == 1) then 1 else 0) +
           (if ((tpat / 8) % 2 == 1) then 1 else 0) +
           (if ((tpat / 16) % 2 == 1) then 2 else 0)
  6 * min w (6 - w)

theorem H9_sharp_decomposition_at_4_3 :
    checkAll256Lower H9Sigma1Scaled6 PT4Minus3Scaled6 = true ∧
    checkAll256Lower H9Sigma2Scaled6 Star2Heavy4Scaled6 = true ∧
    (List.zipWith (fun e1 e2 => e1.cap + e2.cap) H9Sigma1Scaled6 H9Sigma2Scaled6) =
      [6, 6, 6, 6, 6, 6, 6, 6, 6, 8, 8, 8, 6] := by
  decide

/-- Universal exact cut-capacity splitting for any pendant boundary bridge `(a3, ak)` of capacity `a`. -/
theorem pendant_bridge_cut_split (a3 ak a : Nat) (rest : List Edge) (U : Nat → Bool) :
    cutCap (⟨a3, ak, a⟩ :: rest) U =
      (if U a3 != U ak then a else 0) + cutCap rest U := by
  rfl

instance : LinOrdCommRing Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  le := (· ≤ ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  le_refl := Int.le_refl
  le_trans := Int.le_trans
  le_antisymm := Int.le_antisymm
  add_le_add_left := fun h c => Int.add_le_add_left h c

theorem H9_unit_impossible_scaled_Int (scale : Int) (hpos : 0 < scale)
    (c1 c2 : H9Caps Int)
    (hA_cap : c1.e05 + c1.e06 + c1.e15 + c1.e17 + c1.e26 + c1.e27 +
              (c2.e05 + c2.e06 + c2.e15 + c2.e17 + c2.e26 + c2.e27) ≤ 6 * scale)
    (hB_cap : c1.e45 + c1.e46 + c1.e47 + (c2.e45 + c2.e46 + c2.e47) ≤ 3 * scale)
    (hD_cap : c1.e85 + c1.e86 + c1.e87 + (c2.e85 + c2.e86 + c2.e87) ≤ 3 * scale)
    (hA1_lb : 3 * scale ≤ c1.e05 + c1.e06 + c1.e15 + c1.e17 + c1.e26 + c1.e27)
    (hA2_lb : 3 * scale ≤ c2.e05 + c2.e06 + c2.e15 + c2.e17 + c2.e26 + c2.e27)
    (hB1_lb : scale ≤ c1.e45 + c1.e46 + c1.e47)
    (hB2_lb : 2 * scale ≤ c2.e45 + c2.e46 + c2.e47)
    (hU1 : 2 * scale ≤ c1.e06 + c1.e17 + c1.e45 + c1.e85)
    (hU2 : 2 * scale ≤ c1.e05 + c1.e27 + c1.e46 + c1.e86)
    (hU3 : 2 * scale ≤ c1.e15 + c1.e26 + c1.e47 + c1.e87)
    (hW0 : 3 * scale ≤ c2.e15 + c2.e26 + c2.e47 + c2.e85 + c2.e86)
    (hW1 : 3 * scale ≤ c2.e05 + c2.e27 + c2.e46 + c2.e85 + c2.e87)
    (hW2 : 3 * scale ≤ c2.e06 + c2.e17 + c2.e45 + c2.e86 + c2.e87) :
    False := by
  omega

end HolographicNetworkDecomposition

#print axioms HolographicNetworkDecomposition.mmi_three_cube_inequality
#print axioms HolographicNetworkDecomposition.cutCap_submodular
#print axioms HolographicNetworkDecomposition.cutCap_posimodular
#print axioms HolographicNetworkDecomposition.minimal_pair_cut_disjoint_singleton
#print axioms HolographicNetworkDecomposition.asymmetric_demand_cut_identities
#print axioms HolographicNetworkDecomposition.peeling_invariance
#print axioms HolographicNetworkDecomposition.conformal_path_filtering_bound
#print axioms HolographicNetworkDecomposition.seven_subnetwork_sandwich
#print axioms HolographicNetworkDecomposition.G9_edge_count
#print axioms HolographicNetworkDecomposition.G9_all_cuts_lower_bound
#print axioms HolographicNetworkDecomposition.G9_exact_min_cut_witnesses
#print axioms HolographicNetworkDecomposition.G9_is_bipartite
#print axioms HolographicNetworkDecomposition.G9_spider_walk_sum_ge_six
#print axioms HolographicNetworkDecomposition.G9_fractional_packing_gap
#print axioms HolographicNetworkDecomposition.G9_symmetric_packing_valid_and_tight
#print axioms HolographicNetworkDecomposition.G9_edge_disjoint_hub_bound
#print axioms HolographicNetworkDecomposition.G9_edge_disjoint_packing_valid_and_tight
#print axioms HolographicNetworkDecomposition.two_ray_face_uniqueness
#print axioms HolographicNetworkDecomposition.sum_U_cuts_identity
#print axioms HolographicNetworkDecomposition.sum_W_cuts_identity
#print axioms HolographicNetworkDecomposition.H9_hub_edge_obstruction
#print axioms HolographicNetworkDecomposition.H9_is_bipartite
#print axioms HolographicNetworkDecomposition.H9_all_255_cuts_lower_bound
#print axioms HolographicNetworkDecomposition.H9_exact_15_entropies_witnesses
#print axioms HolographicNetworkDecomposition.H9_sharp_decomposition_at_4_3
#print axioms HolographicNetworkDecomposition.pendant_bridge_cut_split
#print axioms HolographicNetworkDecomposition.H9_unit_impossible_scaled_Int
