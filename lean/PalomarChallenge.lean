module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Real.Sqrt

/-!
# Exact Fractional Chromatic Number `χ_f(G(n, p))` and `χ_f(G(n, m))` — Palomar Challenge

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Standalone Mathlib-only Challenge stating 24 finite Lean 4.37.0 theorems covering all six
unconditional finite proof-engine pillars of the manuscript (selected from 37 audited core theorems
across `ChifExact.LPDuality`, `ChifExact.BergeAndDeletion`, `ChifExact.VennEnergy`,
`ChifExact.SchurAndNeumann`, and `ChifExact.TailAndGapBounds`):

- **Pillar 1 (Exact Finite LP Duality, Isolated-Vertex Dual & Primal-Dual Equality — 4 theorems):**
  `weak_lp_duality_frac_chi`, `universal_lp_lower_bound`, `isolated_vertex_dual_lower_bound`,
  `primal_dual_exact_chi_f_equality`.
- **Pillar 2 (Zero-Conditioning `S₀`-Deletion Determinism & Linear-Hypertree Integrality — 4 theorems):**
  `matching_subset_alphaUnionWithout`, `deletedDegLoss_le_surrogate`,
  `leaf_peeling_matching_recurrence`, `hypertree_konig_integrality`.
- **Pillar 3 (Exact 3-Line Venn-Diagram Quadratic Energy Identity & Tight-Cluster Equivalence — 4 theorems):**
  `venn_double_edge_count_exact`, `venn_quadratic_energy_identity`,
  `venn_quadratic_energy_pair_bound`, `tight_cluster_equiv_relation`.
- **Pillars 4 & 5 (Row-Sum Identity, Deterministic Schur Test, Truncated Neumann & Sherman–Morrison Certificate — 6 theorems):**
  `gram_row_sum_identity`, `pertMat_ones_exact`, `schur_test_symmetric_nonneg`,
  `codeg_deletion_schur_bound`, `neumann_truncated_linf_certificate`,
  `end_to_end_neumann_sherman_morrison_certificate`.
- **Pillar 6 (Janson–Ruciński Factorial Moments, Hypergeometric Transfer & Heckel Transition — 6 theorems):**
  `janson_rucinski_recursive_factorial_moment`, `factorial_moment_upper_tail_moderate`,
  `factorial_moment_upper_tail_large_and_sparse`, `hypergeom_nonedge_le_binom_power`,
  `heckel_threshold_iff`, `heckel_supercritical_collapse`.
-/

@[expose] public section

namespace PalomarChifExact

open Finset
open scoped Classical

/-! ### Self-Contained Definitions -/

def IsIndepSet {V : Type*} (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v

def IsFracColoring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Finset V → ℝ) : Prop :=
  (∀ I : Finset V, 0 ≤ w I)
    ∧ (∀ I : Finset V, w I ≠ 0 → IsIndepSet G I)
    ∧ (∀ v : V, 1 ≤ ∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), w I)

def IsDualWeight {V : Type*} (G : SimpleGraph V) (y : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ y v) ∧ (∀ I : Finset V, IsIndepSet G I → ∑ v ∈ I, y v ≤ 1)

def IsFracVertexCover {V : Type*} (G : SimpleGraph V) (α : ℕ) (z : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ z v)
    ∧ (∀ v : V, z v ≤ 1)
    ∧ (∀ A : Finset V, IsIndepSet G A → A.card = α → 1 ≤ ∑ v ∈ A, z v)

def IsAlphaMatching {V : Type*} (G : SimpleGraph V) (α : ℕ) (M : Finset (Finset V)) : Prop :=
  (∀ A ∈ M, IsIndepSet G A ∧ A.card = α) ∧ (M : Set (Finset V)).PairwiseDisjoint id

def totalWeight {V : Type*} [Fintype V] [DecidableEq V] (w : Finset V → ℝ) : ℝ :=
  ∑ I : Finset V, w I

noncomputable def isolatedSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : ℕ) : Finset V :=
  univ.filter (fun v : V => ∀ B : Finset V, IsIndepSet G B → B.card = α - 1 → v ∉ B)

noncomputable def alphaUnionWithout {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : ℕ) (v : V) : Finset V :=
  (univ.filter (fun A : Finset V => IsIndepSet G A ∧ A.card = α ∧ v ∉ A)).biUnion id

noncomputable def deletedDegLoss {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : ℕ) (S₀ : Finset V) (v : V) : ℕ :=
  (univ.filter (fun B : Finset V =>
    IsIndepSet G B ∧ B.card = α - 1 ∧ v ∈ B ∧ (B ∩ S₀).Nonempty)).card

noncomputable def surrogateDeletedDeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : ℕ) (v : V) : ℕ :=
  (univ.filter (fun B' : Finset V =>
    IsIndepSet G B' ∧ B'.card = α - 2 ∧ v ∉ B'
      ∧ (∀ u ∈ B', ¬ G.Adj v u)
      ∧ (B' ∩ alphaUnionWithout G α v).Nonempty)).card

noncomputable def hyperMatchNum {V : Type*} [DecidableEq V] (H : Finset (Finset V)) : ℕ :=
  (H.powerset.filter (fun (M : Finset (Finset V)) =>
    (M : Set (Finset V)).PairwiseDisjoint id)).sup Finset.card

def IsHyperCover {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (C : Finset V) : Prop :=
  ∀ A ∈ H, (A ∩ C).Nonempty

def IsHyperFracCover {V : Type*} (H : Finset (Finset V)) (z : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ z v) ∧ (∀ A ∈ H, 1 ≤ ∑ v ∈ A, z v)

def IsPendantLeaf {V : Type*} [DecidableEq V]
    (H : Finset (Finset V)) (A : Finset V) (u : V) : Prop :=
  A ∈ H ∧ u ∈ A ∧ ∀ B ∈ H, B ≠ A → (B ∩ A).Nonempty → u ∈ B

def IsLeafPeelable {V : Type*} [DecidableEq V] (H : Finset (Finset V)) : Prop :=
  ∀ H₀ : Finset (Finset V), H₀ ⊆ H → H₀.Nonempty → ∃ A u, IsPendantLeaf H₀ A u

def pairEdges {V : Type*} [DecidableEq V] (A : Finset V) : Finset (Sym2 V) :=
  A.offDiag.image (fun p => s(p.1, p.2))

def unionVerts {V : Type*} [DecidableEq V] {m : ℕ} (D : Fin m → Finset V) : Finset V :=
  Finset.univ.biUnion D

def unionEdges {V : Type*} [DecidableEq V] {m : ℕ} (D : Fin m → Finset V) : Finset (Sym2 V) :=
  Finset.univ.biUnion (fun i => pairEdges (D i))

def nonemptySubsets (m : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter Finset.Nonempty

noncomputable def vennRegion {V : Type*} [DecidableEq V] {m : ℕ}
    (D : Fin m → Finset V) (S : Finset (Fin m)) : Finset V :=
  (unionVerts D).filter (fun v => ∀ i : Fin m, i ∈ S ↔ v ∈ D i)

noncomputable def hyperDeg {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (v : V) : ℕ :=
  (H.filter (fun B => v ∈ B)).card

noncomputable def gramMat {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (v u : V) : ℝ :=
  ∑ B ∈ H, (if v ∈ B then (1 : ℝ) else 0) * (if u ∈ B then (1 : ℝ) else 0)

noncomputable def pertMat {V : Type*} [Fintype V] [DecidableEq V]
    (H : Finset (Finset V)) (dbar : ℝ) (k : ℕ) (v u : V) : ℝ :=
  gramMat H v u / dbar - (if v = u then (1 : ℝ) else 0) - ((k : ℝ) - 1) / (Fintype.card V : ℝ)

noncomputable def offDiagCodeg {V : Type*} [DecidableEq V]
    (H_del : Finset (Finset V)) (v u : V) : ℝ :=
  if v = u then 0 else ((H_del.filter (fun B => v ∈ B ∧ u ∈ B)).card : ℝ)

def matVec {V : Type*} [Fintype V] (M : V → V → ℝ) (x : V → ℝ) (v : V) : ℝ :=
  ∑ u : V, M v u * x u

def l2Sq {V : Type*} [Fintype V] (x : V → ℝ) : ℝ :=
  ∑ v : V, (x v) ^ 2

def bernLaw {Ω : Type*} [Fintype Ω] (q : Ω → ℝ) (ξ : Ω → Bool) : ℝ :=
  ∏ e : Ω, if ξ e then q e else 1 - q e

def finExpect {α : Type*} [Fintype α] (P : α → ℝ) (f : α → ℝ) : ℝ :=
  ∑ ω : α, P ω * f ω

noncomputable def finProb {α : Type*} [Fintype α] (P : α → ℝ) (E : α → Prop) : ℝ :=
  ∑ ω ∈ univ.filter E, P ω

noncomputable def setInd {Ω : Type*} (A : Finset Ω) (ξ : Ω → Bool) : ℝ :=
  if ∀ e ∈ A, ξ e = true then 1 else 0

noncomputable def familySum {Ω : Type*} (ℱ : Finset (Finset Ω)) (ξ : Ω → Bool) : ℝ :=
  ∑ A ∈ ℱ, setInd A ξ

def boundedOverlap {Ω : Type*} [DecidableEq Ω]
    (ℱ : Finset (Finset Ω)) (D : ℝ) (ξ : Ω → Bool) : Prop :=
  ∀ A ∈ ℱ, setInd A ξ = 1 →
    ∑ B ∈ ℱ.filter (fun B => (A ∩ B).Nonempty), setInd B ξ ≤ D

def fallingPos (x D : ℝ) (r : ℕ) : ℝ :=
  ∏ j ∈ range r, max 0 (x - (j : ℝ) * D)

noncomputable def thetaCrit (p : ℝ) : ℝ :=
  2 / Real.log (1 / (1 - p))

noncomputable def heckelH (b Δ x : ℝ) : ℝ :=
  (1 - Δ + x) * (Real.log (1 - Δ + x) / Real.log b) + (Δ - x) * (1 - Δ) / 2

/-! ### Pillar 1: Exact Finite LP Duality, Isolated-Vertex Dual & Primal-Dual Equality (4 Theorems) -/

theorem weak_lp_duality_frac_chi {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Finset V → ℝ) (y : V → ℝ)
    (hw : IsFracColoring G w) (hy : IsDualWeight G y) :
    ∑ v : V, y v ≤ totalWeight w :=
  sorry

theorem universal_lp_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : ℕ) (hα : 2 ≤ α)
    (hα_max : ∀ I : Finset V, IsIndepSet G I → I.card ≤ α)
    (w : Finset V → ℝ) (z : V → ℝ)
    (hw : IsFracColoring G w) (hz : IsFracVertexCover G α z) :
    ((Fintype.card V : ℝ) - ∑ v : V, z v) / ((α : ℝ) - 1) ≤ totalWeight w :=
  sorry

theorem isolated_vertex_dual_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : ℕ) (hα : 3 ≤ α)
    (hα_max : ∀ I : Finset V, IsIndepSet G I → I.card ≤ α)
    (w : Finset V → ℝ) (z : V → ℝ) (I₀ : Finset V)
    (hI₀ : I₀ ⊆ isolatedSet G α)
    (hw : IsFracColoring G w) (hz : IsFracVertexCover G α z) :
    ((Fintype.card V : ℝ) - ∑ v : V, z v) / ((α : ℝ) - 1)
      + (I₀.card : ℝ) / (((α : ℝ) - 1) * ((α : ℝ) - 2)) ≤ totalWeight w :=
  sorry

theorem primal_dual_exact_chi_f_equality {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : ℕ) (hα : 2 ≤ α)
    (hα_max : ∀ I : Finset V, IsIndepSet G I → I.card ≤ α)
    (M : Finset (Finset V)) (z : V → ℝ) (u : Finset V → ℝ)
    (hM : IsAlphaMatching G α M)
    (hz : IsFracVertexCover G α z)
    (hnu_eq_tau : ∑ v : V, z v = (M.card : ℝ))
    (hu_nn : ∀ B : Finset V, 0 ≤ u B)
    (hu_supp : ∀ B : Finset V, u B ≠ 0 →
      IsIndepSet G B ∧ B.card = α - 1 ∧ Disjoint B (M.biUnion id))
    (hu_cov : ∀ v ∈ univ \ M.biUnion id,
      ∑ B ∈ univ.filter (fun B : Finset V => v ∈ B), u B = 1) :
    let w : Finset V → ℝ := fun I => (if I ∈ M then (1 : ℝ) else 0) + u I
    IsFracColoring G w
      ∧ totalWeight w = ((Fintype.card V : ℝ) - (M.card : ℝ)) / ((α : ℝ) - 1)
      ∧ (∀ w' : Finset V → ℝ, IsFracColoring G w' → totalWeight w ≤ totalWeight w') :=
  sorry

/-! ### Pillar 2: Zero-Conditioning `S₀`-Deletion Determinism & Linear-Hypertree Integrality (4 Theorems) -/

theorem matching_subset_alphaUnionWithout {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : ℕ) (M : Finset (Finset V))
    (hM : IsAlphaMatching G α M) {v : V} (hv : v ∉ M.biUnion id) :
    M.biUnion id ⊆ alphaUnionWithout G α v :=
  sorry

theorem deletedDegLoss_le_surrogate {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : ℕ) (hα : 2 ≤ α) (M : Finset (Finset V))
    (hM : IsAlphaMatching G α M) {v : V} (hv : v ∉ M.biUnion id) :
    deletedDegLoss G α (M.biUnion id) v ≤ surrogateDeletedDeg G α v :=
  sorry

theorem leaf_peeling_matching_recurrence {V : Type*} [DecidableEq V]
    (H : Finset (Finset V)) (A : Finset V) (u : V)
    (hleaf : IsPendantLeaf H A u) :
    let H' : Finset (Finset V) := H.filter (fun B => u ∉ B)
    hyperMatchNum H = 1 + hyperMatchNum H' :=
  sorry

theorem hypertree_konig_integrality {V : Type*} [Fintype V] [DecidableEq V]
    (H : Finset (Finset V)) (hpeel : IsLeafPeelable H) :
    ∃ C : Finset V, IsHyperCover H C ∧ C.card = hyperMatchNum H
      ∧ ∃ z : V → ℝ, IsHyperFracCover H z ∧ ∑ v : V, z v = (hyperMatchNum H : ℝ) :=
  sorry

/-! ### Pillar 3: Exact 3-Line Venn-Diagram Quadratic Energy Identity & Tight Clusters (4 Theorems) -/

theorem venn_double_edge_count_exact {V : Type*} [DecidableEq V] {m : ℕ}
    (D : Fin m → Finset V) :
    2 * (unionEdges D).card
      = ∑ S ∈ nonemptySubsets m,
          (vennRegion D S).card
            * ((∑ T ∈ (nonemptySubsets m).filter (fun T => (S ∩ T).Nonempty),
                  (vennRegion D T).card) - 1) :=
  sorry

theorem venn_quadratic_energy_identity {V : Type*} [DecidableEq V] {m k : ℕ}
    (hk : 1 ≤ k) (D : Fin m → Finset V) (hcard : ∀ i : Fin m, (D i).card = k)
    (anc : Finset (Fin m) → Fin m) (hanc : ∀ S : Finset (Fin m), S.Nonempty → anc S ∈ S) :
    2 * (unionEdges D).card
      = (k - 1) * (unionVerts D).card
        + ∑ S ∈ nonemptySubsets m,
            (vennRegion D S).card
              * ∑ T ∈ (nonemptySubsets m).filter (fun T => anc S ∉ T ∧ (S ∩ T).Nonempty),
                  (vennRegion D T).card :=
  sorry

theorem venn_quadratic_energy_pair_bound {V : Type*} [DecidableEq V] {m k : ℕ}
    (hk : 2 ≤ k) (D : Fin m → Finset V) (hcard : ∀ i : Fin m, (D i).card = k)
    (i j : Fin m) :
    ((unionVerts D).card : ℝ) - 2 * ((unionEdges D).card : ℝ) / ((k : ℝ) - 1)
      ≤ -(((D i ∩ D j).card : ℝ) * ((k : ℝ) - ((D i ∩ D j).card : ℝ))) / ((k : ℝ) - 1) :=
  sorry

theorem tight_cluster_equiv_relation {V : Type*} [DecidableEq V] {m k M : ℕ}
    (D : Fin m → Finset V) (hcard : ∀ i : Fin m, (D i).card = k)
    (hkM : 3 * M < k)
    (hdich : ∀ i j : Fin m, (D i ∩ D j).card < M ∨ k - M < (D i ∩ D j).card) :
    Equivalence (fun i j : Fin m => k - M < (D i ∩ D j).card) :=
  sorry

/-! ### Pillars 4 & 5: Row-Sum Identity, Schur Test, Truncated Neumann & Sherman–Morrison (6 Theorems) -/

theorem gram_row_sum_identity {V : Type*} [Fintype V] [DecidableEq V]
    (H : Finset (Finset V)) (k : ℕ) (hunif : ∀ B ∈ H, B.card = k) (v : V) :
    ∑ u : V, gramMat H v u = (k : ℝ) * (hyperDeg H v : ℝ) :=
  sorry

theorem pertMat_ones_exact {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : Finset (Finset V)) (dbar : ℝ) (hdbar : dbar ≠ 0) (k : ℕ)
    (hunif : ∀ B ∈ H, B.card = k) (v : V) :
    matVec (pertMat H dbar k) (fun _ => 1) v = (k : ℝ) * ((hyperDeg H v : ℝ) / dbar - 1) :=
  sorry

theorem schur_test_symmetric_nonneg {V : Type*} [Fintype V]
    (M : V → V → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hnn : ∀ u v : V, 0 ≤ M u v)
    (hsym : ∀ u v : V, M u v = M v u)
    (hrow : ∀ u : V, ∑ v : V, M u v ≤ R)
    (x : V → ℝ) :
    l2Sq (matVec M x) ≤ R ^ 2 * l2Sq x :=
  sorry

theorem codeg_deletion_schur_bound {V : Type*} [Fintype V] [DecidableEq V]
    (H_del : Finset (Finset V)) (k : ℕ) (hk : 1 ≤ k) (Δ_max : ℝ) (hΔ : 0 ≤ Δ_max)
    (hcard : ∀ B ∈ H_del, B.card ≤ k)
    (hdeg : ∀ v : V, (hyperDeg H_del v : ℝ) ≤ Δ_max)
    (x : V → ℝ) :
    (∀ u : V, ∑ v : V, offDiagCodeg H_del u v ≤ ((k : ℝ) - 1) * (hyperDeg H_del u : ℝ))
      ∧ l2Sq (matVec (offDiagCodeg H_del) x)
          ≤ (((k : ℝ) - 1) * Δ_max) ^ 2 * l2Sq x :=
  sorry

theorem neumann_truncated_linf_certificate {V : Type*} [Fintype V]
    (E : V → V → ℝ) (η M ε₁ : ℝ)
    (hη0 : 0 ≤ η) (hη1 : η < 1) (hM : 0 ≤ M) (hε₁ : 0 ≤ ε₁)
    (hOp2 : ∀ x : V → ℝ, l2Sq (matVec E x) ≤ η ^ 2 * l2Sq x)
    (hOpInf : ∀ v : V, ∑ u : V, |E v u| ≤ M)
    (hE1 : ∀ v : V, |matVec E (fun _ => 1) v| ≤ ε₁)
    (t : ℕ) :
    (∃! w : V → ℝ, ∀ v : V, w v + matVec E w v = 1)
      ∧ ∀ w : V → ℝ, (∀ v : V, w v + matVec E w v = 1) →
          (∀ v : V, |w v - 1|
            ≤ ε₁ * (∑ j ∈ range t, M ^ j)
              + Real.sqrt (Fintype.card V : ℝ) * η ^ t * ε₁ / (1 - η))
          ∧ (ε₁ * (∑ j ∈ range t, M ^ j)
              + Real.sqrt (Fintype.card V : ℝ) * η ^ t * ε₁ / (1 - η) < 1 →
            ∀ v : V, 0 < w v) :=
  sorry

theorem end_to_end_neumann_sherman_morrison_certificate
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : Finset (Finset V)) (dbar : ℝ) (hdbar : 0 < dbar) (k : ℕ) (hk : 2 ≤ k)
    (hunif : ∀ B ∈ H, B.card = k)
    (η M ε₁ : ℝ) (hη0 : 0 ≤ η) (hη1 : η < 1) (hM : 0 ≤ M) (hε₁ : 0 ≤ ε₁)
    (hOp2 : ∀ x : V → ℝ, l2Sq (matVec (pertMat H dbar k) x) ≤ η ^ 2 * l2Sq x)
    (hOpInf : ∀ v : V, ∑ u : V, |pertMat H dbar k v u| ≤ M)
    (hE1 : ∀ v : V, |matVec (pertMat H dbar k) (fun _ => 1) v| ≤ ε₁)
    (t : ℕ)
    (hcert : ε₁ * (∑ j ∈ range t, M ^ j)
      + Real.sqrt (Fintype.card V : ℝ) * η ^ t * ε₁ / (1 - η) < 1) :
    ∃ u : Finset V → ℝ,
      (∀ B ∈ H, 0 < u B)
        ∧ (∀ B : Finset V, 0 ≤ u B)
        ∧ (∀ B : Finset V, B ∉ H → u B = 0)
        ∧ (∀ v : V, ∑ B ∈ H.filter (fun B => v ∈ B), u B = 1)
        ∧ (∑ B ∈ H, u B = (Fintype.card V : ℝ) / (k : ℝ)) :=
  sorry

/-! ### Pillar 6: Janson–Ruciński Factorial Moments, Hypergeometric Transfer & Heckel Transition (6 Theorems) -/

theorem janson_rucinski_recursive_factorial_moment {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (q : Ω → ℝ) (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∀ e, q e ≤ 1)
    (D : ℝ) (r : ℕ) :
    ∀ ℱ : Finset (Finset Ω),
      finExpect (bernLaw q) (fun ξ =>
        (if boundedOverlap ℱ D ξ then (1 : ℝ) else 0) * fallingPos (familySum ℱ ξ) D r)
        ≤ (finExpect (bernLaw q) (familySum ℱ)) ^ r :=
  sorry

theorem factorial_moment_upper_tail_moderate {α : Type*} [Fintype α]
    (P : α → ℝ) (X : α → ℝ) (G : α → Prop) (D μ t : ℝ)
    (hP_nn : ∀ ω, 0 ≤ P ω) (hD : 0 < D) (hμ : 0 < μ) (ht_le : t ≤ μ)
    (hmom : ∀ r : ℕ, 1 ≤ r →
      finExpect P (fun ω => (if G ω then (1 : ℝ) else 0) * fallingPos (X ω) D r) ≤ μ ^ r) :
    (2 * D ≤ t →
      finProb P (fun ω => μ + t ≤ X ω ∧ G ω) ≤ Real.exp (-t ^ 2 / (12 * D * μ)))
    ∧ (6 * D ≤ t →
      finProb P (fun ω => μ + t ≤ X ω ∧ G ω) ≤ Real.exp (-t ^ 2 / (8 * D * μ))) :=
  sorry

theorem factorial_moment_upper_tail_large_and_sparse {α : Type*} [Fintype α]
    (P : α → ℝ) (X : α → ℝ) (G : α → Prop) (D μ : ℝ) (r : ℕ)
    (hP_nn : ∀ ω, 0 ≤ P ω) (hD : 0 < D) (hμ : 0 < μ)
    (hmom : finExpect P (fun ω => (if G ω then (1 : ℝ) else 0) * fallingPos (X ω) D r) ≤ μ ^ r) :
    (∀ T : ℝ, (r : ℝ) * D + Real.exp 1 * μ ≤ T →
      finProb P (fun ω => T ≤ X ω ∧ G ω) ≤ Real.exp (-(r : ℝ)))
    ∧ finProb P (fun ω => (r : ℝ) * D ≤ X ω ∧ G ω)
        ≤ μ ^ r / ((r.factorial : ℝ) * D ^ r) :=
  sorry

theorem hypergeom_nonedge_le_binom_power {N m e : ℕ}
    (hN : 1 ≤ N) (hme : m + e ≤ N) :
    ((N - e).choose m : ℝ) / (N.choose m : ℝ) ≤ (1 - (m : ℝ) / (N : ℝ)) ^ e :=
  sorry

theorem heckel_threshold_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (thetaCrit p < 1 ↔ 1 - Real.exp (-2) < p)
      ∧ (1 ≤ thetaCrit p ↔ p ≤ 1 - Real.exp (-2)) :=
  sorry

theorem heckel_supercritical_collapse {p Δ : ℝ}
    (hp_sup : 1 - Real.exp (-2) < p) (hp1 : p < 1)
    (hΔ_lt : Δ < 1 - thetaCrit p) :
    heckelH (1 / (1 - p)) Δ Δ = 0
      ∧ ∀ x : ℝ, 0 ≤ x → x < Δ → 0 < heckelH (1 / (1 - p)) Δ x :=
  sorry

end PalomarChifExact

end
