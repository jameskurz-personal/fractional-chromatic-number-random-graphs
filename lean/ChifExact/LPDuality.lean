module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic

/-!
# Pillar 1: Exact Finite LP Duality, Isolated-Vertex Dual, and Primal-Dual Equality for `χ_f(G)`

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

First-principles Lean 4.37.0 formalization of Lemma 2.2 (Parts 1, 2, and 3) on an
arbitrary finite `SimpleGraph V`:

1. `weak_lp_duality_frac_chi`: unconditional weak LP duality `∑ v, y v ≤ ∑ I, w I` between any
   valid fractional colouring `w` and any dual vertex weighting `y`.
2. `isolated_vertex_indep_card_le`: every independent set meeting `isolatedSet G α` (vertices in
   no `(α - 1)`-independent set) has cardinality at most `α - 2`.
3. `universal_lp_lower_bound`: exact Lemma 2.2(1) universal lower bound
   `(|V| - ∑ v, z v) / (α - 1) ≤ totalWeight w` for any fractional vertex cover `z` of `H_α(G)`.
4. `isolated_vertex_dual_lower_bound`: exact Lemma 2.2(2) improved lower bound
   `(|V| - ∑ v, z v) / (α - 1) + |I₀| / ((α - 1)(α - 2)) ≤ totalWeight w` for any
   `I₀ ⊆ isolatedSet G α`.
5. `matching_card_le_frac_cover`: weak LP duality `|M| ≤ ∑ v, z v` for any `α`-matching `M` and
   fractional vertex cover `z` of `H_α(G)`.
6. `primal_dual_exact_chi_f_equality`: exact Lemma 2.2(3) primal-dual equality
   `totalWeight w = (|V| - |M|) / (α - 1)` and global LP optimality `∀ w', totalWeight w ≤ totalWeight w'`
   whenever `ν = τ*` and `H_{α - 1}(G - S₀)` admits a nonnegative unit-covering weight vector.
-/

@[expose] public section

namespace ChifExact

open Finset
open scoped Classical

/-! ### Core Graph, Fractional Colouring, and Hypergraph Cover Definitions -/

/-- An independent set of a finite `SimpleGraph V` as a `Finset V`. -/
def IsIndepSet {V : Type*} (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v

/-- A valid fractional proper colouring `w : Finset V → ℝ` of `G`. -/
def IsFracColoring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Finset V → ℝ) : Prop :=
  (∀ I : Finset V, 0 ≤ w I)
    ∧ (∀ I : Finset V, w I ≠ 0 → IsIndepSet G I)
    ∧ (∀ v : V, 1 ≤ ∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), w I)

/-- A valid dual vertex weighting `y : V → ℝ` for the fractional chromatic LP of `G`. -/
def IsDualWeight {V : Type*} (G : SimpleGraph V) (y : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ y v) ∧ (∀ I : Finset V, IsIndepSet G I → ∑ v ∈ I, y v ≤ 1)

/-- A valid fractional vertex cover `z : V → ℝ` of the `α`-independent-set hypergraph `H_α(G)`. -/
def IsFracVertexCover {V : Type*} (G : SimpleGraph V) (α : ℕ) (z : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ z v)
    ∧ (∀ v : V, z v ≤ 1)
    ∧ (∀ A : Finset V, IsIndepSet G A → A.card = α → 1 ≤ ∑ v ∈ A, z v)

/-- A pairwise vertex-disjoint matching `M` of `α`-independent sets in `G`. -/
def IsAlphaMatching {V : Type*} (G : SimpleGraph V) (α : ℕ) (M : Finset (Finset V)) : Prop :=
  (∀ A ∈ M, IsIndepSet G A ∧ A.card = α) ∧ (M : Set (Finset V)).PairwiseDisjoint id

/-- Total weight `∑ I, w I` of a fractional colouring. -/
def totalWeight {V : Type*} [Fintype V] [DecidableEq V] (w : Finset V → ℝ) : ℝ :=
  ∑ I : Finset V, w I

/-- Vertices of `G` contained in no `(α - 1)`-independent set (`deg_{H_{α-1}(G)}(v) = 0`). -/
noncomputable def isolatedSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : ℕ) : Finset V :=
  univ.filter (fun v : V => ∀ B : Finset V, IsIndepSet G B → B.card = α - 1 → v ∉ B)

/-! ### Helper Lemmas -/

lemma isIndepSet_subset {V : Type*} {G : SimpleGraph V} {A B : Finset V}
    (hB : IsIndepSet G B) (hAB : A ⊆ B) : IsIndepSet G A :=
  fun _ hu _ hv => hB _ (hAB hu) _ (hAB hv)

/-! ### Theorem 1: Unconditional Weak LP Duality for `χ_f(G)` -/

theorem weak_lp_duality_frac_chi {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Finset V → ℝ) (y : V → ℝ)
    (hw : IsFracColoring G w) (hy : IsDualWeight G y) :
    ∑ v : V, y v ≤ totalWeight w := by
  rcases hw with ⟨hw_nn, hw_indep, hw_cov⟩
  rcases hy with ⟨hy_nn, hy_indep⟩
  have h1 : ∑ v : V, y v ≤ ∑ v : V, y v * ∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), w I := by
    refine Finset.sum_le_sum fun v _ => ?_
    have hcov := hw_cov v
    have hmul := mul_le_mul_of_nonneg_left hcov (hy_nn v)
    simpa using hmul
  have hswap :
      ∑ v : V, y v * ∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), w I
        = ∑ I : Finset V, w I * ∑ v ∈ I, y v := by
    calc
      ∑ v : V, y v * ∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), w I
          = ∑ v : V, ∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), y v * w I := by
            refine Finset.sum_congr rfl fun v _ => Finset.mul_sum _ _ _
      _ = ∑ v : V, ∑ I : Finset V, if v ∈ I then y v * w I else 0 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_filter]
      _ = ∑ I : Finset V, ∑ v : V, if v ∈ I then y v * w I else 0 := Finset.sum_comm
      _ = ∑ I : Finset V, ∑ v ∈ I, y v * w I := by
            refine Finset.sum_congr rfl fun I _ => ?_
            rw [← Finset.sum_filter]
            congr 1
            ext v
            simp
      _ = ∑ I : Finset V, w I * ∑ v ∈ I, y v := by
            refine Finset.sum_congr rfl fun I _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => mul_comm _ _
  have h2 : ∑ I : Finset V, w I * ∑ v ∈ I, y v ≤ totalWeight w := by
    unfold totalWeight
    refine Finset.sum_le_sum fun I _ => ?_
    by_cases hI : w I = 0
    · simp [hI]
    · have hind : IsIndepSet G I := hw_indep I hI
      have hsum : ∑ v ∈ I, y v ≤ 1 := hy_indep I hind
      have hmul := mul_le_mul_of_nonneg_left hsum (hw_nn I)
      simpa using hmul
  linarith

/-! ### Theorem 2: Independent Sets Meeting `isolatedSet G α` Have Size `≤ α - 2` -/

theorem isolated_vertex_indep_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : ℕ) (hα : 2 ≤ α)
    {v : V} (hv : v ∈ isolatedSet G α) {B : Finset V}
    (hB_ind : IsIndepSet G B) (hvB : v ∈ B) :
    B.card ≤ α - 2 := by
  by_contra hgt
  have hge : α - 1 ≤ B.card := by omega
  have herase : α - 2 ≤ (B.erase v).card := by
    rw [Finset.card_erase_of_mem hvB]
    omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq herase
  have hv_not_S : v ∉ S := fun h => (Finset.mem_erase.mp (hS_sub h)).1 rfl
  let B' : Finset V := insert v S
  have hB'_sub : B' ⊆ B := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | huS
    · exact hvB
    · exact Finset.erase_subset v B (hS_sub huS)
  have hB'_ind : IsIndepSet G B' := isIndepSet_subset hB_ind hB'_sub
  have hB'_card : B'.card = α - 1 := by
    rw [Finset.card_insert_of_notMem hv_not_S, hS_card]
    omega
  have hv_iso := (Finset.mem_filter.mp hv).2
  exact hv_iso B' hB'_ind hB'_card (Finset.mem_insert_self v S)

/-! ### Theorem 3: Universal Deterministic LP Lower Bound (Lemma 2.2(1)) -/

theorem universal_lp_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : ℕ) (hα : 2 ≤ α)
    (hα_max : ∀ I : Finset V, IsIndepSet G I → I.card ≤ α)
    (w : Finset V → ℝ) (z : V → ℝ)
    (hw : IsFracColoring G w) (hz : IsFracVertexCover G α z) :
    ((Fintype.card V : ℝ) - ∑ v : V, z v) / ((α : ℝ) - 1) ≤ totalWeight w := by
  rcases hz with ⟨hz_nn, hz_le1, hz_cov⟩
  have hα_pos : (0 : ℝ) < (α : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
    linarith
  let y : V → ℝ := fun v => (1 - z v) / ((α : ℝ) - 1)
  have hy : IsDualWeight G y := by
    refine ⟨?_, ?_⟩
    · intro v
      exact div_nonneg (by linarith [hz_le1 v]) hα_pos.le
    · intro I hI_ind
      have hcard : I.card ≤ α := hα_max I hI_ind
      have hsum_y : ∑ v ∈ I, y v = ((I.card : ℝ) - ∑ v ∈ I, z v) / ((α : ℝ) - 1) := by
        simp only [y]
        rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_y, div_le_one hα_pos]
      by_cases heq : I.card = α
      · have hcov : 1 ≤ ∑ v ∈ I, z v := hz_cov I hI_ind heq
        have hI_eq : (I.card : ℝ) = (α : ℝ) := by exact_mod_cast heq
        linarith
      · have hlt : I.card ≤ α - 1 := by omega
        have hI_le : (I.card : ℝ) ≤ (α : ℝ) - 1 := by
          have : ((I.card : ℕ) : ℝ) ≤ ((α - 1 : ℕ) : ℝ) := by exact_mod_cast hlt
          rw [Nat.cast_sub (by omega : 1 ≤ α), Nat.cast_one] at this
          exact this
        have hz_sum_nn : 0 ≤ ∑ v ∈ I, z v := Finset.sum_nonneg fun v _ => hz_nn v
        linarith
  have hdual := weak_lp_duality_frac_chi G w y hw hy
  have hsum_univ : ∑ v : V, y v = ((Fintype.card V : ℝ) - ∑ v : V, z v) / ((α : ℝ) - 1) := by
    simp only [y]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
  linarith

/-! ### Theorem 4: Improved Isolated-Vertex Dual Lower Bound (Lemma 2.2(2)) -/

theorem isolated_vertex_dual_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : ℕ) (hα : 3 ≤ α)
    (hα_max : ∀ I : Finset V, IsIndepSet G I → I.card ≤ α)
    (w : Finset V → ℝ) (z : V → ℝ) (I₀ : Finset V)
    (hI₀ : I₀ ⊆ isolatedSet G α)
    (hw : IsFracColoring G w) (hz : IsFracVertexCover G α z) :
    ((Fintype.card V : ℝ) - ∑ v : V, z v) / ((α : ℝ) - 1)
      + (I₀.card : ℝ) / (((α : ℝ) - 1) * ((α : ℝ) - 2)) ≤ totalWeight w := by
  rcases hz with ⟨hz_nn, hz_le1, hz_cov⟩
  have hα1_pos : (0 : ℝ) < (α : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
    linarith
  have hα2_pos : (0 : ℝ) < (α : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
    linarith
  let y : V → ℝ := fun v =>
    if v ∈ I₀ then 1 / ((α : ℝ) - 2) else (1 - z v) / ((α : ℝ) - 1)
  have hy_le_inv2 : ∀ v : V, y v ≤ 1 / ((α : ℝ) - 2) := by
    intro v
    dsimp only [y]
    split_ifs
    · exact le_rfl
    · have h1 : (1 - z v) / ((α : ℝ) - 1) ≤ 1 / ((α : ℝ) - 1) :=
        div_le_div_of_nonneg_right (by linarith [hz_nn v]) hα1_pos.le
      have h2 : 1 / ((α : ℝ) - 1) ≤ 1 / ((α : ℝ) - 2) :=
        one_div_le_one_div_of_le hα2_pos (by linarith)
      exact h1.trans h2
  have hy : IsDualWeight G y := by
    refine ⟨?_, ?_⟩
    · intro v
      dsimp only [y]
      split_ifs
      · exact div_nonneg zero_le_one hα2_pos.le
      · exact div_nonneg (by linarith [hz_le1 v]) hα1_pos.le
    · intro B hB_ind
      by_cases hmeet : (B ∩ I₀).Nonempty
      · rcases hmeet with ⟨v, hv⟩
        rcases Finset.mem_inter.mp hv with ⟨hvB, hvI₀⟩
        have hcard : B.card ≤ α - 2 :=
          isolated_vertex_indep_card_le G α (by omega) (hI₀ hvI₀) hB_ind hvB
        have hB_le : (B.card : ℝ) ≤ (α : ℝ) - 2 := by
          have : ((B.card : ℕ) : ℝ) ≤ ((α - 2 : ℕ) : ℝ) := by exact_mod_cast hcard
          rw [Nat.cast_sub (by omega : 2 ≤ α), Nat.cast_ofNat] at this
          exact this
        calc
          ∑ u ∈ B, y u ≤ ∑ _u ∈ B, (1 / ((α : ℝ) - 2)) :=
            Finset.sum_le_sum fun u _ => hy_le_inv2 u
          _ = (B.card : ℝ) / ((α : ℝ) - 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
          _ ≤ 1 := (div_le_one hα2_pos).2 hB_le
      · have hdisj : ∀ u ∈ B, u ∉ I₀ := by
          intro u huB huI₀
          exact hmeet ⟨u, Finset.mem_inter.mpr ⟨huB, huI₀⟩⟩
        have hsum_y : ∑ u ∈ B, y u = ((B.card : ℝ) - ∑ u ∈ B, z u) / ((α : ℝ) - 1) := by
          have hcongr : ∑ u ∈ B, y u = ∑ u ∈ B, (1 - z u) / ((α : ℝ) - 1) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            simp only [y, hdisj u hu, ↓reduceIte]
          rw [hcongr, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
            nsmul_eq_mul, mul_one]
        rw [hsum_y, div_le_one hα1_pos]
        have hcard : B.card ≤ α := hα_max B hB_ind
        by_cases heq : B.card = α
        · have hcov : 1 ≤ ∑ u ∈ B, z u := hz_cov B hB_ind heq
          have hB_eq : (B.card : ℝ) = (α : ℝ) := by exact_mod_cast heq
          linarith
        · have hlt : B.card ≤ α - 1 := by omega
          have hB_le : (B.card : ℝ) ≤ (α : ℝ) - 1 := by
            have : ((B.card : ℕ) : ℝ) ≤ ((α - 1 : ℕ) : ℝ) := by exact_mod_cast hlt
            rw [Nat.cast_sub (by omega : 1 ≤ α), Nat.cast_one] at this
            exact this
          have hz_sum_nn : 0 ≤ ∑ u ∈ B, z u := Finset.sum_nonneg fun u _ => hz_nn u
          linarith
  have hdual := weak_lp_duality_frac_chi G w y hw hy
  have hsplit :
      ∑ v : V, y v = (∑ v ∈ I₀, y v) + (∑ v ∈ univ \ I₀, y v) := by
    have hunion : I₀ ∪ (univ \ I₀) = univ := Finset.union_sdiff_of_subset (Finset.subset_univ I₀)
    have hdisj : Disjoint I₀ (univ \ I₀) := disjoint_sdiff_self_right
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj]
  have hpart1 : ∑ v ∈ I₀, y v = (I₀.card : ℝ) / ((α : ℝ) - 2) := by
    have hcongr : ∑ v ∈ I₀, y v = ∑ _v ∈ I₀, (1 / ((α : ℝ) - 2)) :=
      Finset.sum_congr rfl fun v hv => by simp only [y, hv, ↓reduceIte]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hpart2 :
      ∑ v ∈ univ \ I₀, y v
        = (((Fintype.card V : ℝ) - (I₀.card : ℝ)) - ∑ v ∈ univ \ I₀, z v) / ((α : ℝ) - 1) := by
    have hcongr : ∑ v ∈ univ \ I₀, y v = ∑ v ∈ univ \ I₀, (1 - z v) / ((α : ℝ) - 1) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv_not : v ∉ I₀ := (Finset.mem_sdiff.mp hv).2
      simp only [y, hv_not, ↓reduceIte]
    have hcard_sdiff : ((univ \ I₀).card : ℝ) = (Fintype.card V : ℝ) - (I₀.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I₀), Finset.card_univ]
      rw [Nat.cast_sub (Finset.card_le_univ I₀)]
    rw [hcongr, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one, hcard_sdiff]
  have hz_sdiff_le : ∑ v ∈ univ \ I₀, z v ≤ ∑ v : V, z v := by
    refine Finset.sum_le_univ_sum_of_nonneg hz_nn
  have hpart2_ge :
      (((Fintype.card V : ℝ) - (I₀.card : ℝ)) - ∑ v : V, z v) / ((α : ℝ) - 1)
        ≤ ∑ v ∈ univ \ I₀, y v := by
    rw [hpart2]
    exact div_le_div_of_nonneg_right (by linarith) hα1_pos.le
  have halg :
      ((Fintype.card V : ℝ) - ∑ v : V, z v) / ((α : ℝ) - 1)
        + (I₀.card : ℝ) / (((α : ℝ) - 1) * ((α : ℝ) - 2))
        = (I₀.card : ℝ) / ((α : ℝ) - 2)
          + (((Fintype.card V : ℝ) - (I₀.card : ℝ)) - ∑ v : V, z v) / ((α : ℝ) - 1) := by
    have h1 : ((α : ℝ) - 1) ≠ 0 := hα1_pos.ne'
    have h2 : ((α : ℝ) - 2) ≠ 0 := hα2_pos.ne'
    field_simp
    ring
  linarith

/-! ### Theorem 5: Weak Duality `|M| ≤ ∑ v, z v` Between Matchings and Fractional Covers -/

theorem matching_card_le_frac_cover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : ℕ) (M : Finset (Finset V)) (z : V → ℝ)
    (hM : IsAlphaMatching G α M) (hz : IsFracVertexCover G α z) :
    (M.card : ℝ) ≤ ∑ v : V, z v := by
  rcases hM with ⟨hM_sets, hM_disj⟩
  rcases hz with ⟨hz_nn, _, hz_cov⟩
  calc
    (M.card : ℝ) = ∑ _A ∈ M, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ A ∈ M, ∑ v ∈ A, z v := by
      refine Finset.sum_le_sum fun A hA => ?_
      rcases hM_sets A hA with ⟨hA_ind, hA_card⟩
      exact hz_cov A hA_ind hA_card
    _ = ∑ v ∈ M.biUnion id, z v := (Finset.sum_biUnion hM_disj).symm
    _ ≤ ∑ v : V, z v := Finset.sum_le_univ_sum_of_nonneg hz_nn

/-! ### Theorem 6: Exact Primal-Dual Matching Equality (Lemma 2.2(3)) -/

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
      ∧ (∀ w' : Finset V → ℝ, IsFracColoring G w' → totalWeight w ≤ totalWeight w') := by
  intro w
  rcases hM with ⟨hM_sets, hM_disj⟩
  have hα_pos : (0 : ℝ) < (α : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
    linarith
  have hS0_card : (M.biUnion id).card = α * M.card := by
    rw [Finset.card_biUnion hM_disj]
    calc
      ∑ A ∈ M, A.card = ∑ _A ∈ M, α := Finset.sum_congr rfl fun A hA => (hM_sets A hA).2
      _ = M.card * α := by rw [Finset.sum_const, smul_eq_mul]
      _ = α * M.card := mul_comm _ _
  have hw_col : IsFracColoring G w := by
    refine ⟨?_, ?_, ?_⟩
    · intro I
      dsimp only [w]
      split_ifs
      · linarith [hu_nn I]
      · linarith [hu_nn I]
    · intro I hI
      dsimp only [w] at hI
      by_cases hIM : I ∈ M
      · exact (hM_sets I hIM).1
      · simp only [hIM, ↓reduceIte, zero_add] at hI
        exact (hu_supp I hI).1
    · intro v
      by_cases hvS : v ∈ M.biUnion id
      · obtain ⟨A, hAM, hvA⟩ := Finset.mem_biUnion.mp hvS
        have hA_filt : A ∈ univ.filter (fun I : Finset V => v ∈ I) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ A, hvA⟩
        have h1 : w A ≤ ∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), w I :=
          Finset.single_le_sum (f := w) (fun I _ => by
            dsimp only [w]; split_ifs <;> linarith [hu_nn I]) hA_filt
        have hwA : 1 ≤ w A := by
          dsimp only [w]
          simp only [hAM, ↓reduceIte]
          linarith [hu_nn A]
        linarith
      · have hv_rem : v ∈ univ \ M.biUnion id :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩
        have hge :
            ∑ B ∈ univ.filter (fun B : Finset V => v ∈ B), u B
              ≤ ∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), w I := by
          refine Finset.sum_le_sum fun I _ => ?_
          dsimp only [w]
          split_ifs <;> linarith
        linarith [hu_cov v hv_rem]
  have hu_total :
      ((α : ℝ) - 1) * ∑ B : Finset V, u B = (Fintype.card V : ℝ) - (α : ℝ) * (M.card : ℝ) := by
    have hrem_card :
        ((univ \ M.biUnion id).card : ℝ) = (Fintype.card V : ℝ) - (α : ℝ) * (M.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hS0_card]
      have hle : α * M.card ≤ Fintype.card V := by
        rw [← hS0_card]
        exact Finset.card_le_univ _
      rw [Nat.cast_sub hle, Nat.cast_mul]
    have hsum_rem :
        ∑ v ∈ univ \ M.biUnion id, ∑ B ∈ univ.filter (fun B : Finset V => v ∈ B), u B
          = ((univ \ M.biUnion id).card : ℝ) := by
      calc
        ∑ v ∈ univ \ M.biUnion id, ∑ B ∈ univ.filter (fun B : Finset V => v ∈ B), u B
            = ∑ _v ∈ univ \ M.biUnion id, (1 : ℝ) :=
              Finset.sum_congr rfl fun v hv => hu_cov v hv
        _ = ((univ \ M.biUnion id).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hswap :
        ∑ v ∈ univ \ M.biUnion id, ∑ B ∈ univ.filter (fun B : Finset V => v ∈ B), u B
          = ∑ B : Finset V, ((B ∩ (univ \ M.biUnion id)).card : ℝ) * u B := by
      calc
        ∑ v ∈ univ \ M.biUnion id, ∑ B ∈ univ.filter (fun B : Finset V => v ∈ B), u B
            = ∑ v ∈ univ \ M.biUnion id, ∑ B : Finset V, if v ∈ B then u B else 0 := by
              refine Finset.sum_congr rfl fun v _ => Finset.sum_filter _ _
        _ = ∑ B : Finset V, ∑ v ∈ univ \ M.biUnion id, if v ∈ B then u B else 0 :=
              Finset.sum_comm
        _ = ∑ B : Finset V, ∑ _v ∈ B ∩ (univ \ M.biUnion id), u B := by
              refine Finset.sum_congr rfl fun B _ => ?_
              rw [← Finset.sum_filter]
              congr 1
              ext v
              simp [and_comm]
        _ = ∑ B : Finset V, ((B ∩ (univ \ M.biUnion id)).card : ℝ) * u B := by
              refine Finset.sum_congr rfl fun B _ => by rw [Finset.sum_const, nsmul_eq_mul]
    have hcoeff :
        ∑ B : Finset V, ((B ∩ (univ \ M.biUnion id)).card : ℝ) * u B
          = ((α : ℝ) - 1) * ∑ B : Finset V, u B := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      by_cases hB : u B = 0
      · simp [hB]
      · rcases hu_supp B hB with ⟨_, hB_card, hB_disj⟩
        have hsub : B ⊆ univ \ M.biUnion id := by
          intro v hvB
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_left.mp hB_disj hvB⟩
        rw [Finset.inter_eq_left.mpr hsub, hB_card, Nat.cast_sub (by omega : 1 ≤ α), Nat.cast_one]
    linarith
  have hw_tot : totalWeight w = ((Fintype.card V : ℝ) - (M.card : ℝ)) / ((α : ℝ) - 1) := by
    have hsplit : totalWeight w = (M.card : ℝ) + ∑ B : Finset V, u B := by
      unfold totalWeight
      dsimp only [w]
      rw [Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_filter]
      have hfilt : univ.filter (fun I : Finset V => I ∈ M) = M := by
        ext I; simp
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsplit]
    have hne : ((α : ℝ) - 1) ≠ 0 := hα_pos.ne'
    have hu_eq :
        ∑ B : Finset V, u B = ((Fintype.card V : ℝ) - (α : ℝ) * (M.card : ℝ)) / ((α : ℝ) - 1) := by
      field_simp [hne]
      linarith
    rw [hu_eq]
    field_simp [hne]
    ring
  refine ⟨hw_col, hw_tot, ?_⟩
  intro w' hw'
  have hlb := universal_lp_lower_bound G α hα hα_max w' z hw' hz
  rw [hnu_eq_tau] at hlb
  linarith

end ChifExact

end
