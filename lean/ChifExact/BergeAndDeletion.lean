module

public import ChifExact.LPDuality
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic

/-!
# Pillar 2: Zero-Conditioning `S₀`-Deletion Determinism and Linear-Hypertree König Integrality

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

First-principles Lean 4.37.0 formalization of Lemma 4.3 (zero-conditioning `S₀`-deletion
determinism) and Lemma 3.1 / 3.3 (linear-hypertree leaf-peeling matching recurrence and König
integrality `ν(H) = τ*(H) = τ(H)`):

1. `matching_subset_alphaUnionWithout`: for ANY `α`-matching `M` with vertex union `S₀` and any
   `v ∉ S₀`, `S₀ ⊆ alphaUnionWithout G α v` deterministically (independent of which matching `M`
   is selected).
2. `alphaUnionWithout_depends_only_on_induced`: `alphaUnionWithout G α v` depends exclusively on
   the induced subgraph `G - v` (zero dependence on edges incident to `v`).
3. `deletedDegLoss_le_surrogate`: exact deterministic upper bound `Δd_v ≤ Z_v` for every `v ∉ S₀`
   (Lemma 4.3(1) core).
4. `hyperMatchNum_le_card_and_cover`: unconditional finite weak duality `ν(H) ≤ |H|`,
   `ν(H) ≤ τ*(H)`, and `ν(H) ≤ τ(H)` for any finite hypergraph `H : Finset (Finset V)`.
5. `star_hypergraph_matching_eq_one`: exact matching number `ν(H) = τ*(H) = 1` for any nonempty
   star hypergraph sharing a common center vertex.
6. `leaf_peeling_matching_recurrence`: exact leaf-peeling matching recurrence
   `ν(H) = 1 + ν(H')` when removing the star of a pendant hyperedge's articulation vertex `u`.
7. `hypertree_konig_integrality`: first-principles proof by strong induction on `|H|` that every
   leaf-peelable linear hypertree admits an integer vertex cover `C` with `|C| = ν(H)`, yielding
   exact LP integrality `ν(H) = τ*(H) = τ(H)`.
-/

@[expose] public section

namespace ChifExact

open Finset
open scoped Classical

/-! ### Zero-Conditioning `S₀`-Deletion Definitions -/

/-- Vertex union `S_{-v}` of all `α`-independent sets of `G` avoiding vertex `v` (equivalently,
all `α`-independent sets of the induced subgraph `G - v`). -/
noncomputable def alphaUnionWithout {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : ℕ) (v : V) : Finset V :=
  (univ.filter (fun A : Finset V => IsIndepSet G A ∧ A.card = α ∧ v ∉ A)).biUnion id

/-- Degree loss `Δd_v` of vertex `v` in `H_{α-1}(G)` upon deleting a vertex set `S₀`. -/
noncomputable def deletedDegLoss {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : ℕ) (S₀ : Finset V) (v : V) : ℕ :=
  (univ.filter (fun B : Finset V =>
    IsIndepSet G B ∧ B.card = α - 1 ∧ v ∈ B ∧ (B ∩ S₀).Nonempty)).card

/-- Zero-conditioning surrogate `Z_v` counting `(α-2)`-independent sets `B'` in `G - v`
non-adjacent to `v` that intersect `S_{-v} = alphaUnionWithout G α v`. -/
noncomputable def surrogateDeletedDeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : ℕ) (v : V) : ℕ :=
  (univ.filter (fun B' : Finset V =>
    IsIndepSet G B' ∧ B'.card = α - 2 ∧ v ∉ B'
      ∧ (∀ u ∈ B', ¬ G.Adj v u)
      ∧ (B' ∩ alphaUnionWithout G α v).Nonempty)).card

/-! ### Finite Hypergraph Matching and Cover Definitions -/

/-- Maximum matching number `ν(H)` of a finite hypergraph `H : Finset (Finset V)`. -/
noncomputable def hyperMatchNum {V : Type*} [DecidableEq V] (H : Finset (Finset V)) : ℕ :=
  (H.powerset.filter (fun (M : Finset (Finset V)) =>
    (M : Set (Finset V)).PairwiseDisjoint id)).sup Finset.card

/-- An integer vertex cover `C : Finset V` of a finite hypergraph `H`. -/
def IsHyperCover {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (C : Finset V) : Prop :=
  ∀ A ∈ H, (A ∩ C).Nonempty

/-- A fractional vertex cover `z : V → ℝ` of a finite hypergraph `H`. -/
def IsHyperFracCover {V : Type*} (H : Finset (Finset V)) (z : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ z v) ∧ (∀ A ∈ H, 1 ≤ ∑ v ∈ A, z v)

/-- A hyperedge `A ∈ H` is a pendant leaf at articulation vertex `u ∈ A` if every other edge
`B ∈ H` intersecting `A` meets `A` strictly at `{u}` (so `u ∈ B`). -/
def IsPendantLeaf {V : Type*} [DecidableEq V]
    (H : Finset (Finset V)) (A : Finset V) (u : V) : Prop :=
  A ∈ H ∧ u ∈ A ∧ ∀ B ∈ H, B ≠ A → (B ∩ A).Nonempty → u ∈ B

/-- A finite hypergraph `H` is leaf-peelable (a linear hypertree / forest elimination order) if
every nonempty subhypergraph `H₀ ⊆ H` has a pendant leaf. -/
def IsLeafPeelable {V : Type*} [DecidableEq V] (H : Finset (Finset V)) : Prop :=
  ∀ H₀ : Finset (Finset V), H₀ ⊆ H → H₀.Nonempty → ∃ A u, IsPendantLeaf H₀ A u

/-! ### Theorem 1: Deterministic Inclusion `S₀ ⊆ S_{-v}` for Every Matching `M` -/

theorem matching_subset_alphaUnionWithout {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : ℕ) (M : Finset (Finset V))
    (hM : IsAlphaMatching G α M) {v : V} (hv : v ∉ M.biUnion id) :
    M.biUnion id ⊆ alphaUnionWithout G α v := by
  intro w hw
  obtain ⟨A, hAM, hwA⟩ := Finset.mem_biUnion.mp hw
  have hv_not_A : v ∉ A := fun hvA => hv (Finset.mem_biUnion.mpr ⟨A, hAM, hvA⟩)
  rcases hM.1 A hAM with ⟨hA_ind, hA_card⟩
  exact Finset.mem_biUnion.mpr
    ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, hA_ind, hA_card, hv_not_A⟩, hwA⟩

/-! ### Theorem 2: `S_{-v}` Depends Exclusively on `G - v` (Zero Edge Leakage at `v`) -/

theorem alphaUnionWithout_depends_only_on_induced {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) (α : ℕ) (v : V)
    (hagree : ∀ x y : V, x ≠ v → y ≠ v → (G₁.Adj x y ↔ G₂.Adj x y)) :
    alphaUnionWithout G₁ α v = alphaUnionWithout G₂ α v := by
  unfold alphaUnionWithout
  congr 1
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hInd, hcard, hvA⟩
    refine ⟨?_, hcard, hvA⟩
    intro x hx y hy
    have hxv : x ≠ v := fun h => hvA (h ▸ hx)
    have hyv : y ≠ v := fun h => hvA (h ▸ hy)
    rw [← hagree x y hxv hyv]
    exact hInd x hx y hy
  · rintro ⟨hInd, hcard, hvA⟩
    refine ⟨?_, hcard, hvA⟩
    intro x hx y hy
    have hxv : x ≠ v := fun h => hvA (h ▸ hx)
    have hyv : y ≠ v := fun h => hvA (h ▸ hy)
    rw [hagree x y hxv hyv]
    exact hInd x hx y hy

/-! ### Theorem 3: Deterministic Deletion Degree-Loss Bound `Δd_v ≤ Z_v` (Lemma 4.3 Core) -/

theorem deletedDegLoss_le_surrogate {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : ℕ) (hα : 2 ≤ α) (M : Finset (Finset V))
    (hM : IsAlphaMatching G α M) {v : V} (hv : v ∉ M.biUnion id) :
    deletedDegLoss G α (M.biUnion id) v ≤ surrogateDeletedDeg G α v := by
  have hsub : M.biUnion id ⊆ alphaUnionWithout G α v :=
    matching_subset_alphaUnionWithout G α M hM hv
  unfold deletedDegLoss surrogateDeletedDeg
  refine Finset.card_le_card_of_injOn (fun B => B.erase v) ?_ ?_
  · intro B hB
    rcases (Finset.mem_filter.mp hB).2 with ⟨hB_ind, hB_card, hvB, hB_meet⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_, ?_⟩
    · exact isIndepSet_subset hB_ind (Finset.erase_subset v B)
    · rw [Finset.card_erase_of_mem hvB, hB_card]
      omega
    · exact Finset.notMem_erase v B
    · intro u hu
      exact hB_ind v hvB u (Finset.erase_subset v B hu)
    · rcases hB_meet with ⟨w, hw⟩
      rcases Finset.mem_inter.mp hw with ⟨hwB, hwS0⟩
      have hw_ne_v : w ≠ v := fun h => hv (h ▸ hwS0)
      exact ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hw_ne_v, hwB⟩, hsub hwS0⟩⟩
  · intro B₁ hB₁ B₂ hB₂ heq
    have hv₁ : v ∈ B₁ := (Finset.mem_filter.mp hB₁).2.2.2.1
    have hv₂ : v ∈ B₂ := (Finset.mem_filter.mp hB₂).2.2.2.1
    have h1 := Finset.insert_erase hv₁
    have h2 := Finset.insert_erase hv₂
    dsimp only at heq
    rw [← h1, ← h2, heq]

/-! ### Helper Lemmas for `hyperMatchNum` -/

lemma card_le_hyperMatchNum {V : Type*} [DecidableEq V]
    {H M : Finset (Finset V)} (hsub : M ⊆ H)
    (hdisj : (M : Set (Finset V)).PairwiseDisjoint id) :
    M.card ≤ hyperMatchNum H := by
  unfold hyperMatchNum
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hdisj⟩)

lemma exists_max_hyperMatching {V : Type*} [DecidableEq V] (H : Finset (Finset V)) :
    ∃ M : Finset (Finset V), M ⊆ H
      ∧ (M : Set (Finset V)).PairwiseDisjoint id
      ∧ M.card = hyperMatchNum H := by
  let S := H.powerset.filter (fun (M : Finset (Finset V)) =>
    (M : Set (Finset V)).PairwiseDisjoint id)
  have hne : S.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset H), ?_⟩⟩
    simp
  obtain ⟨M, hMS, hM_max⟩ := Finset.exists_max_image S Finset.card hne
  rcases Finset.mem_filter.mp hMS with ⟨hM_pow, hM_disj⟩
  have hM_sub : M ⊆ H := Finset.mem_powerset.mp hM_pow
  refine ⟨M, hM_sub, hM_disj, ?_⟩
  apply le_antisymm
  · exact card_le_hyperMatchNum hM_sub hM_disj
  · unfold hyperMatchNum
    exact Finset.sup_le fun N hNS => hM_max N hNS

/-! ### Theorem 4: Hypergraph Weak Duality `ν(H) ≤ |H|`, `ν(H) ≤ τ*(H)`, `ν(H) ≤ τ(H)` -/

theorem hyperMatchNum_le_card_and_cover {V : Type*} [Fintype V] [DecidableEq V]
    (H : Finset (Finset V)) :
    hyperMatchNum H ≤ H.card
      ∧ (∀ z : V → ℝ, IsHyperFracCover H z → (hyperMatchNum H : ℝ) ≤ ∑ v : V, z v)
      ∧ (∀ C : Finset V, IsHyperCover H C → hyperMatchNum H ≤ C.card) := by
  obtain ⟨M, hM_sub, hM_disj, hM_card⟩ := exists_max_hyperMatching H
  refine ⟨?_, ?_, ?_⟩
  · rw [← hM_card]
    exact Finset.card_le_card hM_sub
  · intro z ⟨hz_nn, hz_cov⟩
    rw [← hM_card]
    calc
      (M.card : ℝ) = ∑ _A ∈ M, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ A ∈ M, ∑ v ∈ A, z v :=
        Finset.sum_le_sum fun A hA => hz_cov A (hM_sub hA)
      _ = ∑ v ∈ M.biUnion id, z v := (Finset.sum_biUnion hM_disj).symm
      _ ≤ ∑ v : V, z v := Finset.sum_le_univ_sum_of_nonneg hz_nn
  · intro C hC
    rw [← hM_card]
    have hcard :
        M.card ≤ ∑ A ∈ M, (A ∩ C).card := by
      calc
        M.card = ∑ _A ∈ M, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ A ∈ M, (A ∩ C).card :=
          Finset.sum_le_sum fun A hA => Finset.card_pos.mpr (hC A (hM_sub hA))
    have hdisj_inter : (M : Set (Finset V)).PairwiseDisjoint (fun A => A ∩ C) := by
      intro A hA B hB hAB
      exact (hM_disj hA hB hAB).mono Finset.inter_subset_left Finset.inter_subset_left
    have hbi : ∑ A ∈ M, (A ∩ C).card = (M.biUnion (fun A => A ∩ C)).card :=
      (Finset.card_biUnion hdisj_inter).symm
    have hsubC : M.biUnion (fun A => A ∩ C) ⊆ C := by
      intro v hv
      obtain ⟨A, _, hvAC⟩ := Finset.mem_biUnion.mp hv
      exact (Finset.mem_inter.mp hvAC).2
    exact hcard.trans (hbi ▸ Finset.card_le_card hsubC)

/-! ### Theorem 5: Exact Star-Hypergraph Matching Identity `ν(H) = τ*(H) = 1` -/

theorem star_hypergraph_matching_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (H : Finset (Finset V)) (c : V) (hne : H.Nonempty)
    (hcenter : ∀ A ∈ H, c ∈ A) :
    hyperMatchNum H = 1
      ∧ ∃ z : V → ℝ, IsHyperFracCover H z ∧ ∑ v : V, z v = 1 := by
  have hcov : IsHyperCover H {c} := fun A hA =>
    ⟨c, Finset.mem_inter.mpr ⟨hcenter A hA, Finset.mem_singleton_self c⟩⟩
  have hle1 : hyperMatchNum H ≤ 1 := by
    have h := (hyperMatchNum_le_card_and_cover H).2.2 {c} hcov
    simpa using h
  obtain ⟨A, hA⟩ := hne
  have hge1 : 1 ≤ hyperMatchNum H := by
    have h := card_le_hyperMatchNum (H := H) (M := {A}) (Finset.singleton_subset_iff.mpr hA)
      (by simp)
    simpa using h
  refine ⟨le_antisymm hle1 hge1, fun v => if v = c then 1 else 0, ?_, ?_⟩
  · refine ⟨fun v => by dsimp only; split_ifs <;> linarith, fun A hA => ?_⟩
    have hcA : c ∈ A := hcenter A hA
    rw [Finset.sum_ite_eq' A c (fun _ => (1 : ℝ))]
    simp [hcA]
  · simp

/-! ### Theorem 6: Exact Leaf-Peeling Matching Recurrence `ν(H) = 1 + ν(H')` -/

theorem leaf_peeling_matching_recurrence {V : Type*} [DecidableEq V]
    (H : Finset (Finset V)) (A : Finset V) (u : V)
    (hleaf : IsPendantLeaf H A u) :
    let H' : Finset (Finset V) := H.filter (fun B => u ∉ B)
    hyperMatchNum H = 1 + hyperMatchNum H' := by
  intro H'
  rcases hleaf with ⟨hAH, huA, hpend⟩
  apply le_antisymm
  · obtain ⟨M, hM_sub, hM_disj, hM_card⟩ := exists_max_hyperMatching H
    rw [← hM_card]
    let M' : Finset (Finset V) := M.filter (fun B => u ∉ B)
    let M_u : Finset (Finset V) := M.filter (fun B => u ∈ B)
    have hM_card_split : M.card = M_u.card + M'.card := by
      have := Finset.card_filter_add_card_filter_not (s := M) (p := fun B => u ∈ B)
      dsimp only [M_u, M']
      omega
    have hMu_le : M_u.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro B₁ hB₁ B₂ hB₂
      rcases Finset.mem_filter.mp hB₁ with ⟨hB₁M, huB₁⟩
      rcases Finset.mem_filter.mp hB₂ with ⟨hB₂M, huB₂⟩
      by_contra hne
      have hdisj := hM_disj hB₁M hB₂M hne
      exact Finset.disjoint_left.mp hdisj huB₁ huB₂
    have hM'_sub : M' ⊆ H' := by
      intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBM, huB⟩
      exact Finset.mem_filter.mpr ⟨hM_sub hBM, huB⟩
    have hM'_disj : (M' : Set (Finset V)).PairwiseDisjoint id :=
      hM_disj.subset (Finset.filter_subset _ M)
    have hM'_le : M'.card ≤ hyperMatchNum H' :=
      card_le_hyperMatchNum hM'_sub hM'_disj
    omega
  · obtain ⟨M', hM'_sub, hM'_disj, hM'_card⟩ := exists_max_hyperMatching H'
    have hA_not_M' : A ∉ M' := fun hAM' => (Finset.mem_filter.mp (hM'_sub hAM')).2 huA
    have hA_disj_M' : ∀ B ∈ M', Disjoint A B := by
      intro B hBM'
      rcases Finset.mem_filter.mp (hM'_sub hBM') with ⟨hBH, huB⟩
      have hBA : B ≠ A := fun h => huB (h ▸ huA)
      refine Finset.disjoint_iff_inter_eq_empty.mpr ?_
      by_contra hne
      have hne' : (B ∩ A).Nonempty := by
        rw [Finset.inter_comm]
        exact Finset.ne_empty_iff_nonempty.mp hne
      exact huB (hpend B hBH hBA hne')
    let M : Finset (Finset V) := insert A M'
    have hM_sub : M ⊆ H := Finset.insert_subset hAH (hM'_sub.trans (Finset.filter_subset _ H))
    have hM_disj : (M : Set (Finset V)).PairwiseDisjoint id := by
      intro B₁ hB₁ B₂ hB₂ hne
      rcases Finset.mem_insert.mp hB₁ with rfl | hB₁'
      · rcases Finset.mem_insert.mp hB₂ with rfl | hB₂'
        · exact (hne rfl).elim
        · exact hA_disj_M' B₂ hB₂'
      · rcases Finset.mem_insert.mp hB₂ with rfl | hB₂'
        · exact (hA_disj_M' B₁ hB₁').symm
        · exact hM'_disj hB₁' hB₂' hne
    have hM_card : M.card = 1 + hyperMatchNum H' := by
      rw [Finset.card_insert_of_notMem hA_not_M', hM'_card]
      omega
    rw [← hM_card]
    exact card_le_hyperMatchNum hM_sub hM_disj

/-! ### Theorem 7: First-Principles König & LP Integrality for Leaf-Peelable Linear Hypertrees -/

theorem hypertree_konig_integrality {V : Type*} [Fintype V] [DecidableEq V]
    (H : Finset (Finset V)) (hpeel : IsLeafPeelable H) :
    ∃ C : Finset V, IsHyperCover H C ∧ C.card = hyperMatchNum H
      ∧ ∃ z : V → ℝ, IsHyperFracCover H z ∧ ∑ v : V, z v = (hyperMatchNum H : ℝ) := by
  suffices hmain : ∀ n : ℕ, ∀ H : Finset (Finset V), H.card ≤ n → IsLeafPeelable H →
      ∃ C : Finset V, IsHyperCover H C ∧ C.card = hyperMatchNum H by
    obtain ⟨C, hC_cov, hC_card⟩ := hmain H.card H le_rfl hpeel
    refine ⟨C, hC_cov, hC_card, fun v => if v ∈ C then 1 else 0, ?_, ?_⟩
    · refine ⟨fun v => by dsimp only; split_ifs <;> linarith, fun A hA => ?_⟩
      obtain ⟨w, hw⟩ := hC_cov A hA
      rcases Finset.mem_inter.mp hw with ⟨hwA, hwC⟩
      have h1 : (1 : ℝ) ≤ ∑ v ∈ A, if v ∈ C then (1 : ℝ) else 0 := by
        have hle := Finset.single_le_sum (f := fun v => if v ∈ C then (1 : ℝ) else 0)
          (fun v _ => by split_ifs <;> linarith) hwA
        simpa [hwC] using hle
      exact h1
    · rw [← Finset.sum_filter]
      have hfilt : univ.filter (fun v : V => v ∈ C) = C := by ext v; simp
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, hC_card]
  intro n
  induction n with
  | zero =>
    intro H hcard _
    have hH : H = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hH
    refine ⟨∅, fun A hA => (Finset.notMem_empty A hA).elim, ?_⟩
    symm
    have hle := (hyperMatchNum_le_card_and_cover (∅ : Finset (Finset V))).1
    simp only [Finset.card_empty] at hle ⊢
    exact Nat.eq_zero_of_le_zero hle
  | succ n ih =>
    intro H hcard hpeel
    by_cases hne : H.Nonempty
    · obtain ⟨A, u, hleaf⟩ := hpeel H Subset.rfl hne
      let H' : Finset (Finset V) := H.filter (fun B => u ∉ B)
      have hH'_sub : H' ⊆ H := Finset.filter_subset _ H
      have hA_not_H' : A ∉ H' := fun h => (Finset.mem_filter.mp h).2 hleaf.2.1
      have hH'_lt : H'.card < H.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hH'_sub, fun h => hA_not_H' (h ▸ hleaf.1)⟩)
      have hH'_le : H'.card ≤ n := by omega
      have hpeel' : IsLeafPeelable H' := fun H₀ hH₀ => hpeel H₀ (hH₀.trans hH'_sub)
      obtain ⟨C', hC'_cov, hC'_card⟩ := ih H' hH'_le hpeel'
      have hrec : hyperMatchNum H = 1 + hyperMatchNum H' :=
        leaf_peeling_matching_recurrence H A u hleaf
      let C : Finset V := insert u C'
      have hC_cov : IsHyperCover H C := by
        intro B hBH
        by_cases huB : u ∈ B
        · exact ⟨u, Finset.mem_inter.mpr ⟨huB, Finset.mem_insert_self u C'⟩⟩
        · have hBH' : B ∈ H' := Finset.mem_filter.mpr ⟨hBH, huB⟩
          obtain ⟨w, hw⟩ := hC'_cov B hBH'
          rcases Finset.mem_inter.mp hw with ⟨hwB, hwC'⟩
          exact ⟨w, Finset.mem_inter.mpr ⟨hwB, Finset.mem_insert_of_mem hwC'⟩⟩
      have hC_le : C.card ≤ hyperMatchNum H := by
        have h1 : C.card ≤ C'.card + 1 := Finset.card_insert_le u C'
        omega
      have hC_ge : hyperMatchNum H ≤ C.card :=
        (hyperMatchNum_le_card_and_cover H).2.2 C hC_cov
      exact ⟨C, hC_cov, le_antisymm hC_le hC_ge⟩
    · have hH : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hH
      refine ⟨∅, fun A hA => (Finset.notMem_empty A hA).elim, ?_⟩
      symm
      have hle := (hyperMatchNum_le_card_and_cover (∅ : Finset (Finset V))).1
      simp only [Finset.card_empty] at hle ⊢
      exact Nat.eq_zero_of_le_zero hle

end ChifExact

end
