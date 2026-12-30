module

public import ChifExact
public import PalomarSolution

/-!
# Axiom and Signature Audit for `ChifExact` and `PalomarChifExact`

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Verifies exact type signatures and axiom dependencies for all 37 core theorems across the
five finite proof-engine modules of `ChifExact` together with all 24 Palomar-packaged
twins in `PalomarChifExact` (61 audited declarations total). Every single declaration must depend
strictly on `[propext, Classical.choice, Quot.sound]` with zero unproven placeholders and zero warnings.
-/

-- Module 1: Exact Finite LP Duality, Isolated-Vertex Dual & Primal-Dual Equality (6 theorems)
#check @ChifExact.weak_lp_duality_frac_chi
#print axioms ChifExact.weak_lp_duality_frac_chi
#check @ChifExact.isolated_vertex_indep_card_le
#print axioms ChifExact.isolated_vertex_indep_card_le
#check @ChifExact.universal_lp_lower_bound
#print axioms ChifExact.universal_lp_lower_bound
#check @ChifExact.isolated_vertex_dual_lower_bound
#print axioms ChifExact.isolated_vertex_dual_lower_bound
#check @ChifExact.matching_card_le_frac_cover
#print axioms ChifExact.matching_card_le_frac_cover
#check @ChifExact.primal_dual_exact_chi_f_equality
#print axioms ChifExact.primal_dual_exact_chi_f_equality

-- Module 2: Zero-Conditioning S₀-Deletion Determinism & Linear-Hypertree Integrality (7 theorems)
#check @ChifExact.matching_subset_alphaUnionWithout
#print axioms ChifExact.matching_subset_alphaUnionWithout
#check @ChifExact.alphaUnionWithout_depends_only_on_induced
#print axioms ChifExact.alphaUnionWithout_depends_only_on_induced
#check @ChifExact.deletedDegLoss_le_surrogate
#print axioms ChifExact.deletedDegLoss_le_surrogate
#check @ChifExact.hyperMatchNum_le_card_and_cover
#print axioms ChifExact.hyperMatchNum_le_card_and_cover
#check @ChifExact.star_hypergraph_matching_eq_one
#print axioms ChifExact.star_hypergraph_matching_eq_one
#check @ChifExact.leaf_peeling_matching_recurrence
#print axioms ChifExact.leaf_peeling_matching_recurrence
#check @ChifExact.hypertree_konig_integrality
#print axioms ChifExact.hypertree_konig_integrality

-- Module 3: Exact 3-Line Venn-Diagram Quadratic Energy Identity & Trace Bounds (6 theorems)
#check @ChifExact.venn_double_edge_count_exact
#print axioms ChifExact.venn_double_edge_count_exact
#check @ChifExact.venn_quadratic_energy_identity
#print axioms ChifExact.venn_quadratic_energy_identity
#check @ChifExact.venn_quadratic_energy_pair_bound
#print axioms ChifExact.venn_quadratic_energy_pair_bound
#check @ChifExact.tight_cluster_equiv_relation
#print axioms ChifExact.tight_cluster_equiv_relation
#check @ChifExact.component_edge_disjointness
#print axioms ChifExact.component_edge_disjointness
#check @ChifExact.trace_edge_subadditivity_bound
#print axioms ChifExact.trace_edge_subadditivity_bound

-- Module 4: Row-Sum Identity, Deterministic Schur Test, Truncated Neumann & Sherman–Morrison (10 theorems)
#check @ChifExact.gram_row_sum_identity
#print axioms ChifExact.gram_row_sum_identity
#check @ChifExact.pertMat_ones_exact
#print axioms ChifExact.pertMat_ones_exact
#check @ChifExact.pertMat_linf_row_sum_bound
#print axioms ChifExact.pertMat_linf_row_sum_bound
#check @ChifExact.schur_test_symmetric_nonneg
#print axioms ChifExact.schur_test_symmetric_nonneg
#check @ChifExact.codeg_deletion_schur_bound
#print axioms ChifExact.codeg_deletion_schur_bound
#check @ChifExact.neumann_truncated_identity
#print axioms ChifExact.neumann_truncated_identity
#check @ChifExact.neumann_truncated_linf_certificate
#print axioms ChifExact.neumann_truncated_linf_certificate
#check @ChifExact.sherman_morrison_rank_one_update
#print axioms ChifExact.sherman_morrison_rank_one_update
#check @ChifExact.sherman_morrison_primal_certificate
#print axioms ChifExact.sherman_morrison_primal_certificate
#check @ChifExact.end_to_end_neumann_sherman_morrison_certificate
#print axioms ChifExact.end_to_end_neumann_sherman_morrison_certificate

-- Module 5: Janson–Ruciński Factorial Moments, Hypergeometric Transfer & Heckel Transition (8 theorems)
#check @ChifExact.janson_rucinski_recursive_factorial_moment
#print axioms ChifExact.janson_rucinski_recursive_factorial_moment
#check @ChifExact.factorial_moment_upper_tail_moderate
#print axioms ChifExact.factorial_moment_upper_tail_moderate
#check @ChifExact.factorial_moment_upper_tail_large_and_sparse
#print axioms ChifExact.factorial_moment_upper_tail_large_and_sparse
#check @ChifExact.hypergeom_nonedge_le_binom_power
#print axioms ChifExact.hypergeom_nonedge_le_binom_power
#check @ChifExact.heckel_threshold_iff
#print axioms ChifExact.heckel_threshold_iff
#check @ChifExact.heckel_subcritical_root_zero
#print axioms ChifExact.heckel_subcritical_root_zero
#check @ChifExact.heckel_supercritical_collapse
#print axioms ChifExact.heckel_supercritical_collapse
#check @ChifExact.integrality_gap_reciprocal_and_continuity
#print axioms ChifExact.integrality_gap_reciprocal_and_continuity

-- PalomarSolution Wrapper Verification (all 24 flagship declarations)
#check @PalomarChifExact.weak_lp_duality_frac_chi
#print axioms PalomarChifExact.weak_lp_duality_frac_chi
#check @PalomarChifExact.universal_lp_lower_bound
#print axioms PalomarChifExact.universal_lp_lower_bound
#check @PalomarChifExact.isolated_vertex_dual_lower_bound
#print axioms PalomarChifExact.isolated_vertex_dual_lower_bound
#check @PalomarChifExact.primal_dual_exact_chi_f_equality
#print axioms PalomarChifExact.primal_dual_exact_chi_f_equality
#check @PalomarChifExact.matching_subset_alphaUnionWithout
#print axioms PalomarChifExact.matching_subset_alphaUnionWithout
#check @PalomarChifExact.deletedDegLoss_le_surrogate
#print axioms PalomarChifExact.deletedDegLoss_le_surrogate
#check @PalomarChifExact.leaf_peeling_matching_recurrence
#print axioms PalomarChifExact.leaf_peeling_matching_recurrence
#check @PalomarChifExact.hypertree_konig_integrality
#print axioms PalomarChifExact.hypertree_konig_integrality
#check @PalomarChifExact.venn_double_edge_count_exact
#print axioms PalomarChifExact.venn_double_edge_count_exact
#check @PalomarChifExact.venn_quadratic_energy_identity
#print axioms PalomarChifExact.venn_quadratic_energy_identity
#check @PalomarChifExact.venn_quadratic_energy_pair_bound
#print axioms PalomarChifExact.venn_quadratic_energy_pair_bound
#check @PalomarChifExact.tight_cluster_equiv_relation
#print axioms PalomarChifExact.tight_cluster_equiv_relation
#check @PalomarChifExact.gram_row_sum_identity
#print axioms PalomarChifExact.gram_row_sum_identity
#check @PalomarChifExact.pertMat_ones_exact
#print axioms PalomarChifExact.pertMat_ones_exact
#check @PalomarChifExact.schur_test_symmetric_nonneg
#print axioms PalomarChifExact.schur_test_symmetric_nonneg
#check @PalomarChifExact.codeg_deletion_schur_bound
#print axioms PalomarChifExact.codeg_deletion_schur_bound
#check @PalomarChifExact.neumann_truncated_linf_certificate
#print axioms PalomarChifExact.neumann_truncated_linf_certificate
#check @PalomarChifExact.end_to_end_neumann_sherman_morrison_certificate
#print axioms PalomarChifExact.end_to_end_neumann_sherman_morrison_certificate
#check @PalomarChifExact.janson_rucinski_recursive_factorial_moment
#print axioms PalomarChifExact.janson_rucinski_recursive_factorial_moment
#check @PalomarChifExact.factorial_moment_upper_tail_moderate
#print axioms PalomarChifExact.factorial_moment_upper_tail_moderate
#check @PalomarChifExact.factorial_moment_upper_tail_large_and_sparse
#print axioms PalomarChifExact.factorial_moment_upper_tail_large_and_sparse
#check @PalomarChifExact.hypergeom_nonedge_le_binom_power
#print axioms PalomarChifExact.hypergeom_nonedge_le_binom_power
#check @PalomarChifExact.heckel_threshold_iff
#print axioms PalomarChifExact.heckel_threshold_iff
#check @PalomarChifExact.heckel_supercritical_collapse
#print axioms PalomarChifExact.heckel_supercritical_collapse
