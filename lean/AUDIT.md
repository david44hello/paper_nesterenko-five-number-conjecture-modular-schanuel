# Kernel axiom audit

Lean reported dependencies for 48 distinct declarations in 48 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 14.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `ModularSchanuel.cor_5_1_alg_tau` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.cor_5_1_quasi_period_ratio` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.cor_5_2_alg_q` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.cor_5_2_alg_q_nonCM` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.cor_5_3_tate_nome` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.cor_5_4_part1_mscd` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.cor_5_4_part2_nesterenko_five` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.cor_5_4_part3_sebbar_arbitrary_lattice` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.cor_5_5_part1_e2_zero_nonCM` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.cor_5_5_part2_e2_zero_indep_and_sharpness` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.cor_5_5_part3_rational_quasi_period_ratio` | 58 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.lemma_3_1_part1` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.lemma_3_1_part2_derivatives` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.lemma_3_1_part2_field_eq` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.lemma_3_1_part2_rational_inversion` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.lemma_3_1_part3_general_weierstrass` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.lemma_3_1_part3_legendre` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.lemma_4_1_sl2_perfect` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.lemma_4_1_surjection` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.nonvac_legendre_model` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.nonvac_oriented_lattice` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.prop_4_2_q_not_root_of_unity` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.prop_4_2_surjection_reduction` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.prop_4_2_unipotent_sl2_span` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.remark_3_2_arbitrary_scaling` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.sec3_E4_cube_sub_E6_sq_ne_zero` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.sec3_legendre_discriminant_and_j` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.sec3_legendre_exclusions` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.sec3_legendre_weierstrass_transform` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.sec3_nonCM_j_ne_zero_and_1728` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.sec3_period_matrix_det` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.sec4_1_Ad_finrank` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.sec4_1_discrepancy_formula` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.sec4_1_leftTranslate_evalAtOne` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.sec4_1_torus_action_hom` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.sec4_1_zero_defining_ideal` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.sec4_2_case_2A_conditional_contradiction` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.sec4_3_orbit_dual_span_top` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.sec4_3_step1_exponents` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.sec4_3_step3_packet_exponents` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.sec4_3_step4_dim_mono` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.sec4_3_step4_factor_bound` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.sec4_3_step4_hockey_stick` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.sec4_3_step4_jet_kernel_codim` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.sec4_3_step4_mean_order_contradiction` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.theorem_1_1_eq1_of_F1` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.theorem_1_1_eq2_of_F1` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `ModularSchanuel.theorem_1_1_eq3_of_F1` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
