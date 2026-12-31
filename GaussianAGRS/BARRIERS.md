# Remaining Formalization Barriers (`GaussianAGRS`)

**Remaining barriers: 0.**

`Challenge.lean` states all eight results. `Solution.lean` re-exports the
matching declarations proved in `GaussianAGRS/Main.lean`. `comparator.json`
lists the eight names, the two modules and the permitted axioms. The proof
library uses Lean 4 `v4.35.0` with no `sorry`, `admit`, `native_decide`,
custom axioms or external theorem hypotheses. Its axioms are limited to `propext`, `Classical.choice`
and `Quot.sound`. Only the specification in `Challenge.lean` has placeholders.

## Main theorems (4 of 4)

- C1 `GaussianAGRS.theorem_1_rearrangement_and_correctness`
- C2 `GaussianAGRS.theorem_2_contraction_and_slope`
- C3 `GaussianAGRS.theorem_3_iterated_log_law`
- C4 `GaussianAGRS.theorem_4_entropy_and_excess_decomposition`

## Supporting lemmas (4 of 4)

- L5 `GaussianAGRS.lemma_5_spherical_mgf_riccati`
- L6 `GaussianAGRS.lemma_6_radius_flow_and_concavity`
- L7 `GaussianAGRS.lemma_7_post_crossover_mass_bounds`
- L8 `GaussianAGRS.lemma_8_coupling_and_level_bounds`
