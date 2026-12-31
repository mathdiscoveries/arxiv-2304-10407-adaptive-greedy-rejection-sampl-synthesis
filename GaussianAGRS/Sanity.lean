/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GaussianAGRS

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Definition Sanity Tests and Hypothesis-Satisfiability Witnesses

Provides named affirmative (`pos_*`) and negative (`neg_*`) unit checks covering
every one of the 66 domain definitions in `Challenge.lean` / `fidelity-packet.json`,
together with the hypothesis-satisfiability witnesses for all eight compared
declarations (`C1`–`C4` and `L5`–`L8`) and concrete instantiations at
`(d, σ, ρ) = (1, 1, 1)`.
-/

@[expose] public section

namespace GaussianAGRS.Sanity

open GaussianAGRS MeasureTheory

/-! ### Hypothesis-Satisfiability Witnesses (Matching `fidelity-packet-record.json`) -/

theorem hyp_satisfiable_theorem_1_rearrangement_and_correctness :
    ∃ (d : ℕ) (_ : 1 ≤ d) (σ : ℝ) (ρ : ℝ) (_ : 0 < σ) (_ : 0 < ρ), True :=
  ⟨2, one_le_two, 1, 1, zero_lt_one, zero_lt_one, trivial⟩

theorem hyp_satisfiable_theorem_2_contraction_and_slope :
    ∃ (d : ℕ) (_ : 1 ≤ d) (σ : ℝ) (ρ : ℝ) (_ : 0 < σ) (_ : 0 < ρ), True :=
  ⟨2, one_le_two, 1, 1, zero_lt_one, zero_lt_one, trivial⟩

/-- The hypotheses inside C1 hold together at `d = 2` with two means of different length and a
covering equal-mass sequence. -/
theorem inner_hyp_satisfiable_theorem_1 :
    ∃ (d : ℕ) (_ : 1 ≤ d) (σ : ℝ) (ρ : ℝ) (_ : 0 < σ) (_ : 0 < ρ)
      (μ₁ μ₂ : Fin d → ℝ) (_ : normSq μ₁ < normSq μ₂) (B : ℕ → Set (Fin d → ℝ))
      (_ : IsCoveringEqualMass d σ ρ μ₂ B), True := by
  obtain ⟨_, Bball, _, _, hball⟩ :=
    (theorem_1_rearrangement_and_correctness 2 one_le_two 1 1 zero_lt_one zero_lt_one).2.2.1
  exact ⟨2, one_le_two, 1, 1, zero_lt_one, zero_lt_one, 0, fun _ => 1, by simp [normSq],
    Bball fun _ => 1, (hball fun _ => 1).2.1, trivial⟩

/-- The hypotheses inside C2 hold together at `d = 2` with a nonzero mean and a covering equal-mass
sequence. -/
theorem inner_hyp_satisfiable_theorem_2 :
    ∃ (d : ℕ) (_ : 1 ≤ d) (σ : ℝ) (ρ : ℝ) (_ : 0 < σ) (_ : 0 < ρ)
      (μ : Fin d → ℝ) (B : ℕ → Set (Fin d → ℝ)) (_ : IsCoveringEqualMass d σ ρ μ B), True := by
  obtain ⟨_, Bball, _, _, hball⟩ :=
    (theorem_1_rearrangement_and_correctness 2 one_le_two 1 1 zero_lt_one zero_lt_one).2.2.1
  exact ⟨2, one_le_two, 1, 1, zero_lt_one, zero_lt_one, fun _ => 1, Bball fun _ => 1,
    (hball fun _ => 1).2.1, trivial⟩

theorem hyp_satisfiable_theorem_3_iterated_log_law :
    ∃ (σ ρ : ℝ) (_ : 0 < σ) (_ : 0 < ρ) (μ : Fin 1 → ℝ) (B : ℕ → Set (Fin 1 → ℝ))
      (_ : IsCoveringEqualMass 1 σ ρ μ B), True := by
  obtain ⟨_, Bball, _, _, hball⟩ :=
    (theorem_1_rearrangement_and_correctness 1 le_rfl 1 1 zero_lt_one zero_lt_one).2.2.1
  exact ⟨1, 1, zero_lt_one, zero_lt_one, 0, Bball 0, (hball 0).2.1, trivial⟩

theorem hyp_satisfiable_theorem_4_entropy_and_excess_decomposition :
    ∃ (σ ρ : ℝ) (_ : 0 < σ) (_ : 0 < ρ) (B : (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ))
      (_ : IsBorelFamily 1 B) (_ : ∀ μ, IsCoveringEqualMass 1 σ ρ μ (B μ)), True := by
  obtain ⟨_, Bball, hBF, _, hball⟩ :=
    (theorem_1_rearrangement_and_correctness 1 le_rfl 1 1 zero_lt_one zero_lt_one).2.2.1
  exact ⟨1, 1, zero_lt_one, zero_lt_one, Bball, hBF, fun μ => (hball μ).2.1, trivial⟩

theorem hyp_satisfiable_lemma_5_spherical_mgf_riccati :
    ∃ (d : ℕ) (_ : 1 ≤ d), True :=
  ⟨1, le_rfl, trivial⟩

theorem hyp_satisfiable_lemma_6_radius_flow_and_concavity :
    ∃ (d : ℕ) (_ : 1 ≤ d), True :=
  ⟨1, le_rfl, trivial⟩

theorem hyp_satisfiable_lemma_7_post_crossover_mass_bounds :
    ∃ (t : ℝ) (_ : 0 < t) (_ : t < 1) (σ ρ : ℝ) (_ : 0 < σ) (_ : 0 < ρ), True :=
  ⟨1 / 2, by norm_num, by norm_num, 1, 1, zero_lt_one, zero_lt_one, trivial⟩

theorem hyp_satisfiable_lemma_8_coupling_and_level_bounds :
    ∃ (d : ℕ) (_ : 1 ≤ d) (σ ρ : ℝ) (_ : 0 < σ) (_ : 0 < ρ)
      (μ : Fin d → ℝ) (B : ℕ → Set (Fin d → ℝ)) (_ : IsCoveringEqualMass d σ ρ μ B), True := by
  obtain ⟨_, Bball, _, _, hball⟩ :=
    (theorem_1_rearrangement_and_correctness 1 le_rfl 1 1 zero_lt_one zero_lt_one).2.2.1
  exact ⟨1, le_rfl, 1, 1, zero_lt_one, zero_lt_one, 0, Bball 0, (hball 0).2.1, trivial⟩

/-! ### Affirmative and Negative Checks for All 66 Definitions -/

/-- 1. `normSq` affirmative: `‖0‖² = 0`. -/
theorem pos_normSq_zero : normSq (0 : Fin 1 → ℝ) = 0 := by
  simp [normSq]

/-- 1. `normSq` negative: `‖(1)‖² ≠ 0`. -/
theorem neg_normSq_one_ne_zero : normSq (fun _ : Fin 1 => (1 : ℝ)) ≠ 0 := by
  simp [normSq]

/-- 2. `proposalStd` affirmative: `proposalStd 1 1 > 0`. -/
theorem pos_proposalStd_pos : 0 < proposalStd 1 1 :=
  proposalStd_pos zero_lt_one zero_lt_one

/-- 2. `proposalStd` negative: `proposalStd 1 1 ≠ 0`. -/
theorem neg_proposalStd_ne_zero : proposalStd 1 1 ≠ 0 :=
  pos_proposalStd_pos.ne'

/-- 3. `snrRatio` affirmative: `snrRatio 1 1 = 1`. -/
theorem pos_snrRatio_one : snrRatio 1 1 = 1 := by
  simp [snrRatio]

/-- 3. `snrRatio` negative: `snrRatio 1 1 ≠ 0`. -/
theorem neg_snrRatio_ne_zero : snrRatio 1 1 ≠ 0 := by
  simp [snrRatio]

/-- 4. `noiseRatio` affirmative: `noiseRatio 1 1 ∈ (0, 1)`. -/
theorem pos_noiseRatio_mem : noiseRatio 1 1 ∈ Set.Ioo 0 1 :=
  ⟨noiseRatio_pos zero_lt_one zero_lt_one, noiseRatio_lt_one zero_lt_one zero_lt_one⟩

/-- 4. `noiseRatio` negative: `noiseRatio 1 1 ≠ 1`. -/
theorem neg_noiseRatio_ne_one : noiseRatio 1 1 ≠ 1 :=
  pos_noiseRatio_mem.2.ne

/-- 5. `proposalMeasure` affirmative: `P(univ) = 1`. -/
theorem pos_proposalMeasure_univ : proposalMeasure 1 1 1 Set.univ = 1 :=
  measure_univ

/-- 5. `proposalMeasure` negative: `P ≠ 0`. -/
theorem neg_proposalMeasure_ne_zero : proposalMeasure 1 1 1 ≠ 0 := by
  intro h
  have hu := pos_proposalMeasure_univ
  rw [h] at hu
  simp at hu

/-- 6. `targetMeasure` affirmative: `Q_0(univ) = 1`. -/
theorem pos_targetMeasure_univ : targetMeasure 1 0 1 Set.univ = 1 :=
  measure_univ

/-- 6. `targetMeasure` negative: `Q_0 ≠ 0`. -/
theorem neg_targetMeasure_ne_zero : targetMeasure 1 0 1 ≠ 0 := by
  intro h
  have hu := pos_targetMeasure_univ
  rw [h] at hu
  simp at hu

/-- 7. `priorMeasure` affirmative: `π(univ) = 1`. -/
theorem pos_priorMeasure_univ : priorMeasure 1 1 Set.univ = 1 :=
  measure_univ

/-- 7. `priorMeasure` negative: `π ≠ 0`. -/
theorem neg_priorMeasure_ne_zero : priorMeasure 1 1 ≠ 0 := by
  intro h
  have hu := pos_priorMeasure_univ
  rw [h] at hu
  simp at hu

/-- 8. `modeCenter` affirmative: `modeCenter 1 1 0 = 0`. -/
theorem pos_modeCenter_zero : modeCenter (d := 1) 1 1 0 = 0 := by
  ext i
  simp [modeCenter]

/-- 8. `modeCenter` negative: `modeCenter 1 1 (fun _ => 1) ≠ 0`. -/
theorem neg_modeCenter_one_ne_zero : modeCenter (d := 1) 1 1 (fun _ => 1) ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [modeCenter] at h0

/-- 9. `densityPeak` affirmative: `densityPeak 1 1 1 0 > 0`. -/
theorem pos_densityPeak_pos : 0 < densityPeak 1 1 1 0 :=
  densityPeak_pos 1 zero_lt_one zero_lt_one 0

/-- 9. `densityPeak` negative: `densityPeak 1 1 1 0 ≠ 0`. -/
theorem neg_densityPeak_ne_zero : densityPeak 1 1 1 0 ≠ 0 :=
  pos_densityPeak_pos.ne'

/-- 10. `densityRatio` affirmative: `densityRatio 1 1 0 0 > 0`. -/
theorem pos_densityRatio_pos : 0 < densityRatio (d := 1) 1 1 0 0 :=
  densityRatio_pos zero_lt_one zero_lt_one 0 0

/-- 10. `densityRatio` negative: `densityRatio 1 1 0 0 ≠ 0`. -/
theorem neg_densityRatio_ne_zero : densityRatio (d := 1) 1 1 0 0 ≠ 0 :=
  pos_densityRatio_pos.ne'

/-- 11. `klGauss` affirmative: `klGauss 1 1 1 0 > 0`. -/
theorem pos_klGauss_pos : 0 < klGauss 1 1 1 0 :=
  klGauss_pos le_rfl zero_lt_one zero_lt_one 0

/-- 11. `klGauss` negative: `klGauss 1 1 1 0 ≠ 0`. -/
theorem neg_klGauss_ne_zero : klGauss 1 1 1 0 ≠ 0 :=
  pos_klGauss_pos.ne'

/-- 12. `mutualInfo` affirmative: `mutualInfo 1 1 1 > 0`. -/
theorem pos_mutualInfo_pos : 0 < mutualInfo 1 1 1 := by
  unfold mutualInfo snrRatio
  have hlog : 0 < Real.log (1 + (1 : ℝ) ^ 2 / 1 ^ 2) :=
    Real.log_pos (by norm_num)
  positivity

/-- 12. `mutualInfo` negative: `mutualInfo 1 1 1 ≠ 0`. -/
theorem neg_mutualInfo_ne_zero : mutualInfo 1 1 1 ≠ 0 :=
  pos_mutualInfo_pos.ne'

/-- 13. `closedBallE` affirmative: `0 ∈ closedBallE 0 1`. -/
theorem pos_closedBallE_mem : (0 : Fin 1 → ℝ) ∈ closedBallE 0 1 := by
  simp [closedBallE, normSq]

/-- 13. `closedBallE` negative: `(2) ∉ closedBallE 0 1`. -/
theorem neg_closedBallE_not_mem : (fun _ : Fin 1 => (2 : ℝ)) ∉ closedBallE 0 1 := by
  simp [closedBallE, normSq]

/-- 14. `ballMass` affirmative: `0 < ballMass 1 1 1 0 1`. -/
theorem pos_ballMass_one_pos : 0 < ballMass 1 1 1 0 1 := by
  rw [ballMass_eq_stdBallMass le_rfl zero_lt_one zero_lt_one 0 1]
  exact (stdBallMass_mem_Ioo le_rfl _ zero_lt_one).1

/-- 14. `ballMass` negative: `ballMass 1 1 1 0 1 ≠ 0`. -/
theorem neg_ballMass_one_ne_zero : ballMass 1 1 1 0 1 ≠ 0 :=
  pos_ballMass_one_pos.ne'

/-- 15. `radiusInv` affirmative: `0 < radiusInv 1 1 1 0 (refMass 1 1 1 1)`. -/
theorem pos_radiusInv_pos : 0 < radiusInv 1 1 1 0 (refMass 1 1 1 1) := by
  have h1 := (theorem_1_rearrangement_and_correctness 1 le_rfl 1 1 zero_lt_one zero_lt_one).2.1.1 0
  have hw0 : refMass 1 1 1 0 = 1 := refMass_zero 1 zero_lt_one zero_lt_one
  have hu : refMass 1 1 1 1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨h1.2.2.1, by linarith [h1.2.2.2.1]⟩
  rw [radiusInv_eq_stdBallRadius le_rfl zero_lt_one zero_lt_one 0 (refMass 1 1 1 1)]
  exact stdBallRadius_pos le_rfl _ hu

/-- 15. `radiusInv` negative: `radiusInv 1 1 1 0 (refMass 1 1 1 1) ≠ 0`. -/
theorem neg_radiusInv_ne_zero : radiusInv 1 1 1 0 (refMass 1 1 1 1) ≠ 0 :=
  pos_radiusInv_pos.ne'

/-- 16. `rearrangement` affirmative: `0 < rearrangement 1 1 1 0 (refMass 1 1 1 1)`. -/
theorem pos_rearrangement_pos : 0 < rearrangement 1 1 1 0 (refMass 1 1 1 1) := by
  unfold rearrangement
  exact mul_pos pos_densityPeak_pos (Real.exp_pos _)

/-- 16. `rearrangement` negative: `rearrangement 1 1 1 0 (refMass 1 1 1 1) ≠ 0`. -/
theorem neg_rearrangement_ne_zero : rearrangement 1 1 1 0 (refMass 1 1 1 1) ≠ 0 :=
  pos_rearrangement_pos.ne'

/-- 17. `transferMap` affirmative: strictly increasing on `(0, r_0^*)` for `μ₁ = 0`, `μ₂ = (1)`. -/
theorem pos_transferMap_strictMono :
    StrictMonoOn (transferMap 1 1 1 (fun _ => 1) 0) (Set.Ioo 0 (densityPeak 1 1 1 0)) := by
  have hμ : normSq (0 : Fin 1 → ℝ) < normSq (fun _ : Fin 1 => (1 : ℝ)) := by
    simp [normSq]
  exact ((theorem_1_rearrangement_and_correctness 1 le_rfl 1 1 zero_lt_one zero_lt_one).1.1
    0 (fun _ => 1) hμ).2.1

/-- 17. `transferMap` negative: second derivative is everywhere nonzero on `(0, r_0^*)`. -/
theorem neg_transferMap_deriv2_ne_zero :
    ∀ x ∈ Set.Ioo 0 (densityPeak 1 1 1 0),
      deriv (deriv (transferMap 1 1 1 (fun _ => 1) 0)) x ≠ 0 := by
  have hμ : normSq (0 : Fin 1 → ℝ) < normSq (fun _ : Fin 1 => (1 : ℝ)) := by
    simp [normSq]
  intro x hx
  exact (((theorem_1_rearrangement_and_correctness 1 le_rfl 1 1 zero_lt_one zero_lt_one).1.1
    0 (fun _ => 1) hμ).2.2.2 x hx).ne'

/-- 18. `superlevelSet` affirmative: `0 ∈ superlevelSet 1 1 1 0 0`. -/
theorem pos_superlevelSet_zero_mem : (0 : Fin 1 → ℝ) ∈ superlevelSet 1 1 1 0 0 := by
  simp [superlevelSet, pos_densityRatio_pos.le]

/-- 18. `superlevelSet` negative: `0 ∉ superlevelSet 1 1 1 0 (densityPeak 1 1 1 0 + 1)`. -/
theorem neg_superlevelSet_above_peak_not_mem :
    (0 : Fin 1 → ℝ) ∉ superlevelSet 1 1 1 0 (densityPeak 1 1 1 0 + 1) := by
  simp only [superlevelSet, Set.mem_ofPred_eq, not_le]
  have hle : densityRatio (d := 1) 1 1 0 0 ≤ densityPeak 1 1 1 0 :=
    densityRatio_le_densityPeak zero_lt_one zero_lt_one 0 0
  linarith

/-- 19. `survivalAt` affirmative: `survivalAt 1 1 1 0 0 = 1`. -/
theorem pos_survivalAt_zero : survivalAt 1 1 1 0 0 = 1 := by
  unfold survivalAt
  rw [superlevelSet_zero 1 zero_lt_one zero_lt_one 0, pos_targetMeasure_univ]
  simp

/-- 19. `survivalAt` negative: `survivalAt 1 1 1 0 0 ≠ 0`. -/
theorem neg_survivalAt_zero_ne_zero : survivalAt 1 1 1 0 0 ≠ 0 := by
  rw [pos_survivalAt_zero]
  norm_num

/-- 20. `refLevel` affirmative: `refLevel 1 1 1 0 = 0`. -/
theorem pos_refLevel_zero : refLevel 1 1 1 0 = 0 :=
  rfl

/-- 20. `refLevel` negative: `refLevel 1 1 1 1 ≠ 0`. -/
theorem neg_refLevel_one_ne_zero : refLevel 1 1 1 1 ≠ 0 := by
  have h := (theorem_1_rearrangement_and_correctness 1 le_rfl 1 1 zero_lt_one zero_lt_one).2.1.1 0
  rw [pos_refLevel_zero] at h
  exact h.1.ne'

/-- 21. `refMass` affirmative: `refMass 1 1 1 0 = 1`. -/
theorem pos_refMass_zero : refMass 1 1 1 0 = 1 :=
  refMass_zero 1 zero_lt_one zero_lt_one

/-- 21. `refMass` negative: `refMass 1 1 1 1 ≠ 1`. -/
theorem neg_refMass_one_ne_one : refMass 1 1 1 1 ≠ 1 := by
  have h := (theorem_1_rearrangement_and_correctness 1 le_rfl 1 1 zero_lt_one zero_lt_one).2.1.1 0
  rw [pos_refMass_zero] at h
  exact h.2.2.2.1.ne

/-- 22. `agrsLevel` affirmative: `agrsLevel 1 1 1 0 0 = 0`. -/
theorem pos_agrsLevel_zero : agrsLevel 1 1 1 0 0 = 0 :=
  rfl

/-- 22. `agrsLevel` negative: `agrsLevel 1 1 1 0 1 ≠ 0`. -/
theorem neg_agrsLevel_one_ne_zero : agrsLevel 1 1 1 0 1 ≠ 0 := by
  have hμ : normSq (0 : Fin 1 → ℝ) < normSq (fun _ : Fin 1 => (1 : ℝ)) := by
    simp [normSq]
  have h := (theorem_1_rearrangement_and_correctness 1 le_rfl 1 1 zero_lt_one zero_lt_one).2.1.2
    1 0 0 (fun _ => 1) le_rfl hμ
  exact h.1.ne'

/-- 23. `agrsSurvival` affirmative: `agrsSurvival 1 1 1 0 0 = 1`. -/
theorem pos_agrsSurvival_zero : agrsSurvival 1 1 1 0 0 = 1 :=
  rfl

/-- 23. `agrsSurvival` negative: `agrsSurvival 1 1 1 0 1 ≠ 0`. -/
theorem neg_agrsSurvival_one_ne_zero : agrsSurvival 1 1 1 0 1 ≠ 0 := by
  have h := (theorem_1_rearrangement_and_correctness 1 le_rfl 1 1 zero_lt_one zero_lt_one).2.1.1 0
  exact h.2.2.2.2.ne'

/-- 24. `proposalCDF1D` affirmative: `proposalCDF1D 1 1 0 < proposalCDF1D 1 1 1`. -/
theorem pos_proposalCDF1D_mono : proposalCDF1D 1 1 0 < proposalCDF1D 1 1 1 :=
  proposalCDF1D_strictMono zero_lt_one zero_lt_one zero_lt_one

/-- 24. `proposalCDF1D` negative: `proposalCDF1D 1 1 0 ≠ proposalCDF1D 1 1 1`. -/
theorem neg_proposalCDF1D_not_const : proposalCDF1D 1 1 0 ≠ proposalCDF1D 1 1 1 :=
  pos_proposalCDF1D_mono.ne

/-- 25. `shiftedCDFSet` affirmative: `0 ∈ shiftedCDFSet 1 1 0 Set.univ`. -/
theorem pos_shiftedCDFSet_zero_mem : (0 : Fin 1 → ℝ) ∈ shiftedCDFSet 1 1 0 Set.univ :=
  ⟨0, Set.mem_univ _, by simp⟩

/-- 25. `shiftedCDFSet` negative: `0 ∉ shiftedCDFSet 1 1 0 ∅`. -/
theorem neg_shiftedCDFSet_empty : (0 : Fin 1 → ℝ) ∉ shiftedCDFSet 1 1 0 ∅ := by
  simp [shiftedCDFSet]

/-- 26. `IsCoveringEqualMass` affirmative: spherical equal-mass bounds witness existence. -/
theorem pos_isCoveringEqualMass_exists : ∃ B, IsCoveringEqualMass 1 1 1 0 B := by
  rcases (theorem_1_rearrangement_and_correctness 1 le_rfl 1 1 zero_lt_one zero_lt_one).2.2.1 with
    ⟨_, Bball, _, _, hball⟩
  exact ⟨Bball 0, (hball 0).2.1⟩

/-- 26. `IsCoveringEqualMass` negative: the constantly empty sequence fails equal mass. -/
theorem neg_isCoveringEqualMass_empty : ¬ IsCoveringEqualMass 1 1 1 0 (fun _ => ∅) := by
  intro h
  have h0 := (h 0).2.1
  rw [measure_empty, ENNReal.toReal_zero, pos_refMass_zero] at h0
  norm_num at h0

/-- 27. `IsBorelFamily` affirmative: the constant `univ` family is Borel. -/
theorem pos_isBorelFamily_univ : IsBorelFamily 1 (fun _ _ => Set.univ) :=
  fun _ => MeasurableSet.univ

/-- 27. `IsBorelFamily` negative: not every Borel family satisfies `IsCoveringEqualMass`. -/
theorem neg_isBorelFamily_not_implies_covering :
    ¬ (∀ B : (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ),
      IsBorelFamily 1 B → IsCoveringEqualMass 1 1 1 0 (B 0)) := by
  intro h
  exact neg_isCoveringEqualMass_empty (h (fun _ _ => ∅) (fun _ => MeasurableSet.empty))

/-- 28. `algoLevel` affirmative: `algoLevel 1 1 1 0 (fun _ => Set.univ) 0 = 0`. -/
theorem pos_algoLevel_zero : algoLevel 1 1 1 0 (fun _ => Set.univ) 0 = 0 :=
  rfl

/-- 28. `algoLevel` negative: `algoLevel 1 1 1 0 (fun _ => Set.univ) 1 ≠ 0`. -/
theorem neg_algoLevel_one_ne_zero : algoLevel 1 1 1 0 (fun _ => Set.univ) 1 ≠ 0 := by
  simp only [algoLevel, pos_survivalAt_zero, pos_proposalMeasure_univ, ENNReal.toReal_one]
  norm_num

/-- 29. `algoSurvival` affirmative: `algoSurvival 1 1 1 0 (fun _ => Set.univ) 0 = 1`. -/
theorem pos_algoSurvival_zero : algoSurvival 1 1 1 0 (fun _ => Set.univ) 0 = 1 :=
  rfl

/-- 29. `algoSurvival` negative: `algoSurvival 1 1 1 0 (fun _ => Set.univ) 0 ≠ 0`. -/
theorem neg_algoSurvival_zero_ne_zero : algoSurvival 1 1 1 0 (fun _ => Set.univ) 0 ≠ 0 := by
  rw [pos_algoSurvival_zero]
  norm_num

/-- 30. `acceptProb` affirmative: `acceptProb 1 1 1 0 (fun _ => Set.univ) 0 0 = 0`. -/
theorem pos_acceptProb_zero : acceptProb 1 1 1 0 (fun _ => Set.univ) 0 0 = 0 :=
  rfl

/-- 30. `acceptProb` negative: `acceptProb 1 1 1 0 (fun _ => Set.univ) 1 0 ≠ 0`. -/
theorem neg_acceptProb_one_ne_zero : acceptProb 1 1 1 0 (fun _ => Set.univ) 1 0 ≠ 0 := by
  simp only [acceptProb, algoSurvival, algoLevel, pos_survivalAt_zero, pos_proposalMeasure_univ,
    ENNReal.toReal_one, zero_lt_one, ↓reduceIte, one_mul, sub_zero, div_one]
  have hpos : 0 < densityRatio (d := 1) 1 1 0 0 := pos_densityRatio_pos
  have hmin : 0 < min (max (densityRatio (d := 1) 1 1 0 0) 0) 1 :=
    lt_min (lt_max_of_lt_left hpos) zero_lt_one
  exact hmin.ne'

/-- 31. `agrsLaw` affirmative: `agrsLaw 1 1 1 B Set.univ = 1` for covering equal-mass `B`. -/
theorem pos_agrsLaw_univ (B : ℕ → Set (Fin 1 → ℝ)) (hB : IsCoveringEqualMass 1 1 1 0 B) :
    agrsLaw 1 1 1 B Set.univ = 1 := by
  have : IsProbabilityMeasure (agrsLaw 1 1 1 B) :=
    agrsLaw_isProb le_rfl zero_lt_one zero_lt_one 0 hB
  exact measure_univ

/-- 31. `agrsLaw` negative: `agrsLaw 1 1 1 B ≠ 0` for covering equal-mass `B`. -/
theorem neg_agrsLaw_ne_zero (B : ℕ → Set (Fin 1 → ℝ)) (hB : IsCoveringEqualMass 1 1 1 0 B) :
    agrsLaw 1 1 1 B ≠ 0 := by
  intro h
  have hu := pos_agrsLaw_univ B hB
  rw [h] at hu
  simp at hu

/-- 32. `stopTime` affirmative: `stopTime` is almost surely finite. -/
theorem pos_stopTime_as_finite (B : ℕ → Set (Fin 1 → ℝ)) (hB : IsCoveringEqualMass 1 1 1 0 B) :
    agrsLaw 1 1 1 B { ω | stopTime 1 1 1 0 B ω < ⊤ } = 1 :=
  ((theorem_1_rearrangement_and_correctness 1 le_rfl 1 1 zero_lt_one zero_lt_one).2.2.2.2 0 B hB).1

/-- 32. `stopTime` negative: `stopTime` is never `0` (one-based stopping index). -/
theorem neg_stopTime_ne_zero (B : ℕ → Set (Fin 1 → ℝ)) (ω : ℕ → (Fin 1 → ℝ) × ℝ) :
    stopTime 1 1 1 0 B ω ≠ 0 := by
  have hge : (1 : ℕ∞) ≤ stopTime 1 1 1 0 B ω := by
    unfold stopTime
    refine le_sInf ?_
    rintro k ⟨j, rfl, _⟩
    exact_mod_cast Nat.succ_pos j
  intro h0
  rw [h0] at hge
  exact not_le_of_gt (by decide : (0 : ℕ∞) < 1) hge

/-- 33. `outputX` affirmative: `outputX` has law `targetMeasure 1 0 1` on `Set.univ`. -/
theorem pos_outputX_law_univ (B : ℕ → Set (Fin 1 → ℝ)) (hB : IsCoveringEqualMass 1 1 1 0 B) :
    agrsLaw 1 1 1 B { ω | outputX 1 1 1 0 B ω ∈ Set.univ } = 1 := by
  rw [((theorem_1_rearrangement_and_correctness 1 le_rfl 1 1 zero_lt_one zero_lt_one).2.2.2.2
    0 B hB).2.2.1 Set.univ MeasurableSet.univ, pos_targetMeasure_univ]

/-- 33. `outputX` negative: `outputX` hits `∅` with probability `≠ 1`. -/
theorem neg_outputX_law_empty_ne_one (B : ℕ → Set (Fin 1 → ℝ)) (hB : IsCoveringEqualMass 1 1 1 0 B) :
    agrsLaw 1 1 1 B { ω | outputX 1 1 1 0 B ω ∈ (∅ : Set (Fin 1 → ℝ)) } ≠ 1 := by
  rw [((theorem_1_rearrangement_and_correctness 1 le_rfl 1 1 zero_lt_one zero_lt_one).2.2.2.2
    0 B hB).2.2.1 ∅ MeasurableSet.empty, measure_empty]
  exact zero_ne_one

/-- 34. `expectedRuntime` affirmative: `1 ≤ expectedRuntime 1 1 1 0 B`. -/
theorem pos_expectedRuntime_ge_one (B : ℕ → Set (Fin 1 → ℝ)) (hB : IsCoveringEqualMass 1 1 1 0 B) :
    1 ≤ expectedRuntime 1 1 1 0 B := by
  have h := theorem_3_iterated_log_law.2.2.2.2.1 1 1 zero_lt_one zero_lt_one B hB
  have hkl : 0 < klGauss 1 1 1 0 := pos_klGauss_pos
  have hS2 : 0 < agrsSurvival 1 1 1 0 2 :=
    (theorem_1_rearrangement_and_correctness 1 le_rfl 1 1 zero_lt_one zero_lt_one).2.1.1 1 |>.2.2.2.2
  have hle : agrsSurvival 1 1 1 0 2 ≤ expectedRuntime 1 1 1 0 B - 1 := by
    rwa [div_le_div_iff_of_pos_right hkl] at h
  linarith

/-- 34. `expectedRuntime` negative: `expectedRuntime 1 1 1 0 B ≠ 0`. -/
theorem neg_expectedRuntime_ne_zero (B : ℕ → Set (Fin 1 → ℝ)) (hB : IsCoveringEqualMass 1 1 1 0 B) :
    expectedRuntime 1 1 1 0 B ≠ 0 := by
  linarith [pos_expectedRuntime_ge_one B hB]

/-- 35. `gammaRate` affirmative: `1 / gammaRate 1 = 2 / Real.log 3`. -/
theorem pos_gammaRate_one : 1 / gammaRate 1 = 2 / Real.log 3 :=
  (theorem_2_contraction_and_slope 1 le_rfl 1 1 zero_lt_one zero_lt_one).2.2.2.2.1

/-- 35. `gammaRate` negative: `gammaRate 1 ≠ 0`. -/
theorem neg_gammaRate_one_ne_zero : gammaRate 1 ≠ 0 :=
  (gammaRate_pos le_rfl).ne'

/-- 36. `ballConst` affirmative: `0 < ballConst 1`. -/
theorem pos_ballConst_pos : 0 < ballConst 1 := by
  unfold ballConst
  have hG : 0 < Real.Gamma (((1 : ℕ) : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by norm_num)
  positivity

/-- 36. `ballConst` negative: `ballConst 1 ≠ 0`. -/
theorem neg_ballConst_ne_zero : ballConst 1 ≠ 0 :=
  pos_ballConst_pos.ne'

/-- 37. `refNormRadius` affirmative: `(refNormRadius 1 1 1 1)² = ln 2`. -/
theorem pos_refNormRadius_one_sq : (refNormRadius 1 1 1 1) ^ 2 = Real.log 2 := by
  have h := (theorem_2_contraction_and_slope 1 le_rfl 1 1 zero_lt_one zero_lt_one).1.2.1
  rw [pos_snrRatio_one] at h
  norm_num at h
  exact h

/-- 37. `refNormRadius` negative: `refNormRadius 1 1 1 1 ≠ 0`. -/
theorem neg_refNormRadius_one_ne_zero : refNormRadius 1 1 1 1 ≠ 0 := by
  intro h
  have hsq := pos_refNormRadius_one_sq
  rw [h, zero_pow two_ne_zero] at hsq
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-- 38. `crossoverIndex` affirmative: `crossoverIndex 1 1` lies within `[-2, +1]` of `logStar`. -/
theorem pos_crossoverIndex_bounds :
    (logStar (1 / noiseRatio 1 1) : ℤ) - 2 ≤ (crossoverIndex 1 1 : ℤ) ∧
    (crossoverIndex 1 1 : ℤ) ≤ (logStar (1 / noiseRatio 1 1) : ℤ) + 1 :=
  theorem_3_iterated_log_law.1 1 1 zero_lt_one zero_lt_one

/-- 38. `crossoverIndex` negative: `crossoverIndex 1 1 ≠ 0`. -/
theorem neg_crossoverIndex_ne_zero : crossoverIndex 1 1 ≠ 0 := by
  have hge : 1 ≤ crossoverIndex 1 1 := (crossoverIndex_mem zero_lt_one zero_lt_one).1
  omega

/-- 39. `iterLog` affirmative: `iterLog 0 2 = 2`. -/
theorem pos_iterLog_zero : iterLog 0 2 = 2 :=
  rfl

/-- 39. `iterLog` negative: `iterLog 0 2 ≠ 1`. -/
theorem neg_iterLog_zero_ne_one : iterLog 0 2 ≠ 1 := by
  simp [iterLog]

/-- 40. `logStar` affirmative: `logStar 1 = 0`. -/
theorem pos_logStar_one : logStar 1 = 0 := by
  unfold logStar
  exact Nat.sInf_eq_zero.mpr (Or.inl (by simp [iterLog]))

/-- 40. `logStar` negative: `logStar 2 ≠ 0`. -/
theorem neg_logStar_two_ne_zero : logStar 2 ≠ 0 := by
  intro h
  have hne : { n : ℕ | iterLog n 2 ≤ 1 }.Nonempty := by
    refine ⟨1, ?_⟩
    simp only [Set.mem_ofPred_eq, iterLog]
    have hlog2 : Real.log 2 < 1 := by
      have hexp : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
    linarith
  have hmem : logStar 2 ∈ { n : ℕ | iterLog n 2 ≤ 1 } := Nat.sInf_mem hne
  rw [h] at hmem
  simp only [Set.mem_ofPred_eq, iterLog] at hmem
  linarith

/-- 41. `pmfK` affirmative: `0 < pmfK 1 1 1 0 B 1`. -/
theorem pos_pmfK_pos (B : ℕ → Set (Fin 1 → ℝ)) (hB : IsCoveringEqualMass 1 1 1 0 B) :
    0 < pmfK 1 1 1 0 B 1 :=
  ((theorem_4_entropy_and_excess_decomposition.2.2.1 1 le_rfl 1 1 zero_lt_one zero_lt_one).1
    0 B hB).1 0

/-- 41. `pmfK` negative: `pmfK 1 1 1 0 B 1 ≠ 0`. -/
theorem neg_pmfK_ne_zero (B : ℕ → Set (Fin 1 → ℝ)) (hB : IsCoveringEqualMass 1 1 1 0 B) :
    pmfK 1 1 1 0 B 1 ≠ 0 :=
  (pos_pmfK_pos B hB).ne'

/-- 42. `condEntropyK` affirmative: exact three-term decomposition identity at the fixed mean `μ = 0`. -/
theorem pos_condEntropyK_decomp (B : ℕ → Set (Fin 1 → ℝ)) (hB : IsCoveringEqualMass 1 1 1 0 B) :
    condEntropyK 1 1 1 0 B + expectedNegLogMass 1 1 1 0 B - klGauss 1 1 1 0 =
      condMutualInfoXK 1 1 1 0 B + expectedNegLogSurv 1 1 1 0 B +
        expectedNegLogBeta 1 1 1 0 B :=
  ((theorem_4_entropy_and_excess_decomposition.2.2.1 1 le_rfl 1 1 zero_lt_one zero_lt_one).1
    0 B hB).2.2.2.2.2.2.2.2.2.2

/-- 42. `condEntropyK` negative: total coding cost is not equal to `klGauss`. -/
theorem neg_condEntropyK_plus_mass_ne_kl (B : ℕ → Set (Fin 1 → ℝ))
    (hB : IsCoveringEqualMass 1 1 1 0 B) :
    condEntropyK 1 1 1 0 B + expectedNegLogMass 1 1 1 0 B ≠ klGauss 1 1 1 0 := by
  have h := (theorem_4_entropy_and_excess_decomposition.2.2.1 1 le_rfl 1 1 zero_lt_one zero_lt_one).1
    0 B hB
  linarith [h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2]

/-- 43. `margPmfK` affirmative: marginal entropy series over `margPmfK` is summable. -/
theorem pos_margPmfK_summable (B : (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ))
    (hBF : IsBorelFamily 1 B) (hB : ∀ μ, IsCoveringEqualMass 1 1 1 μ (B μ)) :
    Summable (fun j : ℕ =>
      let p := margPmfK 1 1 1 B (j + 1); if p ≤ 0 then 0 else -p * Real.log p) :=
  ((theorem_4_entropy_and_excess_decomposition.2.2.1 1 le_rfl 1 1 zero_lt_one zero_lt_one).2.1
    B hBF hB).1

/-- 43. `margPmfK` negative: `margPmfK 1 1 1 B 1 ≠ 0`. -/
theorem neg_margPmfK_ne_zero (B : (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ))
    (_hBF : IsBorelFamily 1 B) (hB : ∀ μ, IsCoveringEqualMass 1 1 1 μ (B μ)) :
    margPmfK 1 1 1 B 1 ≠ 0 :=
  ((margPmfK_props le_rfl zero_lt_one zero_lt_one B hB).2.1 0).ne'

/-- 44. `margEntropyK` affirmative: `margEntropyK 1 1 1 B < 43 / 10`. -/
theorem pos_margEntropyK_lt (B : (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ))
    (hBF : IsBorelFamily 1 B) (hB : ∀ μ, IsCoveringEqualMass 1 1 1 μ (B μ)) :
    margEntropyK 1 1 1 B < 43 / 10 :=
  theorem_4_entropy_and_excess_decomposition.2.1.1 1 1 zero_lt_one zero_lt_one B hBF hB

/-- 44. `margEntropyK` negative: `margEntropyK 1 1 1 B ≠ 5`. -/
theorem neg_margEntropyK_ne_five (B : (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ))
    (hBF : IsBorelFamily 1 B) (hB : ∀ μ, IsCoveringEqualMass 1 1 1 μ (B μ)) :
    margEntropyK 1 1 1 B ≠ 5 := by
  linarith [pos_margEntropyK_lt B hBF hB]

/-- 45. `mutualInfoKMu` affirmative: `0 ≤ mutualInfoKMu 1 1 1 B`. -/
theorem pos_mutualInfoKMu_nonneg (B : (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ))
    (hBF : IsBorelFamily 1 B) (hB : ∀ μ, IsCoveringEqualMass 1 1 1 μ (B μ)) :
    0 ≤ mutualInfoKMu 1 1 1 B :=
  ((theorem_4_entropy_and_excess_decomposition.2.2.1 1 le_rfl 1 1 zero_lt_one zero_lt_one).2.1
    B hBF hB).2.2.2.2.2.2.1

/-- 45. `mutualInfoKMu` negative: `¬ (mutualInfoKMu 1 1 1 B < 0)`. -/
theorem neg_mutualInfoKMu_not_neg (B : (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ))
    (hBF : IsBorelFamily 1 B) (hB : ∀ μ, IsCoveringEqualMass 1 1 1 μ (B μ)) :
    ¬ (mutualInfoKMu 1 1 1 B < 0) :=
  not_lt_of_ge (pos_mutualInfoKMu_nonneg B hBF hB)

/-- 46. `klMeasures` & 47. `condOutputLaw` affirmative: conditional KL series is summable. -/
theorem pos_klMeasures_condOutputLaw_summable (B : ℕ → Set (Fin 1 → ℝ))
    (hB : IsCoveringEqualMass 1 1 1 0 B) :
    Summable (fun j : ℕ => pmfK 1 1 1 0 B (j + 1) *
      klMeasures (condOutputLaw 1 1 1 0 B (j + 1)) (targetMeasure 1 0 1)) :=
  ((theorem_4_entropy_and_excess_decomposition.2.2.1 1 le_rfl 1 1 zero_lt_one zero_lt_one).1
    0 B hB).2.2.2.2.1

/-- 46. `klMeasures` negative: weighted KL sum is not negative. -/
theorem neg_klMeasures_weighted_sum_not_neg (B : ℕ → Set (Fin 1 → ℝ))
    (hB : IsCoveringEqualMass 1 1 1 0 B) :
    ¬ ((∑' j : ℕ, pmfK 1 1 1 0 B (j + 1) *
      klMeasures (condOutputLaw 1 1 1 0 B (j + 1)) (targetMeasure 1 0 1)) < 0) := by
  have h := ((theorem_4_entropy_and_excess_decomposition.2.2.1 1 le_rfl 1 1 zero_lt_one zero_lt_one).1
    0 B hB).2.2.2.2.2.2.2.1
  exact not_lt_of_ge h

/-- 47. `condOutputLaw` negative: `condOutputLaw 1 1 1 0 B 1 ≠ 0`. -/
theorem neg_condOutputLaw_ne_zero (B : ℕ → Set (Fin 1 → ℝ))
    (hB : IsCoveringEqualMass 1 1 1 0 B) :
    condOutputLaw 1 1 1 0 B 1 ≠ 0 := by
  intro h
  have hp : 0 < pmfK 1 1 1 0 B 1 := pos_pmfK_pos B hB
  have hne : agrsLaw 1 1 1 B { ω | stopTime 1 1 1 0 B ω = ((1 : ℕ) : ℕ∞) } ≠ 0 := by
    intro hz
    have : pmfK 1 1 1 0 B 1 = 0 := by unfold pmfK; rw [hz]; simp
    linarith
  have : IsProbabilityMeasure (agrsLaw 1 1 1 B) :=
    agrsLaw_isProb le_rfl zero_lt_one zero_lt_one 0 hB
  have : IsProbabilityMeasure
      (ProbabilityTheory.cond (agrsLaw 1 1 1 B) { ω | stopTime 1 1 1 0 B ω = ((1 : ℕ) : ℕ∞) }) :=
    ProbabilityTheory.cond_isProbabilityMeasure hne
  have hm : Measurable (outputX 1 1 1 0 B) :=
    measurable_outputX 0 B
  have hu : condOutputLaw 1 1 1 0 B 1 Set.univ = 1 := by
    unfold condOutputLaw
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]
  rw [h] at hu
  simp at hu

/-- 48. `condMutualInfoXK` affirmative: `0 ≤ condMutualInfoXK 1 1 1 0 B`. -/
theorem pos_condMutualInfoXK_nonneg (B : ℕ → Set (Fin 1 → ℝ))
    (hB : IsCoveringEqualMass 1 1 1 0 B) :
    0 ≤ condMutualInfoXK 1 1 1 0 B :=
  ((theorem_4_entropy_and_excess_decomposition.2.2.1 1 le_rfl 1 1 zero_lt_one zero_lt_one).1
    0 B hB).2.2.2.2.2.2.2.1

/-- 48. `condMutualInfoXK` negative: `¬ (condMutualInfoXK 1 1 1 0 B < 0)`. -/
theorem neg_condMutualInfoXK_not_neg (B : ℕ → Set (Fin 1 → ℝ))
    (hB : IsCoveringEqualMass 1 1 1 0 B) :
    ¬ (condMutualInfoXK 1 1 1 0 B < 0) :=
  not_lt_of_ge (pos_condMutualInfoXK_nonneg B hB)

/-- 49. `expectedNegLogMass` affirmative: bounded within `[-2.2, +5.5]` of `klGauss`. -/
theorem pos_expectedNegLogMass_bounds (B : ℕ → Set (Fin 1 → ℝ))
    (hB : IsCoveringEqualMass 1 1 1 0 B) :
    klGauss 1 1 1 0 - 22 / 10 < expectedNegLogMass 1 1 1 0 B ∧
    expectedNegLogMass 1 1 1 0 B < klGauss 1 1 1 0 + 55 / 10 :=
  theorem_4_entropy_and_excess_decomposition.2.2.2.1 1 1 zero_lt_one zero_lt_one 0 B hB

/-- 49. `expectedNegLogMass` negative: `expectedNegLogMass 1 1 1 0 B ≠ klGauss 1 1 1 0 + 10`. -/
theorem neg_expectedNegLogMass_ne_large (B : ℕ → Set (Fin 1 → ℝ))
    (hB : IsCoveringEqualMass 1 1 1 0 B) :
    expectedNegLogMass 1 1 1 0 B ≠ klGauss 1 1 1 0 + 10 := by
  linarith [(pos_expectedNegLogMass_bounds B hB).2]

/-- 50. `expectedNegLogSurv` affirmative: `0 < expectedNegLogSurv 1 1 1 0 B`. -/
theorem pos_expectedNegLogSurv_pos (B : ℕ → Set (Fin 1 → ℝ))
    (hB : IsCoveringEqualMass 1 1 1 0 B) :
    0 < expectedNegLogSurv 1 1 1 0 B :=
  ((theorem_4_entropy_and_excess_decomposition.2.2.1 1 le_rfl 1 1 zero_lt_one zero_lt_one).1
    0 B hB).2.2.2.2.2.2.2.2.1

/-- 50. `expectedNegLogSurv` negative: `expectedNegLogSurv 1 1 1 0 B ≠ 0`. -/
theorem neg_expectedNegLogSurv_ne_zero (B : ℕ → Set (Fin 1 → ℝ))
    (hB : IsCoveringEqualMass 1 1 1 0 B) :
    expectedNegLogSurv 1 1 1 0 B ≠ 0 :=
  (pos_expectedNegLogSurv_pos B hB).ne'

/-- 51. `expectedNegLogBeta` affirmative: `0 < expectedNegLogBeta 1 1 1 0 B`. -/
theorem pos_expectedNegLogBeta_pos (B : ℕ → Set (Fin 1 → ℝ))
    (hB : IsCoveringEqualMass 1 1 1 0 B) :
    0 < expectedNegLogBeta 1 1 1 0 B :=
  ((theorem_4_entropy_and_excess_decomposition.2.2.1 1 le_rfl 1 1 zero_lt_one zero_lt_one).1
    0 B hB).2.2.2.2.2.2.2.2.2.1

/-- 51. `expectedNegLogBeta` negative: `expectedNegLogBeta 1 1 1 0 B ≠ 0`. -/
theorem neg_expectedNegLogBeta_ne_zero (B : ℕ → Set (Fin 1 → ℝ))
    (hB : IsCoveringEqualMass 1 1 1 0 B) :
    expectedNegLogBeta 1 1 1 0 B ≠ 0 :=
  (pos_expectedNegLogBeta_pos B hB).ne'

/-- 52. `stdGauss` affirmative: `stdGauss 1 Set.univ = 1`. -/
theorem pos_stdGauss_univ : stdGauss 1 Set.univ = 1 :=
  measure_univ

/-- 52. `stdGauss` negative: `stdGauss 1 ≠ 0`. -/
theorem neg_stdGauss_ne_zero : stdGauss 1 ≠ 0 := by
  intro h
  have hu := pos_stdGauss_univ
  rw [h] at hu
  simp at hu

/-- 53. `stdBallMass` affirmative: `0 < stdBallMass 1 0 1`. -/
theorem pos_stdBallMass_pos : 0 < stdBallMass 1 0 1 :=
  (stdBallMass_mem_Ioo le_rfl 0 zero_lt_one).1

/-- 53. `stdBallMass` negative: `stdBallMass 1 0 1 ≠ 0`. -/
theorem neg_stdBallMass_ne_zero : stdBallMass 1 0 1 ≠ 0 :=
  pos_stdBallMass_pos.ne'

/-- 54. `sphCoeff` affirmative: `sphCoeff 1 0 = 1`. -/
theorem pos_sphCoeff_zero : sphCoeff 1 0 = 1 :=
  sphCoeff_zero 1

/-- 54. `sphCoeff` negative: `sphCoeff 1 0 ≠ 0`. -/
theorem neg_sphCoeff_ne_zero : sphCoeff 1 0 ≠ 0 := by
  rw [pos_sphCoeff_zero]
  norm_num

/-- 55. `sphMGF` affirmative: `1 ≤ sphMGF 1 0`. -/
theorem pos_sphMGF_ge_one : 1 ≤ sphMGF 1 0 :=
  sphMGF_ge_one le_rfl 0

/-- 55. `sphMGF` negative: `sphMGF 1 0 ≠ 0`. -/
theorem neg_sphMGF_ne_zero : sphMGF 1 0 ≠ 0 :=
  (sphMGF_pos le_rfl 0).ne'

/-- 56. `sphF1` affirmative: `sphF1 1 0 = 1`. -/
theorem pos_sphF1_zero : sphF1 1 0 = 1 :=
  sphF1_zero 1

/-- 56. `sphF1` negative: `sphF1 1 0 ≠ 0`. -/
theorem neg_sphF1_ne_zero : sphF1 1 0 ≠ 0 := by
  rw [pos_sphF1_zero]
  norm_num

/-- 57. `sphF2` affirmative: `0 < sphF2 1 0`. -/
theorem pos_sphF2_pos : 0 < sphF2 1 0 :=
  sphF2_pos le_rfl le_rfl

/-- 57. `sphF2` negative: `sphF2 1 0 ≠ 0`. -/
theorem neg_sphF2_ne_zero : sphF2 1 0 ≠ 0 :=
  pos_sphF2_pos.ne'

/-- 58. `sphW` affirmative: `0 < sphW 1 1`. -/
theorem pos_sphW_pos : 0 < sphW 1 1 :=
  ((lemma_5_spherical_mgf_riccati 1 le_rfl).2.2.2 1 zero_lt_one).1

/-- 58. `sphW` negative: `sphW 1 1 ≠ 0`. -/
theorem neg_sphW_ne_zero : sphW 1 1 ≠ 0 :=
  pos_sphW_pos.ne'

/-- 59. `stdBallRadius` affirmative: `0 < stdBallRadius 1 0 (1 / 2)`. -/
theorem pos_stdBallRadius_pos : 0 < stdBallRadius 1 0 (1 / 2) :=
  ((lemma_6_radius_flow_and_concavity 1 le_rfl).1.1 0).2.2.2.2 (1 / 2)
    ⟨by norm_num, by norm_num⟩ |>.1

/-- 59. `stdBallRadius` negative: `stdBallRadius 1 0 (1 / 2) ≠ 0`. -/
theorem neg_stdBallRadius_ne_zero : stdBallRadius 1 0 (1 / 2) ≠ 0 :=
  pos_stdBallRadius_pos.ne'

/-- 60. `phiTransfer` affirmative: `1 < deriv (phiTransfer 1 1 0) 1`. -/
theorem pos_phiTransfer_deriv_gt_one : 1 < deriv (phiTransfer 1 1 0) 1 :=
  ((lemma_6_radius_flow_and_concavity 1 le_rfl).2 0 1 le_rfl zero_lt_one).2 1 zero_lt_one |>.1

/-- 60. `phiTransfer` negative: `deriv (deriv (phiTransfer 1 1 0)) 1 ≠ 0`. -/
theorem neg_phiTransfer_deriv2_ne_zero : deriv (deriv (phiTransfer 1 1 0)) 1 ≠ 0 :=
  (((lemma_6_radius_flow_and_concavity 1 le_rfl).2 0 1 le_rfl zero_lt_one).2 1 zero_lt_one).2.ne

/-- 61. `numInt` affirmative: `0 < numInt (1 / 2) 1`. -/
theorem pos_numInt_pos : 0 < numInt (1 / 2) 1 :=
  numInt_pos (by norm_num) (by norm_num) zero_lt_one

/-- 61. `numInt` negative: `numInt (1 / 2) 1 ≠ 0`. -/
theorem neg_numInt_ne_zero : numInt (1 / 2) 1 ≠ 0 :=
  pos_numInt_pos.ne'

/-- 62. `denInt` affirmative: `0 < denInt 1`. -/
theorem pos_denInt_pos : 0 < denInt 1 :=
  denInt_pos zero_lt_one

/-- 62. `denInt` negative: `denInt 1 ≠ 0`. -/
theorem neg_denInt_ne_zero : denInt 1 ≠ 0 :=
  pos_denInt_pos.ne'

/-- 63. `scaledStep` affirmative: `0 < scaledStep (1 / 2) 1`. -/
theorem pos_scaledStep_pos : 0 < scaledStep (1 / 2) 1 :=
  scaledStep_pos (by norm_num) (by norm_num) zero_lt_one

/-- 63. `scaledStep` negative: `scaledStep (1 / 2) 1 ≠ 0`. -/
theorem neg_scaledStep_ne_zero : scaledStep (1 / 2) 1 ≠ 0 :=
  pos_scaledStep_pos.ne'

/-- 64. `scaledRad` affirmative: `1 / √2 < scaledRad 1 1 (crossoverIndex 1 1)`. -/
theorem pos_scaledRad_crossover_gt : 1 / Real.sqrt 2 < scaledRad 1 1 (crossoverIndex 1 1) :=
  (lemma_7_post_crossover_mass_bounds.2 1 1 zero_lt_one zero_lt_one).2.2.1

/-- 64. `scaledRad` negative: `scaledRad 1 1 (crossoverIndex 1 1) ≠ 0`. -/
theorem neg_scaledRad_crossover_ne_zero : scaledRad 1 1 (crossoverIndex 1 1) ≠ 0 := by
  have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  linarith [pos_scaledRad_crossover_gt]

/-- 65. `coupleMeasure` affirmative: `coupleMeasure 1 0 1 Set.univ = 1`. -/
theorem pos_coupleMeasure_univ : coupleMeasure 1 0 1 Set.univ = 1 := by
  have : IsProbabilityMeasure (coupleMeasure 1 0 1) := coupleMeasure_isProb 1 0 zero_lt_one
  exact measure_univ

/-- 65. `coupleMeasure` negative: `coupleMeasure 1 0 1 ≠ 0`. -/
theorem neg_coupleMeasure_ne_zero : coupleMeasure 1 0 1 ≠ 0 := by
  intro h
  have hu := pos_coupleMeasure_univ
  rw [h] at hu
  simp at hu

/-- 66. `tildeK` affirmative: `tildeK` is almost surely finite under `coupleMeasure`. -/
theorem pos_tildeK_as_finite (B : ℕ → Set (Fin 1 → ℝ)) (hB : IsCoveringEqualMass 1 1 1 0 B) :
    coupleMeasure 1 0 1 { p | tildeK 1 1 1 0 p < ⊤ } = 1 :=
  (lemma_8_coupling_and_level_bounds.1 1 le_rfl 1 1 zero_lt_one zero_lt_one 0 B hB).1

/-- 66. `tildeK` negative: `tildeK` is never `0` (one-based coupled stopping index). -/
theorem neg_tildeK_ne_zero (p : (Fin 1 → ℝ) × ℝ) : tildeK 1 1 1 0 p ≠ 0 := by
  have hge : (1 : ℕ∞) ≤ tildeK 1 1 1 0 p := by
    unfold tildeK
    refine le_sInf ?_
    rintro k ⟨j, rfl, _⟩
    exact_mod_cast Nat.succ_pos j
  intro h0
  rw [h0] at hge
  exact not_le_of_gt (by decide : (0 : ℕ∞) < 1) hge

end GaussianAGRS.Sanity
