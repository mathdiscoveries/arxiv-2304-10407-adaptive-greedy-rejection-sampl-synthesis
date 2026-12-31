/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GaussianAGRS.Contraction

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 Exact Sampling (Theorem 1(5)), Global Affine Runtime Bound (Theorem 2(2)),
and Sharp Asymptotic Slope `1 / γ_d` (Theorem 2(3))

Proves:
1. Theorem 1(5): `agrsLaw` probability measure, exact cylinder-box survival identity
   `P[K ≥ j + 1] = S_{j+1}^μ`, exact accepted-layer sub-probability density `α_{j+1}^μ`,
   `P[K < ∞] = 1`, `X_K ~ Q_μ`, and `expectedRuntime = ∑' j, S_{j+1}^μ`.
2. Theorem 2(2): Universal survival entropy bound `-∑ p_k ln S_k ≤ 1`, global affine runtime
   upper bound in all `d ≥ 1`, `d = 1` specialization, uniform `D₀` multiple, and fixed-scale multiple.
3. Theorem 2(3): Variance of `ln r_μ(μ + ρ Z)` + Chebyshev giving `lim_{‖μ‖→∞} E[K|μ]/D_KL = 1/γ_d`,
   `StrictAnti (fun n => 1 / gammaRate (n + 1))`, `1 / gammaRate 1 = 2 / ln 3`, and limit `1`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Set Filter

namespace GaussianAGRS

/-! ### Accepted-Layer Sub-Probability Density and Cylinder Induction (Theorem 1(5)) -/

/-- Accepted-layer sub-probability density `α_{j+1}^μ(x) = 1_{H_j^μ}(x) min(r_μ(x) - L_j^μ, S_{j+1}^μ / w_j)`. -/
noncomputable def alphaDensity (d : ℕ) (σ ρ : ℝ) (μ : Fin d → ℝ) (j : ℕ) (x : Fin d → ℝ) : ℝ :=
  if agrsLevel d σ ρ μ j ≤ densityRatio σ ρ μ x then
    min (densityRatio σ ρ μ x - agrsLevel d σ ρ μ j)
      (agrsSurvival d σ ρ μ (j + 1) / refMass d σ ρ j)
  else 0

lemma algoLevel_eq_agrsLevel {d : ℕ} {σ ρ : ℝ} {μ : Fin d → ℝ} {B : ℕ → Set (Fin d → ℝ)}
    (hB : IsCoveringEqualMass d σ ρ μ B) :
    ∀ j : ℕ, algoLevel d σ ρ μ B j = agrsLevel d σ ρ μ j := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [algoLevel, agrsLevel, ih, (hB j).2.1]

lemma algoSurvival_eq_agrsSurvival {d : ℕ} {σ ρ : ℝ} {μ : Fin d → ℝ} {B : ℕ → Set (Fin d → ℝ)}
    (hB : IsCoveringEqualMass d σ ρ μ B) :
    ∀ j : ℕ, algoSurvival d σ ρ μ B j = agrsSurvival d σ ρ μ j
  | 0 => rfl
  | j + 1 => by simp only [algoSurvival, agrsSurvival, algoLevel_eq_agrsLevel hB j]

lemma agrsLevel_nonneg {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) (j : ℕ) : 0 ≤ agrsLevel d σ ρ μ j := by
  cases j with
  | zero => exact le_rfl
  | succ m =>
    have h := (theorem_1_part2 hd hσ hρ).2 (m + 1) μ 0 (fun _ => 1) (by omega) (by
      simp only [normSq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, Finset.sum_const_zero, one_pow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]; exact_mod_cast hd)
    exact h.1.le

lemma agrsLevel_lt_peak {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) (j : ℕ) : agrsLevel d σ ρ μ j < densityPeak d σ ρ μ := by
  cases j with
  | zero => exact densityPeak_pos d hσ hρ μ
  | succ m =>
    have h := (theorem_1_part2 hd hσ hρ).2 (m + 1) μ 0 (fun _ => 1) (by omega) (by
      simp only [normSq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, Finset.sum_const_zero, one_pow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]; exact_mod_cast hd)
    exact h.2.1

lemma agrsSurvival_pos {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) (j : ℕ) : 0 < agrsSurvival d σ ρ μ (j + 1) := by
  cases j with
  | zero =>
    simp only [agrsSurvival, agrsLevel, survivalAt, superlevelSet_zero d hσ hρ μ,
      measure_univ, ENNReal.toReal_one, zero_mul, sub_zero]
    exact zero_lt_one
  | succ m =>
    have h := (theorem_1_part2 hd hσ hρ).2 (m + 1) μ 0 (fun _ => 1) (by omega) (by
      simp only [normSq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, Finset.sum_const_zero, one_pow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]; exact_mod_cast hd)
    exact h.2.2.1

lemma agrsSurvival_le_one {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) (j : ℕ) : agrsSurvival d σ ρ μ (j + 1) ≤ 1 := by
  unfold agrsSurvival survivalAt
  have hQ : (targetMeasure d μ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ j))).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hnn : 0 ≤ agrsLevel d σ ρ μ j *
      (proposalMeasure d σ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ j))).toReal :=
    mul_nonneg (agrsLevel_nonneg hd hσ hρ μ j) ENNReal.toReal_nonneg
  linarith

lemma agrsLevel_one_eq_one {d : ℕ} {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (μ : Fin d → ℝ) :
    agrsLevel d σ ρ μ 1 = 1 := by
  change 0 + survivalAt d σ ρ μ 0 / refMass d σ ρ 0 = 1
  unfold survivalAt
  rw [superlevelSet_zero d hσ hρ μ, refMass_zero d hσ hρ, measure_univ, ENNReal.toReal_one]
  norm_num

lemma agrsLevel_strictMono {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) : StrictMono (agrsLevel d σ ρ μ) :=
  strictMono_nat_of_lt_succ fun j => by
    change agrsLevel d σ ρ μ j < agrsLevel d σ ρ μ j + agrsSurvival d σ ρ μ (j + 1) / refMass d σ ρ j
    linarith [div_pos (agrsSurvival_pos hd hσ hρ μ j) (refSeq_strict_mono hd hσ hρ j).2.2.2.1]

lemma alphaDensity_nonneg {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) (j : ℕ) (x : Fin d → ℝ) : 0 ≤ alphaDensity d σ ρ μ j x := by
  unfold alphaDensity
  split_ifs with h
  · exact le_min (sub_nonneg.mpr h)
      (div_nonneg (agrsSurvival_pos hd hσ hρ μ j).le (refSeq_strict_mono hd hσ hρ j).2.2.2.1.le)
  · exact le_rfl

lemma alphaDensity_eq_acceptProb {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) {B : ℕ → Set (Fin d → ℝ)} (hB : IsCoveringEqualMass d σ ρ μ B)
    (j : ℕ) (x : Fin d → ℝ) :
    (agrsSurvival d σ ρ μ (j + 1) / refMass d σ ρ j) *
      (B (j + 1)).indicator (fun y => acceptProb d σ ρ μ B (j + 1) y) x =
      alphaDensity d σ ρ μ j x := by
  have hS : 0 < agrsSurvival d σ ρ μ (j + 1) := agrsSurvival_pos hd hσ hρ μ j
  have hw : 0 < refMass d σ ρ j := (refSeq_strict_mono hd hσ hρ j).2.2.2.1
  have hacc : acceptProb d σ ρ μ B (j + 1) x =
      min (max (refMass d σ ρ j * (densityRatio σ ρ μ x - agrsLevel d σ ρ μ j) /
        agrsSurvival d σ ρ μ (j + 1)) 0) 1 := by
    simp only [acceptProb, algoSurvival_eq_agrsSurvival hB, algoLevel_eq_agrsLevel hB,
      (hB j).2.1, hS, ↓reduceIte]
  unfold alphaDensity
  by_cases hxH : agrsLevel d σ ρ μ j ≤ densityRatio σ ρ μ x
  · have hxB : x ∈ B (j + 1) := (hB j).2.2 hxH
    rw [indicator_of_mem hxB, hacc]
    simp only [hxH, ↓reduceIte]
    have hnn : 0 ≤ refMass d σ ρ j * (densityRatio σ ρ μ x - agrsLevel d σ ρ μ j) /
        agrsSurvival d σ ρ μ (j + 1) :=
      div_nonneg (mul_nonneg hw.le (sub_nonneg.mpr hxH)) hS.le
    rw [max_eq_left hnn, mul_min_of_nonneg _ _ (div_nonneg hS.le hw.le), mul_one]
    congr 1
    field_simp [hS.ne', hw.ne']
  · simp only [hxH, ↓reduceIte]
    by_cases hxB : x ∈ B (j + 1)
    · rw [indicator_of_mem hxB, hacc]
      have hnp : refMass d σ ρ j * (densityRatio σ ρ μ x - agrsLevel d σ ρ μ j) /
          agrsSurvival d σ ρ μ (j + 1) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hw.le (by linarith)) hS.le
      rw [max_eq_right hnp, min_eq_left zero_le_one, mul_zero]
    · rw [indicator_of_notMem hxB, mul_zero]

lemma acceptProb_mem_Icc {d : ℕ} (σ ρ : ℝ) (μ : Fin d → ℝ) (B : ℕ → Set (Fin d → ℝ))
    (j : ℕ) (x : Fin d → ℝ) :
    acceptProb d σ ρ μ B (j + 1) x ∈ Icc (0 : ℝ) 1 := by
  simp only [acceptProb]
  split_ifs with h
  · exact ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  · exact ⟨le_rfl, zero_le_one⟩

lemma measurable_acceptProb {d : ℕ} (σ ρ : ℝ) (μ : Fin d → ℝ) (B : ℕ → Set (Fin d → ℝ)) (j : ℕ) :
    Measurable (acceptProb d σ ρ μ B (j + 1)) := by
  have heq : acceptProb d σ ρ μ B (j + 1) = fun x =>
      if 0 < algoSurvival d σ ρ μ B (j + 1) then
        min (max ((proposalMeasure d σ ρ (B (j + 1))).toReal *
          (densityRatio σ ρ μ x - algoLevel d σ ρ μ B j) /
            algoSurvival d σ ρ μ B (j + 1)) 0) 1
      else 0 := rfl
  rw [heq]
  split_ifs
  · exact ((((densityRatio_measurable σ ρ μ).sub measurable_const).const_mul _).div_const _ |>.max
      measurable_const).min measurable_const
  · exact measurable_const

/-- Key step integral: `∫_A α_{j+1}^μ dP = (Q_μ(H_j^μ ∩ A) - L_j^μ P(H_j^μ ∩ A)) - (Q_μ(H_{j+1}^μ ∩ A) - L_{j+1}^μ P(H_{j+1}^μ ∩ A))`. -/
lemma lintegral_alphaDensity_eq {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) (j : ℕ) {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) :
    (∫⁻ x in A, ENNReal.ofReal (alphaDensity d σ ρ μ j x) ∂(proposalMeasure d σ ρ)).toReal =
      ((targetMeasure d μ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ j) ∩ A)).toReal -
        agrsLevel d σ ρ μ j *
          (proposalMeasure d σ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ j) ∩ A)).toReal) -
      ((targetMeasure d μ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ (j + 1)) ∩ A)).toReal -
        agrsLevel d σ ρ μ (j + 1) *
          (proposalMeasure d σ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ (j + 1)) ∩ A)).toReal) := by
  set P := proposalMeasure d σ ρ
  set Q := targetMeasure d μ ρ
  set H₀ := superlevelSet d σ ρ μ (agrsLevel d σ ρ μ j)
  set H₁ := superlevelSet d σ ρ μ (agrsLevel d σ ρ μ (j + 1))
  set L₀ := agrsLevel d σ ρ μ j
  set L₁ := agrsLevel d σ ρ μ (j + 1)
  have hL_diff : L₁ - L₀ = agrsSurvival d σ ρ μ (j + 1) / refMass d σ ρ j := by
    change (L₀ + agrsSurvival d σ ρ μ (j + 1) / refMass d σ ρ j) - L₀ = _; ring
  have hL_lt : L₀ < L₁ := agrsLevel_strictMono hd hσ hρ μ (Nat.lt_succ_self j)
  have hH₁_sub : H₁ ⊆ H₀ := fun x hx => le_trans hL_lt.le hx
  have hH₀_meas : MeasurableSet H₀ :=
    (isClosed_le continuous_const (by unfold densityRatio normSq; fun_prop)).measurableSet
  have hH₁_meas : MeasurableSet H₁ :=
    (isClosed_le continuous_const (by unfold densityRatio normSq; fun_prop)).measurableSet
  -- Integrability of densityRatio on P
  have hr_int : Integrable (densityRatio σ ρ μ) P := by
    have hfin : (∫⁻ x, ENNReal.ofReal (densityRatio σ ρ μ x) ∂P) < ∞ := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
        ← targetMeasure_eq_withDensity_proposalMeasure d hσ hρ μ]
      exact measure_lt_top _ _
    refine ⟨(by unfold densityRatio normSq; fun_prop : Continuous (densityRatio σ ρ μ)).aestronglyMeasurable, ?_⟩
    have hnn : ∀ x, ‖densityRatio σ ρ μ x‖ₑ = ENNReal.ofReal (densityRatio σ ρ μ x) := fun x =>
      Real.enorm_eq_ofReal (densityRatio_pos hσ hρ μ x).le
    simpa [HasFiniteIntegral, hnn] using hfin
  have hQ_int : ∀ S : Set (Fin d → ℝ), MeasurableSet S →
      (Q S).toReal = ∫ x in S, densityRatio σ ρ μ x ∂P := by
    intro S hS
    dsimp only [Q, P]
    rw [targetMeasure_eq_withDensity_proposalMeasure d hσ hρ μ, withDensity_apply _ hS,
      ← ofReal_integral_eq_lintegral_ofReal hr_int.integrableOn
        (ae_of_all _ fun x => (densityRatio_pos hσ hρ μ x).le),
      ENNReal.toReal_ofReal (setIntegral_nonneg hS fun x _ => (densityRatio_pos hσ hρ μ x).le)]
  -- alphaDensity ≤ densityRatio everywhere, hence integrable on P
  have hα_le_r : ∀ x, alphaDensity d σ ρ μ j x ≤ densityRatio σ ρ μ x := by
    intro x
    unfold alphaDensity
    split_ifs with h
    · exact le_trans (min_le_left _ _) (by linarith [agrsLevel_nonneg hd hσ hρ μ j])
    · exact (densityRatio_pos hσ hρ μ x).le
  have hα_meas : Measurable (alphaDensity d σ ρ μ j) := by
    unfold alphaDensity
    refine Measurable.ite hH₀_meas ?_ measurable_const
    exact ((by unfold densityRatio normSq; fun_prop : Measurable (densityRatio σ ρ μ)).sub measurable_const).min
      measurable_const
  have hα_int : Integrable (alphaDensity d σ ρ μ j) P :=
    hr_int.mono' hα_meas.aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (alphaDensity_nonneg hd hσ hρ μ j x)]
        exact hα_le_r x)
  rw [← ofReal_integral_eq_lintegral_ofReal hα_int.integrableOn
        (ae_of_all _ fun x => alphaDensity_nonneg hd hσ hρ μ j x),
    ENNReal.toReal_ofReal (setIntegral_nonneg hA fun x _ => alphaDensity_nonneg hd hσ hρ μ j x)]
  -- Split A into (H₀ \ H₁) ∩ A, H₁ ∩ A, and A \ H₀ (where alphaDensity = 0)
  have hA_eq : ∫ x in A, alphaDensity d σ ρ μ j x ∂P =
      ∫ x in H₀ ∩ A, alphaDensity d σ ρ μ j x ∂P := by
    rw [← integral_indicator hA, ← integral_indicator (hH₀_meas.inter hA)]
    congr 1; ext x
    by_cases hxA : x ∈ A
    · by_cases hx0 : x ∈ H₀
      · simp [hxA, hx0]
      · simp only [mem_inter_iff, hx0, hxA, and_true, not_false_eq_true,
          indicator_of_mem, indicator_of_notMem]
        have hnot0 : ¬(agrsLevel d σ ρ μ j ≤ densityRatio σ ρ μ x) := hx0
        unfold alphaDensity; simp only [hnot0, ↓reduceIte]
    · simp [hxA]
  have hsplit : H₀ ∩ A = ((H₀ \ H₁) ∩ A) ∪ (H₁ ∩ A) := by
    ext x; simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
    constructor
    · rintro ⟨h0, hA'⟩
      by_cases h1 : x ∈ H₁
      · exact Or.inr ⟨h1, hA'⟩
      · exact Or.inl ⟨⟨h0, h1⟩, hA'⟩
    · rintro (⟨⟨h0, _⟩, hA'⟩ | ⟨h1, hA'⟩)
      · exact ⟨h0, hA'⟩
      · exact ⟨hH₁_sub h1, hA'⟩
  have hdisj : Disjoint ((H₀ \ H₁) ∩ A) (H₁ ∩ A) :=
    Set.disjoint_left.mpr fun _ h1 h2 => h1.1.2 h2.1
  conv_lhs => rw [hA_eq, hsplit, setIntegral_union hdisj (hH₁_meas.inter hA) hα_int.integrableOn hα_int.integrableOn]
  -- Evaluate each piece
  have hp1 : ∫ x in (H₀ \ H₁) ∩ A, alphaDensity d σ ρ μ j x ∂P =
      ∫ x in (H₀ \ H₁) ∩ A, (densityRatio σ ρ μ x - L₀) ∂P := by
    refine setIntegral_congr_fun ((hH₀_meas.diff hH₁_meas).inter hA) fun x hx => ?_
    have hx0 : agrsLevel d σ ρ μ j ≤ densityRatio σ ρ μ x := hx.1.1
    unfold alphaDensity
    simp only [hx0, ↓reduceIte]
    rw [← hL_diff]
    have hlt : densityRatio σ ρ μ x < L₁ := not_le.mp hx.1.2
    exact min_eq_left (by linarith)
  have hp2 : ∫ x in H₁ ∩ A, alphaDensity d σ ρ μ j x ∂P =
      ∫ _x in H₁ ∩ A, (L₁ - L₀) ∂P := by
    refine setIntegral_congr_fun (hH₁_meas.inter hA) fun x hx => ?_
    have hx0 : agrsLevel d σ ρ μ j ≤ densityRatio σ ρ μ x := hH₁_sub hx.1
    unfold alphaDensity
    simp only [hx0, ↓reduceIte]
    rw [← hL_diff]
    have hge : L₁ ≤ densityRatio σ ρ μ x := hx.1
    exact min_eq_right (by linarith)
  change (∫ x in (H₀ \ H₁) ∩ A, alphaDensity d σ ρ μ j x ∂P) +
      (∫ x in H₁ ∩ A, alphaDensity d σ ρ μ j x ∂P) =
      ((Q (H₀ ∩ A)).toReal - L₀ * (P (H₀ ∩ A)).toReal) -
      ((Q (H₁ ∩ A)).toReal - L₁ * (P (H₁ ∩ A)).toReal)
  rw [hp1, hp2, integral_sub hr_int.integrableOn (integrableOn_const (measure_ne_top _ _)),
    setIntegral_const, setIntegral_const, Measure.real, Measure.real, smul_eq_mul, smul_eq_mul,
    hQ_int (H₀ ∩ A) (hH₀_meas.inter hA), hQ_int (H₁ ∩ A) (hH₁_meas.inter hA)]
  have hQ_split : ∫ x in H₀ ∩ A, densityRatio σ ρ μ x ∂P =
      (∫ x in (H₀ \ H₁) ∩ A, densityRatio σ ρ μ x ∂P) + (∫ x in H₁ ∩ A, densityRatio σ ρ μ x ∂P) := by
    rw [hsplit, setIntegral_union hdisj (hH₁_meas.inter hA) hr_int.integrableOn hr_int.integrableOn]
  have hP_split : (P (H₀ ∩ A)).toReal = (P ((H₀ \ H₁) ∩ A)).toReal + (P (H₁ ∩ A)).toReal := by
    rw [hsplit, measure_union hdisj (hH₁_meas.inter hA),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  rw [hQ_split, hP_split]; ring

lemma agrsLaw_isProb {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) {B : ℕ → Set (Fin d → ℝ)} (hB : IsCoveringEqualMass d σ ρ μ B) :
    IsProbabilityMeasure (agrsLaw d σ ρ B) := by
  have hstep_prob : ∀ j : ℕ,
      IsProbabilityMeasure ((cond (proposalMeasure d σ ρ) (B (j + 1))).prod
        (volume.restrict (Icc (0 : ℝ) 1))) := by
    intro j
    have hpos : proposalMeasure d σ ρ (B (j + 1)) ≠ 0 := by
      intro h0
      have h1 := (hB j).2.1
      rw [h0, ENNReal.toReal_zero] at h1
      linarith [(refSeq_strict_mono hd hσ hρ j).2.2.2.1]
    have : IsProbabilityMeasure (cond (proposalMeasure d σ ρ) (B (j + 1))) :=
      cond_isProbabilityMeasure hpos
    have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
    infer_instance
  unfold agrsLaw
  infer_instance

/-- Exact per-step joint probability of `(K = j + 1, X_K ∈ A)` and survival `P[K ≥ j + 1] = S_{j+1}^μ`. -/
theorem agrsLaw_exact_layer {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) {B : ℕ → Set (Fin d → ℝ)} (hB : IsCoveringEqualMass d σ ρ μ B) :
    (∀ j : ℕ, agrsLaw d σ ρ B { ω | ((j + 1 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ B ω } =
      ENNReal.ofReal (agrsSurvival d σ ρ μ (j + 1))) ∧
    (∀ (j : ℕ) (A : Set (Fin d → ℝ)), MeasurableSet A →
      agrsLaw d σ ρ B { ω | stopTime d σ ρ μ B ω = ((j + 1 : ℕ) : ℕ∞) ∧
          outputX d σ ρ μ B ω ∈ A } =
        ∫⁻ x in A, ENNReal.ofReal (alphaDensity d σ ρ μ j x) ∂(proposalMeasure d σ ρ)) := by
  let ν : ℕ → Measure ((Fin d → ℝ) × ℝ) := fun j =>
    (cond (proposalMeasure d σ ρ) (B (j + 1))).prod (volume.restrict (Icc (0 : ℝ) 1))
  have hν_prob : ∀ j : ℕ, IsProbabilityMeasure (ν j) := fun j => by
    have hpos : proposalMeasure d σ ρ (B (j + 1)) ≠ 0 := by
      intro h0
      have h1 := (hB j).2.1
      rw [h0, ENNReal.toReal_zero] at h1
      linarith [(refSeq_strict_mono hd hσ hρ j).2.2.2.1]
    have : IsProbabilityMeasure (cond (proposalMeasure d σ ρ) (B (j + 1))) :=
      cond_isProbabilityMeasure hpos
    have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
    dsimp only [ν]; infer_instance
  let acc : ℕ → Set ((Fin d → ℝ) × ℝ) := fun j =>
    { p | p.2 ≤ acceptProb d σ ρ μ B (j + 1) p.1 }
  let rej : ℕ → Set ((Fin d → ℝ) × ℝ) := fun j =>
    { p | acceptProb d σ ρ μ B (j + 1) p.1 < p.2 }
  let accA : ℕ → Set (Fin d → ℝ) → Set ((Fin d → ℝ) × ℝ) := fun j A =>
    { p | p.1 ∈ A ∧ p.2 ≤ acceptProb d σ ρ μ B (j + 1) p.1 }
  have hacc_meas : ∀ j, MeasurableSet (acc j) := fun j =>
    measurableSet_le measurable_snd ((measurable_acceptProb σ ρ μ B j).comp measurable_fst)
  have hrej_meas : ∀ j, MeasurableSet (rej j) := fun j =>
    measurableSet_lt ((measurable_acceptProb σ ρ μ B j).comp measurable_fst) measurable_snd
  have haccA_meas : ∀ j {A}, MeasurableSet A → MeasurableSet (accA j A) := fun j _ hA =>
    (hA.preimage measurable_fst).inter (hacc_meas j)
  -- Step evaluation of ν j (accA j A) via Measure.prod_apply
  have hν_accA : ∀ (j : ℕ) {A : Set (Fin d → ℝ)}, MeasurableSet A →
      ENNReal.ofReal (agrsSurvival d σ ρ μ (j + 1)) * ν j (accA j A) =
        ∫⁻ x in A, ENNReal.ofReal (alphaDensity d σ ρ μ j x) ∂(proposalMeasure d σ ρ) := by
    intro j A hA
    have hS : 0 < agrsSurvival d σ ρ μ (j + 1) := agrsSurvival_pos hd hσ hρ μ j
    have hw : 0 < refMass d σ ρ j := (refSeq_strict_mono hd hσ hρ j).2.2.2.1
    have hP_B : proposalMeasure d σ ρ (B (j + 1)) = ENNReal.ofReal (refMass d σ ρ j) := by
      rw [← (hB j).2.1, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hprod : ν j (accA j A) =
        ∫⁻ x, (volume.restrict (Icc (0 : ℝ) 1)) (Prod.mk x ⁻¹' accA j A)
          ∂(cond (proposalMeasure d σ ρ) (B (j + 1))) := by
      dsimp only [ν]
      exact Measure.prod_apply (haccA_meas j hA)
    have hinner : ∀ x : Fin d → ℝ,
        (volume.restrict (Icc (0 : ℝ) 1)) (Prod.mk x ⁻¹' accA j A) =
          A.indicator (fun y => ENNReal.ofReal (acceptProb d σ ρ μ B (j + 1) y)) x := by
      intro x
      by_cases hxA : x ∈ A
      · rw [indicator_of_mem hxA]
        have hpre : Prod.mk x ⁻¹' accA j A = Iic (acceptProb d σ ρ μ B (j + 1) x) := by
          ext u; simp [accA, hxA]
        have hmem := acceptProb_mem_Icc σ ρ μ B j x
        rw [hpre, Measure.restrict_apply measurableSet_Iic,
          show Iic (acceptProb d σ ρ μ B (j + 1) x) ∩ Icc (0 : ℝ) 1 =
            Icc 0 (acceptProb d σ ρ μ B (j + 1) x) by
            ext u; simp only [mem_inter_iff, mem_Iic, mem_Icc]
            exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, le_trans h2 hmem.2⟩⟩,
          Real.volume_Icc, sub_zero]
      · rw [indicator_of_notMem hxA]
        have hpre : Prod.mk x ⁻¹' accA j A = ∅ := by ext u; simp [accA, hxA]
        rw [hpre, measure_empty]
    rw [hprod]
    simp_rw [hinner]
    -- Evaluate lintegral against (P(B_{j+1}))⁻¹ • P.restrict (B_{j+1})
    have hcond_eq : ProbabilityTheory.cond (proposalMeasure d σ ρ) (B (j + 1)) =
        (ENNReal.ofReal (refMass d σ ρ j))⁻¹ • (proposalMeasure d σ ρ).restrict (B (j + 1)) := by
      rw [ProbabilityTheory.cond, hP_B]
    rw [hcond_eq, lintegral_smul_measure, smul_eq_mul,
      ← mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hw).ne')),
      ← lintegral_indicator (hB j).1]
    have hrew : ∀ x : Fin d → ℝ,
        (B (j + 1)).indicator (fun y =>
          ENNReal.ofReal (agrsSurvival d σ ρ μ (j + 1)) * (ENNReal.ofReal (refMass d σ ρ j))⁻¹ *
            A.indicator (fun z => ENNReal.ofReal (acceptProb d σ ρ μ B (j + 1) z)) y) x =
        A.indicator (fun y => ENNReal.ofReal (alphaDensity d σ ρ μ j y)) x := by
      intro x
      have hdiv_eq : ENNReal.ofReal (agrsSurvival d σ ρ μ (j + 1)) * (ENNReal.ofReal (refMass d σ ρ j))⁻¹ =
          ENNReal.ofReal (agrsSurvival d σ ρ μ (j + 1) / refMass d σ ρ j) := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul hS.le, ENNReal.ofReal_inv_of_pos hw]
      by_cases hxA : x ∈ A
      · rw [indicator_of_mem hxA]
        by_cases hxB : x ∈ B (j + 1)
        · rw [indicator_of_mem hxB, indicator_of_mem hxA, hdiv_eq,
            ← ENNReal.ofReal_mul (div_nonneg hS.le hw.le), ← alphaDensity_eq_acceptProb hd hσ hρ μ hB j x,
            indicator_of_mem hxB]
        · rw [indicator_of_notMem hxB, ← alphaDensity_eq_acceptProb hd hσ hρ μ hB j x,
            indicator_of_notMem hxB, mul_zero, ENNReal.ofReal_zero]
      · rw [indicator_of_notMem hxA]
        by_cases hxB : x ∈ B (j + 1)
        · rw [indicator_of_mem hxB, indicator_of_notMem hxA, mul_zero]
        · rw [indicator_of_notMem hxB]
    simp_rw [hrew]
    exact lintegral_indicator hA _
  -- Specialize hν_accA to A = univ to get S_{j+1} * ν j (rej j) = S_{j+2}
  have hν_rej : ∀ j : ℕ,
      ENNReal.ofReal (agrsSurvival d σ ρ μ (j + 1)) * ν j (rej j) =
        ENNReal.ofReal (agrsSurvival d σ ρ μ (j + 2)) := by
    intro j
    have hacc_eq : acc j = accA j Set.univ := by ext p; simp [acc, accA]
    have hacc_val := hν_accA j MeasurableSet.univ
    rw [← hacc_eq] at hacc_val
    have hlin := lintegral_alphaDensity_eq hd hσ hρ μ j MeasurableSet.univ
    simp only [inter_univ] at hlin
    have hlin_eq : (∫⁻ x in Set.univ, ENNReal.ofReal (alphaDensity d σ ρ μ j x) ∂(proposalMeasure d σ ρ)) =
        ENNReal.ofReal (agrsSurvival d σ ρ μ (j + 1) - agrsSurvival d σ ρ μ (j + 2)) := by
      have hfin : (∫⁻ x in Set.univ, ENNReal.ofReal (alphaDensity d σ ρ μ j x) ∂(proposalMeasure d σ ρ)) ≠ ∞ := by
        rw [← hacc_val]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      rw [← ENNReal.ofReal_toReal hfin, hlin]
      rfl
    rw [hlin_eq] at hacc_val
    have hcompl : ν j (acc j) + ν j (rej j) = 1 := by
      have hunion : acc j ∪ rej j = Set.univ := by
        ext p; simp only [acc, rej, mem_union, Set.mem_ofPred_eq, mem_univ, iff_true]
        exact le_or_gt _ _
      have hdisj : Disjoint (acc j) (rej j) :=
        Set.disjoint_left.mpr fun p h1 h2 => by
          simp only [acc, rej, Set.mem_ofPred_eq] at h1 h2
          exact not_lt_of_ge h1 h2
      rw [← measure_union hdisj (hrej_meas j), hunion, measure_univ]
    have hsum : ENNReal.ofReal (agrsSurvival d σ ρ μ (j + 1)) * ν j (acc j) +
        ENNReal.ofReal (agrsSurvival d σ ρ μ (j + 1)) * ν j (rej j) =
        ENNReal.ofReal (agrsSurvival d σ ρ μ (j + 1)) := by
      rw [← mul_add, hcompl, mul_one]
    have hsub_nn : 0 ≤ agrsSurvival d σ ρ μ (j + 1) - agrsSurvival d σ ρ μ (j + 2) := by
      have := ENNReal.toReal_nonneg (a := ∫⁻ x in Set.univ, ENNReal.ofReal (alphaDensity d σ ρ μ j x) ∂(proposalMeasure d σ ρ))
      rw [hlin] at this
      exact this
    have hsplit_S : ENNReal.ofReal (agrsSurvival d σ ρ μ (j + 1)) =
        ENNReal.ofReal (agrsSurvival d σ ρ μ (j + 1) - agrsSurvival d σ ρ μ (j + 2)) +
        ENNReal.ofReal (agrsSurvival d σ ρ μ (j + 2)) := by
      rw [← ENNReal.ofReal_add hsub_nn (agrsSurvival_pos hd hσ hρ μ (j + 1)).le]
      congr 1; ring
    rw [hacc_val] at hsum
    conv_rhs at hsum => rw [hsplit_S]
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hsum
  -- Induction: ∏ i ∈ range j, ν i (rej i) = ENNReal.ofReal (S_{j+1}^μ)
  have hprod_rej : ∀ j : ℕ, ∏ i ∈ Finset.range j, ν i (rej i) =
      ENNReal.ofReal (agrsSurvival d σ ρ μ (j + 1)) := by
    intro j
    induction j with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty, agrsSurvival, agrsLevel, survivalAt,
        superlevelSet_zero d hσ hρ μ, measure_univ, ENNReal.toReal_one, zero_mul, sub_zero,
        ENNReal.ofReal_one]
    | succ j ih =>
      rw [Finset.prod_range_succ, ih, hν_rej j]
  -- Exact cylinder identities for stopTime
  have hge_set : ∀ j : ℕ, { ω | ((j + 1 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ B ω } =
      ((Finset.range j : Finset ℕ) : Set ℕ).pi rej := by
    intro j
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, stopTime]
    constructor
    · intro h i hi
      by_contra hnot
      have hacc_i : (ω i).2 ≤ acceptProb d σ ρ μ B (i + 1) (ω i).1 := not_lt.mp hnot
      have hle : sInf { k : ℕ∞ | ∃ m : ℕ, k = ((m + 1 : ℕ) : ℕ∞) ∧
          (ω m).2 ≤ acceptProb d σ ρ μ B (m + 1) (ω m).1 } ≤ ((i + 1 : ℕ) : ℕ∞) :=
        sInf_le ⟨i, rfl, hacc_i⟩
      have hlt : ((i + 1 : ℕ) : ℕ∞) < ((j + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.succ_lt_succ hi
      exact not_lt_of_ge (le_trans h hle) hlt
    · intro h
      refine le_sInf fun k hk => ?_
      rcases hk with ⟨m, rfl, hm⟩
      have hge_m : j ≤ m := by
        by_contra hlt
        exact not_lt_of_ge hm (h m (not_le.mp hlt))
      exact_mod_cast Nat.succ_le_succ hge_m
  have heq_set : ∀ (j : ℕ) (A : Set (Fin d → ℝ)),
      { ω | stopTime d σ ρ μ B ω = ((j + 1 : ℕ) : ℕ∞) ∧ outputX d σ ρ μ B ω ∈ A } =
      ((Finset.range (j + 1) : Finset ℕ) : Set ℕ).pi (fun i => if i = j then accA j A else rej i) := by
    intro j A
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    constructor
    · rintro ⟨hstop, hout⟩ i hi
      have hge_j : ((j + 1 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ B ω := hstop.ge
      by_cases hij : i = j
      · subst hij
        change ω i ∈ if i = i then accA i A else rej i
        simp only [↓reduceIte]
        have hout_eq : outputX d σ ρ μ B ω = (ω i).1 := by
          unfold outputX; rw [hstop]
        rw [hout_eq] at hout
        have hmem_acc : (ω i).2 ≤ acceptProb d σ ρ μ B (i + 1) (ω i).1 := by
          by_contra hnot
          have hrej_all : ∀ m < i + 1, ω m ∈ rej m := fun m hm => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
            · have hmem : ω ∈ (↑(Finset.range i) : Set ℕ).pi rej := by
                rw [← hge_set i]; exact hge_j
              exact hmem m (Finset.mem_range.mpr hlt)
            · exact not_le.mp hnot
          have hge_next : ω ∈ { ω | ((i + 2 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ B ω } := by
            rw [hge_set (i + 1)]; exact fun m hm => hrej_all m (Finset.mem_range.mp hm)
          change ((i + 2 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ B ω at hge_next
          rw [hstop] at hge_next
          have : i + 2 ≤ i + 1 := Nat.cast_le.mp hge_next
          omega
        exact ⟨hout, hmem_acc⟩
      · change ω i ∈ if i = j then accA j A else rej i
        simp only [hij, ↓reduceIte]
        have hlt : i < j := by omega
        have hmem : ω ∈ (↑(Finset.range j) : Set ℕ).pi rej := by
          rw [← hge_set j]; exact hge_j
        exact hmem i (Finset.mem_range.mpr hlt)
    · intro h
      have hacc_j : ω j ∈ accA j A := by simpa using h j (Nat.lt_succ_self j)
      have hge_j : ((j + 1 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ B ω := by
        change ω ∈ { ω | ((j + 1 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ B ω }
        rw [hge_set j]
        intro i hi
        have hlt : i < j := Finset.mem_range.mp hi
        simpa [hlt.ne] using h i (Nat.lt_succ_of_lt hlt)
      have hle_j : stopTime d σ ρ μ B ω ≤ ((j + 1 : ℕ) : ℕ∞) :=
        sInf_le ⟨j, rfl, hacc_j.2⟩
      have hstop : stopTime d σ ρ μ B ω = ((j + 1 : ℕ) : ℕ∞) := le_antisymm hle_j hge_j
      refine ⟨hstop, ?_⟩
      unfold outputX; rw [hstop]; exact hacc_j.1
  constructor
  · intro j
    rw [hge_set j]
    change Measure.infinitePi ν (((Finset.range j : Finset ℕ) : Set ℕ).pi rej) = _
    rw [Measure.infinitePi_pi ν (fun i _ => hrej_meas i), hprod_rej j]
  · intro j A hA
    rw [heq_set j A]
    change Measure.infinitePi ν (((Finset.range (j + 1) : Finset ℕ) : Set ℕ).pi _) = _
    rw [Measure.infinitePi_pi ν (fun i _ => by split_ifs; exact haccA_meas j hA; exact hrej_meas i),
      Finset.prod_range_succ]
    simp only [↓reduceIte]
    have hcongr : ∏ i ∈ Finset.range j, ν i (if i = j then accA j A else rej i) =
        ∏ i ∈ Finset.range j, ν i (rej i) :=
      Finset.prod_congr rfl fun i hi => by simp only [(Finset.mem_range.mp hi).ne, ↓reduceIte]
    rw [hcongr, hprod_rej j, hν_accA j hA]

/-- **Theorem 1(5):** Exact almost-sure termination, survival identity, and exact sampling `X_K ~ Q_μ`. -/
theorem theorem_1_part5 {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) {B : ℕ → Set (Fin d → ℝ)} (hB : IsCoveringEqualMass d σ ρ μ B) :
    agrsLaw d σ ρ B { ω | stopTime d σ ρ μ B ω < ⊤ } = 1 ∧
    (∀ j : ℕ, (agrsLaw d σ ρ B
      { ω | ((j + 1 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ B ω }).toReal =
      agrsSurvival d σ ρ μ (j + 1)) ∧
    (∀ A : Set (Fin d → ℝ), MeasurableSet A →
      agrsLaw d σ ρ B { ω | outputX d σ ρ μ B ω ∈ A } = targetMeasure d μ ρ A) := by
  have : IsProbabilityMeasure (agrsLaw d σ ρ B) := agrsLaw_isProb hd hσ hρ μ hB
  have hlayer := agrsLaw_exact_layer hd hσ hρ μ hB
  -- Exponential decay of S_{n+1}^μ ≤ r_μ^* w_n → 0
  have hS_le_w : ∀ n : ℕ, agrsSurvival d σ ρ μ (n + 1) ≤ densityPeak d σ ρ μ * refMass d σ ρ n := by
    intro n
    have hlc := layerCake_superlevel hd hσ hρ μ (agrsLevel_nonneg hd hσ hρ μ n) (agrsLevel_lt_peak hd hσ hρ μ n)
    set u := (proposalMeasure d σ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ n))).toReal
    have hu_le_w : u ≤ refMass d σ ρ n := by
      cases n with
      | zero =>
        dsimp only [u]
        rw [agrsLevel, superlevelSet_zero d hσ hρ μ, refMass_zero d hσ hρ, measure_univ, ENNReal.toReal_one]
      | succ m =>
        have hμ_lt : normSq μ < normSq (fun i : Fin d => |μ i| + 1) := by
          unfold normSq
          refine Finset.sum_lt_sum (fun i _ => by nlinarith [sq_abs (μ i), abs_nonneg (μ i)])
            ⟨⟨0, hd⟩, Finset.mem_univ _, by nlinarith [sq_abs (μ ⟨0, hd⟩), abs_nonneg (μ ⟨0, hd⟩)]⟩
        exact (theorem_1_part2 hd hσ hρ).2 (m + 1) μ μ (fun i => |μ i| + 1) (by omega) hμ_lt |>.2.2.2.2.2
    have hS_le_Q : agrsSurvival d σ ρ μ (n + 1) ≤
        (targetMeasure d μ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ n))).toReal := by
      unfold agrsSurvival survivalAt
      have hnn := mul_nonneg (agrsLevel_nonneg hd hσ hρ μ n)
        (ENNReal.toReal_nonneg (a := proposalMeasure d σ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ n))))
      linarith
    have hQ_le : (targetMeasure d μ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ n))).toReal ≤
        densityPeak d σ ρ μ * u := by
      rw [hlc.2.1]
      have hle : ∫ s in Ioo (0 : ℝ) u, rearrangement d σ ρ μ s ≤
          ∫ _s in Ioo (0 : ℝ) u, densityPeak d σ ρ μ :=
        setIntegral_mono_on
          ((integrableOn_rearrangement hd hσ hρ μ).mono_set (Ioo_subset_Ioo_right hlc.1.2))
          (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
          measurableSet_Ioo fun s hs =>
            (rearrangement_mem_Ioo hd hσ hρ μ ⟨hs.1, lt_of_lt_of_le hs.2 hlc.1.2⟩).2.le
      rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hlc.1.1.le, smul_eq_mul, mul_comm] at hle
      exact hle
    exact le_trans (le_trans hS_le_Q hQ_le)
      (mul_le_mul_of_nonneg_left hu_le_w (densityPeak_pos d hσ hρ μ).le)
  have hS_tendsto0 : Tendsto (fun n : ℕ => agrsSurvival d σ ρ μ (n + 1)) atTop (nhds 0) := by
    have hshift : Tendsto (fun j : ℕ => agrsSurvival d σ ρ μ (j + 2)) atTop (nhds 0) := by
      refine squeeze_zero
        (g := fun j : ℕ => densityPeak d σ ρ μ * (ballConst d * Real.exp (-gammaRate d * (j : ℝ))))
        (fun j => (agrsSurvival_pos hd hσ hρ μ (j + 1)).le) (fun j => ?_) ?_
      · exact le_trans (hS_le_w (j + 1))
          (mul_le_mul_of_nonneg_left (lt_trans (refMass_exp_bound hd hσ hρ j).1 (refMass_exp_bound hd hσ hρ j).2).le
            (densityPeak_pos d hσ hρ μ).le)
      · have hexp0 : Tendsto (fun j : ℕ => Real.exp (-gammaRate d * (j : ℝ))) atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp
            (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (gammaRate_pos hd)) tendsto_natCast_atTop_atTop)
        simpa [mul_assoc] using hexp0.const_mul (densityPeak d σ ρ μ * ballConst d)
    exact (tendsto_add_atTop_iff_nat 1).mp hshift
  -- 1. P[K < ⊤] = 1
  have hterm : agrsLaw d σ ρ B { ω | stopTime d σ ρ μ B ω < ⊤ } = 1 := by
    have htop_eq : { ω | stopTime d σ ρ μ B ω = ⊤ } =
        ⋂ n : ℕ, { ω | ((n + 1 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ B ω } := by
      ext ω
      simp only [Set.mem_ofPred_eq, mem_iInter]
      constructor
      · intro h n; rw [h]; exact le_top
      · intro h
        by_contra hne
        obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
        have hle := h k
        rw [← hk] at hle
        have : k + 1 ≤ k := Nat.cast_le.mp hle
        omega
    have hanti : Antitone fun n : ℕ => { ω | ((n + 1 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ B ω } := by
      intro m n hmn ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact le_trans (Nat.cast_le.mpr (Nat.succ_le_succ hmn)) hω
    have hmeas_ge : ∀ n : ℕ, MeasurableSet { ω | ((n + 1 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ B ω } := by
      intro n
      have heq : { ω | ((n + 1 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ B ω } =
          ((Finset.range n : Finset ℕ) : Set ℕ).pi
            (fun j => { p : (Fin d → ℝ) × ℝ | acceptProb d σ ρ μ B (j + 1) p.1 < p.2 }) := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, stopTime]
        constructor
        · intro h i hi
          by_contra hnot
          have hle : sInf { k : ℕ∞ | ∃ m : ℕ, k = ((m + 1 : ℕ) : ℕ∞) ∧
              (ω m).2 ≤ acceptProb d σ ρ μ B (m + 1) (ω m).1 } ≤ ((i + 1 : ℕ) : ℕ∞) :=
            sInf_le ⟨i, rfl, not_lt.mp hnot⟩
          have hlt : ((i + 1 : ℕ) : ℕ∞) < ((n + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.succ_lt_succ hi
          exact not_lt_of_ge (le_trans h hle) hlt
        · intro h
          refine le_sInf fun k hk => ?_
          rcases hk with ⟨m, rfl, hm⟩
          have hge_m : n ≤ m := by by_contra hlt; exact not_lt_of_ge hm (h m (not_le.mp hlt))
          exact_mod_cast Nat.succ_le_succ hge_m
      rw [heq]
      exact MeasurableSet.pi (Finset.countable_toSet _) fun j _ =>
        measurableSet_lt ((measurable_acceptProb σ ρ μ B j).comp measurable_fst) measurable_snd
    have ht_top := tendsto_measure_iInter_atTop (fun n => (hmeas_ge n).nullMeasurableSet) hanti
      ⟨0, measure_ne_top (agrsLaw d σ ρ B) _⟩
    rw [← htop_eq] at ht_top
    have ht_zero : Tendsto (fun n : ℕ => agrsLaw d σ ρ B { ω | ((n + 1 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ B ω })
        atTop (nhds 0) := by
      simp_rw [hlayer.1]
      have h := (ENNReal.continuous_ofReal.tendsto 0).comp hS_tendsto0
      rw [ENNReal.ofReal_zero] at h
      exact h
    have htop0 : agrsLaw d σ ρ B { ω | stopTime d σ ρ μ B ω = ⊤ } = 0 :=
      tendsto_nhds_unique ht_top ht_zero
    have hcompl : { ω | stopTime d σ ρ μ B ω < ⊤ } = ({ ω | stopTime d σ ρ μ B ω = ⊤ })ᶜ := by
      ext ω; simp [lt_top_iff_ne_top]
    rw [hcompl, prob_compl_eq_one_sub (by rw [htop_eq]; exact MeasurableSet.iInter hmeas_ge),
      htop0, tsub_zero]
  -- 2. Survival identity
  have hsurv : ∀ j : ℕ, (agrsLaw d σ ρ B { ω | ((j + 1 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ B ω }).toReal =
      agrsSurvival d σ ρ μ (j + 1) := by
    intro j
    rw [hlayer.1 j, ENNReal.toReal_ofReal (agrsSurvival_pos hd hσ hρ μ j).le]
  -- 3. Exact sampling: P[X_K ∈ A] = Q_μ(A)
  have hdist : ∀ A : Set (Fin d → ℝ), MeasurableSet A →
      agrsLaw d σ ρ B { ω | outputX d σ ρ μ B ω ∈ A } = targetMeasure d μ ρ A := by
    intro A hA
    -- Countable disjoint union over j : ℕ of {K = j + 1, X_K ∈ A} equals {K < ⊤, X_K ∈ A}
    have hdisj : Pairwise fun i j : ℕ =>
        Disjoint { ω | stopTime d σ ρ μ B ω = ((i + 1 : ℕ) : ℕ∞) ∧ outputX d σ ρ μ B ω ∈ A }
          { ω | stopTime d σ ρ μ B ω = ((j + 1 : ℕ) : ℕ∞) ∧ outputX d σ ρ μ B ω ∈ A } := by
      intro i j hij
      refine Set.disjoint_left.mpr fun ω h1 h2 => hij ?_
      have heq : ((i + 1 : ℕ) : ℕ∞) = ((j + 1 : ℕ) : ℕ∞) := h1.1.symm.trans h2.1
      have : i + 1 = j + 1 := by exact_mod_cast heq
      omega
    have hmeas_j : ∀ j : ℕ, MeasurableSet
        { ω | stopTime d σ ρ μ B ω = ((j + 1 : ℕ) : ℕ∞) ∧ outputX d σ ρ μ B ω ∈ A } := by
      intro j
      have heq : { ω | stopTime d σ ρ μ B ω = ((j + 1 : ℕ) : ℕ∞) ∧ outputX d σ ρ μ B ω ∈ A } =
          ((Finset.range (j + 1) : Finset ℕ) : Set ℕ).pi
            (fun i => if i = j then { p : (Fin d → ℝ) × ℝ | p.1 ∈ A ∧ p.2 ≤ acceptProb d σ ρ μ B (j + 1) p.1 }
              else { p : (Fin d → ℝ) × ℝ | acceptProb d σ ρ μ B (i + 1) p.1 < p.2 }) := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
        constructor
        · rintro ⟨hstop, hout⟩ i hi
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte]
            have hout_eq : outputX d σ ρ μ B ω = (ω i).1 := by unfold outputX; rw [hstop]
            rw [hout_eq] at hout
            have hacc : (ω i).2 ≤ acceptProb d σ ρ μ B (i + 1) (ω i).1 := by
              by_contra hnot
              have hge_next : ((i + 2 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ B ω := by
                refine le_sInf fun k hk => ?_
                rcases hk with ⟨m, rfl, hm⟩
                by_contra hlt
                have hm_le : m ≤ i := by
                  have : ¬(i + 2 ≤ m + 1) := by intro hle; exact hlt (by exact_mod_cast hle)
                  omega
                rcases lt_or_eq_of_le hm_le with hmlt | rfl
                · have hle : stopTime d σ ρ μ B ω ≤ ((m + 1 : ℕ) : ℕ∞) :=
                    sInf_le ⟨m, rfl, hm⟩
                  rw [hstop] at hle
                  have : i + 1 ≤ m + 1 := Nat.cast_le.mp hle
                  omega
                · exact hnot hm
              rw [hstop] at hge_next
              have : i + 2 ≤ i + 1 := Nat.cast_le.mp hge_next
              omega
            exact ⟨hout, hacc⟩
          · simp only [hij, ↓reduceIte]
            by_contra hnot
            have hle : stopTime d σ ρ μ B ω ≤ ((i + 1 : ℕ) : ℕ∞) :=
              sInf_le ⟨i, rfl, not_lt.mp hnot⟩
            rw [hstop] at hle
            have : j + 1 ≤ i + 1 := Nat.cast_le.mp hle
            omega
        · intro h
          have hj : (ω j).1 ∈ A ∧ (ω j).2 ≤ acceptProb d σ ρ μ B (j + 1) (ω j).1 := by
            simpa using h j (Nat.lt_succ_self j)
          have hle : stopTime d σ ρ μ B ω ≤ ((j + 1 : ℕ) : ℕ∞) :=
            sInf_le ⟨j, rfl, hj.2⟩
          have hge : ((j + 1 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ B ω := by
            refine le_sInf fun k hk => ?_
            rcases hk with ⟨m, rfl, hm⟩
            by_contra hlt
            have hm_lt : m < j := by
              have : ¬(j + 1 ≤ m + 1) := by intro hle'; exact hlt (by exact_mod_cast hle')
              omega
            have hrej : acceptProb d σ ρ μ B (m + 1) (ω m).1 < (ω m).2 := by
              simpa [hm_lt.ne] using h m (Nat.lt_succ_of_lt hm_lt)
            exact not_lt_of_ge hm hrej
          have hstop : stopTime d σ ρ μ B ω = ((j + 1 : ℕ) : ℕ∞) := le_antisymm hle hge
          refine ⟨hstop, ?_⟩
          unfold outputX; rw [hstop]; exact hj.1
      rw [heq]
      exact MeasurableSet.pi (Finset.countable_toSet _) fun i _ => by
        split_ifs
        · exact (hA.preimage measurable_fst).inter
            (measurableSet_le measurable_snd ((measurable_acceptProb σ ρ μ B j).comp measurable_fst))
        · exact measurableSet_lt ((measurable_acceptProb σ ρ μ B i).comp measurable_fst) measurable_snd
    have hunion_ae : ({ ω | outputX d σ ρ μ B ω ∈ A } : Set _) =ᵐ[agrsLaw d σ ρ B]
        ⋃ j : ℕ, { ω | stopTime d σ ρ μ B ω = ((j + 1 : ℕ) : ℕ∞) ∧ outputX d σ ρ μ B ω ∈ A } := by
      have hae_fin : ∀ᵐ ω ∂(agrsLaw d σ ρ B), stopTime d σ ρ μ B ω < ⊤ := by
        rw [ae_iff]
        have hcomp : { ω | ¬stopTime d σ ρ μ B ω < ⊤ } = ({ ω | stopTime d σ ρ μ B ω < ⊤ })ᶜ := rfl
        have hmeas_lt : MeasurableSet { ω | stopTime d σ ρ μ B ω < ⊤ } := by
          have htop_eq : { ω | stopTime d σ ρ μ B ω = ⊤ } =
              ⋂ n : ℕ, { ω | ((n + 1 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ B ω } := by
            ext ω; simp only [Set.mem_ofPred_eq, mem_iInter]
            constructor
            · intro h n; rw [h]; exact le_top
            · intro h; by_contra hne
              obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
              have := h k; rw [← hk] at this
              have : k + 1 ≤ k := Nat.cast_le.mp this
              omega
          have hmeas_ge : ∀ n : ℕ, MeasurableSet { ω | ((n + 1 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ B ω } := by
            intro n
            have heq : { ω | ((n + 1 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ B ω } =
                ((Finset.range n : Finset ℕ) : Set ℕ).pi
                  (fun j => { p : (Fin d → ℝ) × ℝ | acceptProb d σ ρ μ B (j + 1) p.1 < p.2 }) := by
              ext ω; simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, stopTime]
              constructor
              · intro h i hi
                by_contra hnot
                have hle : sInf { k : ℕ∞ | ∃ m : ℕ, k = ((m + 1 : ℕ) : ℕ∞) ∧
                    (ω m).2 ≤ acceptProb d σ ρ μ B (m + 1) (ω m).1 } ≤ ((i + 1 : ℕ) : ℕ∞) :=
                  sInf_le ⟨i, rfl, not_lt.mp hnot⟩
                have hlt : ((i + 1 : ℕ) : ℕ∞) < ((n + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.succ_lt_succ hi
                exact not_lt_of_ge (le_trans h hle) hlt
              · intro h
                refine le_sInf fun k ⟨m, hk, hm⟩ => ?_
                rw [hk]; by_contra hlt
                have hmlt : m < n := by
                  have : ¬(n + 1 ≤ m + 1) := fun hle => hlt (by exact_mod_cast hle)
                  omega
                exact not_lt_of_ge hm (h m hmlt)
            rw [heq]
            exact MeasurableSet.pi (Finset.countable_toSet _) fun j _ =>
              measurableSet_lt ((measurable_acceptProb σ ρ μ B j).comp measurable_fst) measurable_snd
          have hcompl_lt : { ω | stopTime d σ ρ μ B ω < ⊤ } = ({ ω | stopTime d σ ρ μ B ω = ⊤ })ᶜ := by
            ext ω; simp [lt_top_iff_ne_top]
          rw [hcompl_lt, htop_eq]
          exact (MeasurableSet.iInter hmeas_ge).compl
        rw [hcomp, prob_compl_eq_one_sub hmeas_lt, hterm, tsub_self]
      filter_upwards [hae_fin] with ω hlt
      simp only [eq_iff_iff, Set.mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hout
        obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
        cases k with
        | zero =>
          exfalso
          have hge1 : ((1 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ B ω :=
            le_sInf fun m ⟨j, hm, _⟩ => by rw [hm]; exact_mod_cast Nat.succ_pos j
          rw [← hk] at hge1; norm_cast at hge1
        | succ j => exact ⟨j, hk.symm, hout⟩
      · rintro ⟨_, _, hout⟩; exact hout
    -- Compute the sum of partial layers via telescoping lintegral_alphaDensity_eq
    have htele : ∀ n : ℕ,
        (∑ j ∈ Finset.range n,
          (∫⁻ x in A, ENNReal.ofReal (alphaDensity d σ ρ μ j x) ∂(proposalMeasure d σ ρ)).toReal) =
        (targetMeasure d μ ρ A).toReal -
          ((targetMeasure d μ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ n) ∩ A)).toReal -
            agrsLevel d σ ρ μ n *
              (proposalMeasure d σ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ n) ∩ A)).toReal) := by
      intro n
      induction n with
      | zero =>
        simp [agrsLevel, superlevelSet_zero d hσ hρ μ]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, lintegral_alphaDensity_eq hd hσ hρ μ n hA]
        ring
    have hrem_tendsto0 : Tendsto (fun n : ℕ =>
        (targetMeasure d μ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ n) ∩ A)).toReal -
          agrsLevel d σ ρ μ n *
            (proposalMeasure d σ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ n) ∩ A)).toReal)
        atTop (nhds 0) := by
      refine squeeze_zero (fun n => ?_) (fun n => ?_) hS_tendsto0
      · -- 0 ≤ Q(H_n ∩ A) - L_n P(H_n ∩ A) since r_μ ≥ L_n on H_n
        have hH_meas : MeasurableSet (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ n)) :=
          (isClosed_le continuous_const (by unfold densityRatio normSq; fun_prop)).measurableSet
        have hQ_ge : ENNReal.ofReal (agrsLevel d σ ρ μ n) *
            proposalMeasure d σ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ n) ∩ A) ≤
            targetMeasure d μ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ n) ∩ A) := by
          rw [targetMeasure_eq_withDensity_proposalMeasure d hσ hρ μ,
            withDensity_apply _ (hH_meas.inter hA), ← setLIntegral_const]
          exact lintegral_mono_ae
            (ae_restrict_of_forall_mem (hH_meas.inter hA) fun x hx =>
              ENNReal.ofReal_le_ofReal hx.1)
        have hr := ENNReal.toReal_mono (measure_ne_top _ _) hQ_ge
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (agrsLevel_nonneg hd hσ hρ μ n)] at hr
        linarith
      · -- Q(H_n ∩ A) - L_n P(H_n ∩ A) ≤ Q(H_n) - L_n P(H_n) = S_{n+1}
        have hH_meas : MeasurableSet (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ n)) :=
          (isClosed_le continuous_const (by unfold densityRatio normSq; fun_prop)).measurableSet
        have hcompl_nn : 0 ≤ (targetMeasure d μ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ n) ∩ Aᶜ)).toReal -
            agrsLevel d σ ρ μ n *
              (proposalMeasure d σ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ n) ∩ Aᶜ)).toReal := by
          have hQ_ge : ENNReal.ofReal (agrsLevel d σ ρ μ n) *
              proposalMeasure d σ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ n) ∩ Aᶜ) ≤
              targetMeasure d μ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ n) ∩ Aᶜ) := by
            rw [targetMeasure_eq_withDensity_proposalMeasure d hσ hρ μ,
              withDensity_apply _ (hH_meas.inter hA.compl), ← setLIntegral_const]
            exact lintegral_mono_ae
              (ae_restrict_of_forall_mem (hH_meas.inter hA.compl) fun x hx =>
                ENNReal.ofReal_le_ofReal hx.1)
          have hr := ENNReal.toReal_mono (measure_ne_top _ _) hQ_ge
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (agrsLevel_nonneg hd hσ hρ μ n)] at hr
          linarith
        have hpart : ∀ M : Measure (Fin d → ℝ), IsFiniteMeasure M →
            (M (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ n))).toReal =
              (M (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ n) ∩ A)).toReal +
              (M (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ n) ∩ Aᶜ)).toReal := fun M _ => by
          rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
            ← measure_union (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2) (hH_meas.inter hA.compl),
            ← inter_union_distrib_left, union_compl_self, inter_univ]
        simp only [agrsSurvival, survivalAt]
        rw [hpart (targetMeasure d μ ρ) inferInstance, hpart (proposalMeasure d σ ρ) inferInstance]
        linarith
    have ht_sum : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
        (∫⁻ x in A, ENNReal.ofReal (alphaDensity d σ ρ μ j x) ∂(proposalMeasure d σ ρ)).toReal)
        atTop (nhds (targetMeasure d μ ρ A).toReal) := by
      simp_rw [htele]
      simpa using tendsto_const_nhds.sub hrem_tendsto0
    have htsum_enn : (∑' j : ℕ, ∫⁻ x in A, ENNReal.ofReal (alphaDensity d σ ρ μ j x) ∂(proposalMeasure d σ ρ)) =
        targetMeasure d μ ρ A := by
      have hpart_enn : ∀ n : ℕ,
          ∑ j ∈ Finset.range n, ∫⁻ x in A, ENNReal.ofReal (alphaDensity d σ ρ μ j x) ∂(proposalMeasure d σ ρ) =
          ENNReal.ofReal (∑ j ∈ Finset.range n,
            (∫⁻ x in A, ENNReal.ofReal (alphaDensity d σ ρ μ j x) ∂(proposalMeasure d σ ρ)).toReal) := by
        intro n
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hfin : (∫⁻ x in A, ENNReal.ofReal (alphaDensity d σ ρ μ j x) ∂(proposalMeasure d σ ρ)) ≠ ∞ := by
          rw [← hlayer.2 j A hA]; exact measure_ne_top _ _
        exact (ENNReal.ofReal_toReal hfin).symm
      have ht_enn : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
          ∫⁻ x in A, ENNReal.ofReal (alphaDensity d σ ρ μ j x) ∂(proposalMeasure d σ ρ))
          atTop (nhds (targetMeasure d μ ρ A)) := by
        simp_rw [hpart_enn]
        have h := (ENNReal.continuous_ofReal.tendsto _).comp ht_sum
        rwa [ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
      exact tendsto_nhds_unique (ENNReal.tendsto_nat_tsum _) ht_enn
    rw [measure_congr hunion_ae, measure_iUnion hdisj hmeas_j]
    simp_rw [hlayer.2 _ A hA]
    exact htsum_enn
  exact ⟨hterm, hsurv, hdist⟩

/-! ### Exact Expected Runtime Series and PMF Formula -/

lemma pmfK_eq_sub_survival {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) {B : ℕ → Set (Fin d → ℝ)} (hB : IsCoveringEqualMass d σ ρ μ B) (j : ℕ) :
    pmfK d σ ρ μ B (j + 1) = agrsSurvival d σ ρ μ (j + 1) - agrsSurvival d σ ρ μ (j + 2) := by
  have hlayer := agrsLaw_exact_layer hd hσ hρ μ hB
  unfold pmfK
  have hset : { ω | stopTime d σ ρ μ B ω = ((j + 1 : ℕ) : ℕ∞) } =
      { ω | stopTime d σ ρ μ B ω = ((j + 1 : ℕ) : ℕ∞) ∧ outputX d σ ρ μ B ω ∈ Set.univ } := by
    ext ω; simp
  rw [hset, hlayer.2 j Set.univ MeasurableSet.univ, lintegral_alphaDensity_eq hd hσ hρ μ j MeasurableSet.univ]
  simp only [inter_univ]
  rfl

lemma pmfK_pos {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) {B : ℕ → Set (Fin d → ℝ)} (hB : IsCoveringEqualMass d σ ρ μ B) (j : ℕ) :
    0 < pmfK d σ ρ μ B (j + 1) := by
  have hlayer := agrsLaw_exact_layer hd hσ hρ μ hB
  unfold pmfK
  have hset : { ω | stopTime d σ ρ μ B ω = ((j + 1 : ℕ) : ℕ∞) } =
      { ω | stopTime d σ ρ μ B ω = ((j + 1 : ℕ) : ℕ∞) ∧ outputX d σ ρ μ B ω ∈ Set.univ } := by
    ext ω; simp
  rw [hset, hlayer.2 j Set.univ MeasurableSet.univ]
  set H₁ := superlevelSet d σ ρ μ (agrsLevel d σ ρ μ (j + 1))
  have hH₁_meas : MeasurableSet H₁ :=
    (isClosed_le continuous_const (by unfold densityRatio normSq; fun_prop)).measurableSet
  have hS_pos : 0 < agrsSurvival d σ ρ μ (j + 1) := agrsSurvival_pos hd hσ hρ μ j
  have hw_pos : 0 < refMass d σ ρ j := (refSeq_strict_mono hd hσ hρ j).2.2.2.1
  have hP_H₁_pos : 0 < (proposalMeasure d σ ρ H₁).toReal := by
    have hμ_lt : normSq μ < normSq (fun i : Fin d => |μ i| + 1) := by
      unfold normSq
      refine Finset.sum_lt_sum (fun i _ => by nlinarith [sq_abs (μ i), abs_nonneg (μ i)])
        ⟨⟨0, hd⟩, Finset.mem_univ _, by nlinarith [sq_abs (μ ⟨0, hd⟩), abs_nonneg (μ ⟨0, hd⟩)]⟩
    have h2 := (theorem_1_part2 hd hσ hρ).2 (j + 1) μ μ (fun i => |μ i| + 1) (by omega) hμ_lt
    exact lt_trans h2.2.2.2.1 h2.2.2.2.2.1
  have hge : ENNReal.ofReal (agrsSurvival d σ ρ μ (j + 1) / refMass d σ ρ j) *
      proposalMeasure d σ ρ H₁ ≤
      ∫⁻ x in Set.univ, ENNReal.ofReal (alphaDensity d σ ρ μ j x) ∂(proposalMeasure d σ ρ) := by
    rw [← setLIntegral_const]
    refine le_trans (lintegral_mono_ae ?_) (lintegral_mono_set (subset_univ H₁))
    refine ae_restrict_of_forall_mem hH₁_meas fun x hx => ENNReal.ofReal_le_ofReal ?_
    unfold alphaDensity
    have hL_lt := agrsLevel_strictMono hd hσ hρ μ (Nat.lt_succ_self j)
    have hx0 : agrsLevel d σ ρ μ j ≤ densityRatio σ ρ μ x := le_trans hL_lt.le hx
    simp only [hx0, ↓reduceIte]
    have hdiff : agrsLevel d σ ρ μ (j + 1) - agrsLevel d σ ρ μ j =
        agrsSurvival d σ ρ μ (j + 1) / refMass d σ ρ j := by
      change (agrsLevel d σ ρ μ j + agrsSurvival d σ ρ μ (j + 1) / refMass d σ ρ j) - _ = _; ring
    have hx1 : agrsLevel d σ ρ μ (j + 1) ≤ densityRatio σ ρ μ x := hx
    exact le_min (by linarith) le_rfl
  have hfin : (∫⁻ x in Set.univ, ENNReal.ofReal (alphaDensity d σ ρ μ j x) ∂(proposalMeasure d σ ρ)) ≠ ∞ := by
    rw [← hlayer.2 j Set.univ MeasurableSet.univ]
    have : IsProbabilityMeasure (agrsLaw d σ ρ B) := agrsLaw_isProb hd hσ hρ μ hB
    exact measure_ne_top _ _
  have hr := ENNReal.toReal_mono hfin hge
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg hS_pos.le hw_pos.le)] at hr
  exact lt_of_lt_of_le (mul_pos (div_pos hS_pos hw_pos) hP_H₁_pos) hr

lemma expectedRuntime_eq_tsum_survival {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) {B : ℕ → Set (Fin d → ℝ)} (hB : IsCoveringEqualMass d σ ρ μ B) :
    Summable (fun j : ℕ => agrsSurvival d σ ρ μ (j + 1)) ∧
    expectedRuntime d σ ρ μ B = ∑' j : ℕ, agrsSurvival d σ ρ μ (j + 1) := by
  have : IsProbabilityMeasure (agrsLaw d σ ρ B) := agrsLaw_isProb hd hσ hρ μ hB
  have hlayer := agrsLaw_exact_layer hd hσ hρ μ hB
  have hpart5 := theorem_1_part5 hd hσ hρ μ hB
  -- Summability of S_{j+1}^μ via exponential bound S_{j+2} ≤ r_μ^* M_d e^{-γ_d j}
  have hS_summ : Summable (fun j : ℕ => agrsSurvival d σ ρ μ (j + 1)) := by
    rw [← summable_nat_add_iff 1]
    have hexp : Summable fun j : ℕ => (densityPeak d σ ρ μ * ballConst d) * (Real.exp (-gammaRate d)) ^ j :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (gammaRate_pos hd)))).mul_left _
    refine Summable.of_nonneg_of_le (fun j => (agrsSurvival_pos hd hσ hρ μ (j + 1)).le) (fun j => ?_) hexp
    have hlc := layerCake_superlevel hd hσ hρ μ (agrsLevel_nonneg hd hσ hρ μ (j + 1)) (agrsLevel_lt_peak hd hσ hρ μ (j + 1))
    set u := (proposalMeasure d σ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ (j + 1)))).toReal
    have hμ_lt : normSq μ < normSq (fun i : Fin d => |μ i| + 1) := by
      unfold normSq
      refine Finset.sum_lt_sum (fun i _ => by nlinarith [sq_abs (μ i), abs_nonneg (μ i)])
        ⟨⟨0, hd⟩, Finset.mem_univ _, by nlinarith [sq_abs (μ ⟨0, hd⟩), abs_nonneg (μ ⟨0, hd⟩)]⟩
    have hu_le_w : u ≤ refMass d σ ρ (j + 1) :=
      (theorem_1_part2 hd hσ hρ).2 (j + 1) μ μ (fun i => |μ i| + 1) (by omega) hμ_lt |>.2.2.2.2.2
    have hS_le_Q : agrsSurvival d σ ρ μ (j + 2) ≤
        (targetMeasure d μ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ (j + 1)))).toReal := by
      unfold agrsSurvival survivalAt
      have hnn := mul_nonneg (agrsLevel_nonneg hd hσ hρ μ (j + 1))
        (ENNReal.toReal_nonneg (a := proposalMeasure d σ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ (j + 1)))))
      linarith
    have hQ_le : (targetMeasure d μ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ (j + 1)))).toReal ≤
        densityPeak d σ ρ μ * u := by
      rw [hlc.2.1]
      have hle := setIntegral_mono_on
        ((integrableOn_rearrangement hd hσ hρ μ).mono_set (Ioo_subset_Ioo_right hlc.1.2))
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
        measurableSet_Ioo fun s hs =>
          (rearrangement_mem_Ioo hd hσ hρ μ ⟨hs.1, lt_of_lt_of_le hs.2 hlc.1.2⟩).2.le
      rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hlc.1.1.le, smul_eq_mul, mul_comm] at hle
      exact hle
    have hw_bd := lt_trans (refMass_exp_bound hd hσ hρ j).1 (refMass_exp_bound hd hσ hρ j).2
    rw [← Real.exp_nat_mul, show (j : ℝ) * -gammaRate d = -gammaRate d * (j : ℝ) by ring]
    have := mul_le_mul_of_nonneg_left (le_trans hu_le_w hw_bd.le) (densityPeak_pos d hσ hρ μ).le
    linarith
  refine ⟨hS_summ, ?_⟩
  -- Express (stopTime ω).toNat = ∑' j : ℕ, 1_{K ≥ j + 1}(ω) a.e. (since K < ⊤ a.e.)
  let E : ℕ → Set (ℕ → (Fin d → ℝ) × ℝ) := fun j => { ω | ((j + 1 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ B ω }
  have hE_meas : ∀ j : ℕ, MeasurableSet (E j) := by
    intro j
    have heq : E j = ((Finset.range j : Finset ℕ) : Set ℕ).pi
        (fun i => { p : (Fin d → ℝ) × ℝ | acceptProb d σ ρ μ B (i + 1) p.1 < p.2 }) := by
      ext ω; simp only [E, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, stopTime]
      constructor
      · intro h i hi
        by_contra hnot
        have hle : sInf { k : ℕ∞ | ∃ m : ℕ, k = ((m + 1 : ℕ) : ℕ∞) ∧
            (ω m).2 ≤ acceptProb d σ ρ μ B (m + 1) (ω m).1 } ≤ ((i + 1 : ℕ) : ℕ∞) :=
          sInf_le ⟨i, rfl, not_lt.mp hnot⟩
        have hlt : ((i + 1 : ℕ) : ℕ∞) < ((j + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.succ_lt_succ hi
        exact not_lt_of_ge (le_trans h hle) hlt
      · intro h
        refine le_sInf fun k ⟨m, hk, hm⟩ => ?_
        rw [hk]; by_contra hlt
        have hmlt : m < j := by
          have : ¬(j + 1 ≤ m + 1) := fun hle => hlt (by exact_mod_cast hle)
          omega
        exact not_lt_of_ge hm (h m hmlt)
    rw [heq]
    exact MeasurableSet.pi (Finset.countable_toSet _) fun i _ =>
      measurableSet_lt ((measurable_acceptProb σ ρ μ B i).comp measurable_fst) measurable_snd
  have hae_fin : ∀ᵐ ω ∂(agrsLaw d σ ρ B), stopTime d σ ρ μ B ω < ⊤ := by
    rw [ae_iff]
    have hcomp : { ω | ¬stopTime d σ ρ μ B ω < ⊤ } = ({ ω | stopTime d σ ρ μ B ω < ⊤ })ᶜ := rfl
    have hmeas_top : MeasurableSet { ω | stopTime d σ ρ μ B ω = ⊤ } := by
      have heq : { ω | stopTime d σ ρ μ B ω = ⊤ } = ⋂ j : ℕ, E j := by
        ext ω; simp only [E, Set.mem_ofPred_eq, mem_iInter]
        constructor
        · intro h j; rw [h]; exact le_top
        · intro h; by_contra hne
          obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
          have := h k; rw [← hk] at this
          have : k + 1 ≤ k := Nat.cast_le.mp this
          omega
      rw [heq]; exact MeasurableSet.iInter hE_meas
    have hmeas_lt : MeasurableSet { ω | stopTime d σ ρ μ B ω < ⊤ } := by
      have heq : { ω | stopTime d σ ρ μ B ω < ⊤ } = ({ ω | stopTime d σ ρ μ B ω = ⊤ })ᶜ := by
        ext ω; simp [lt_top_iff_ne_top]
      rw [heq]; exact hmeas_top.compl
    rw [hcomp, prob_compl_eq_one_sub hmeas_lt, hpart5.1, tsub_self]
  have hpt_ae : (fun ω => ((stopTime d σ ρ μ B ω).toNat : ℝ)) =ᵐ[agrsLaw d σ ρ B]
      fun ω => ∑' j : ℕ, (E j).indicator (fun _ => (1 : ℝ)) ω := by
    filter_upwards [hae_fin] with ω hlt
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
    have htoNat : (stopTime d σ ρ μ B ω).toNat = k := by rw [← hk]; rfl
    rw [htoNat]
    have hfin : (∑' j : ℕ, (E j).indicator (fun _ => (1 : ℝ)) ω) =
        ∑ j ∈ Finset.range k, (E j).indicator (fun _ => (1 : ℝ)) ω := by
      refine tsum_eq_sum fun j hj => ?_
      rw [Finset.mem_range, not_lt] at hj
      have hnot : ω ∉ E j := by
        simp only [E, Set.mem_ofPred_eq, ← hk]
        exact not_le.mpr (Nat.cast_lt.mpr (Nat.lt_succ_of_le hj))
      exact indicator_of_notMem hnot _
    rw [hfin]
    have h1 : ∀ j ∈ Finset.range k, (E j).indicator (fun _ => (1 : ℝ)) ω = 1 := fun j hj => by
      have hmem : ω ∈ E j := by
        simp only [E, Set.mem_ofPred_eq, ← hk]
        exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
      exact indicator_of_mem hmem _
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  unfold expectedRuntime
  rw [integral_congr_ae hpt_ae]
  have hint_j : ∀ j : ℕ, Integrable ((E j).indicator (fun _ => (1 : ℝ))) (agrsLaw d σ ρ B) := fun j =>
    (integrable_const (1 : ℝ)).indicator (hE_meas j)
  have hnorm_eq : ∀ j : ℕ, ∫ ω, ‖(E j).indicator (fun _ => (1 : ℝ)) ω‖ ∂(agrsLaw d σ ρ B) =
      agrsSurvival d σ ρ μ (j + 1) := by
    intro j
    have hrew : (fun ω => ‖(E j).indicator (fun _ => (1 : ℝ)) ω‖) = (E j).indicator (fun _ => (1 : ℝ)) := by
      ext ω; by_cases h : ω ∈ E j <;> simp [h]
    rw [hrew, integral_indicator_const _ (hE_meas j), Measure.real, smul_eq_mul, mul_one]
    exact hpart5.2.1 j
  have hnorm_summ : Summable fun j : ℕ =>
      ∫ ω, ‖(E j).indicator (fun _ => (1 : ℝ)) ω‖ ∂(agrsLaw d σ ρ B) := by
    simpa only [hnorm_eq] using hS_summ
  rw [← integral_tsum_of_summable_integral_norm hint_j hnorm_summ]
  congr 1; ext j
  rw [integral_indicator_const _ (hE_meas j), Measure.real, smul_eq_mul, mul_one]
  exact hpart5.2.1 j

/-! ### Theorem 2(2): Global Affine Runtime Upper Bound -/

/-- Universal survival-logarithm integral estimate (Eq. 2.6): `-∑_{j=0}^{N-1} p_{j+1} ln S_{j+1} ≤ 1`. -/
lemma neg_sum_pmf_mul_log_survival_le_one {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) {B : ℕ → Set (Fin d → ℝ)} (hB : IsCoveringEqualMass d σ ρ μ B) (N : ℕ) :
    ∑ j ∈ Finset.range N, pmfK d σ ρ μ B (j + 1) * (-Real.log (agrsSurvival d σ ρ μ (j + 1))) ≤ 1 := by
  have hterm : ∀ j : ℕ,
      pmfK d σ ρ μ B (j + 1) * (-Real.log (agrsSurvival d σ ρ μ (j + 1))) ≤
        ∫ s in (agrsSurvival d σ ρ μ (j + 2))..(agrsSurvival d σ ρ μ (j + 1)), (-Real.log s) := by
    intro j
    set a := agrsSurvival d σ ρ μ (j + 2)
    set b := agrsSurvival d σ ρ μ (j + 1)
    have ha : 0 < a := agrsSurvival_pos hd hσ hρ μ (j + 1)
    have hp : 0 < pmfK d σ ρ μ B (j + 1) := pmfK_pos hd hσ hρ μ hB j
    have hpmf : pmfK d σ ρ μ B (j + 1) = b - a := pmfK_eq_sub_survival hd hσ hρ μ hB j
    have hab : a ≤ b := by linarith
    have hcont : ContinuousOn (fun s => -Real.log s) (Icc a b) :=
      (Real.continuousOn_log.mono fun s hs => (lt_of_lt_of_le ha hs.1).ne').neg
    have hconst : (b - a) * (-Real.log b) = ∫ _s in a..b, (-Real.log b) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hpmf, hconst]
    exact intervalIntegral.integral_mono_on hab (continuous_const.intervalIntegrable a b)
      (hcont.intervalIntegrable_of_Icc hab) fun s hs =>
        neg_le_neg (Real.log_le_log (lt_of_lt_of_le ha hs.1) hs.2)
  have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.range N) => hterm j
  -- Evaluate telescoping integral ∑_{j=0}^{N-1} ∫_{S_{j+2}}^{S_{j+1}} (-ln s) ds = ∫_{S_{N+1}}^1 (-ln s) ds ≤ 1
  have hint_eval : ∀ a b : ℝ, 0 < a → a ≤ b →
      ∫ s in a..b, (-Real.log s) = (b - b * Real.log b) - (a - a * Real.log a) := by
    intro a b ha hab
    have hderiv : ∀ s ∈ uIcc a b, HasDerivAt (fun t => t - t * Real.log t) (-Real.log s) s := by
      intro s hs
      rw [uIcc_of_le hab] at hs
      have hspos : 0 < s := lt_of_lt_of_le ha hs.1
      have h1 := (hasDerivAt_id s).mul (Real.hasDerivAt_log hspos.ne')
      have h2 := (hasDerivAt_id s).sub h1
      have hfun : (id - id * Real.log) = fun t : ℝ => t - t * Real.log t := by ext t; simp
      have hval : (1 : ℝ) - (1 * Real.log s + id s * s⁻¹) = -Real.log s := by
        simp only [id_eq]; field_simp [hspos.ne']; ring
      rw [hfun, hval] at h2
      exact h2
    have hcont : ContinuousOn (fun s => -Real.log s) (Icc a b) :=
      (Real.continuousOn_log.mono fun s hs => (lt_of_lt_of_le ha hs.1).ne').neg
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hab)
  have htele : ∑ j ∈ Finset.range N,
      ∫ s in (agrsSurvival d σ ρ μ (j + 2))..(agrsSurvival d σ ρ μ (j + 1)), (-Real.log s) =
      1 - (agrsSurvival d σ ρ μ (N + 1) -
        agrsSurvival d σ ρ μ (N + 1) * Real.log (agrsSurvival d σ ρ μ (N + 1))) := by
    have h1 : ∀ j : ℕ,
        ∫ s in (agrsSurvival d σ ρ μ (j + 2))..(agrsSurvival d σ ρ μ (j + 1)), (-Real.log s) =
        (agrsSurvival d σ ρ μ (j + 1) -
          agrsSurvival d σ ρ μ (j + 1) * Real.log (agrsSurvival d σ ρ μ (j + 1))) -
        (agrsSurvival d σ ρ μ (j + 2) -
          agrsSurvival d σ ρ μ (j + 2) * Real.log (agrsSurvival d σ ρ μ (j + 2))) := by
      intro j
      have hp := pmfK_pos hd hσ hρ μ hB j
      have hpmf := pmfK_eq_sub_survival hd hσ hρ μ hB j
      exact hint_eval _ _ (agrsSurvival_pos hd hσ hρ μ (j + 1)) (by linarith)
    simp_rw [h1]
    clear hsum_le
    induction N with
    | zero =>
      simp [agrsSurvival, agrsLevel, survivalAt, superlevelSet_zero d hσ hρ μ, measure_univ]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]; ring
  rw [htele] at hsum_le
  have hSn_pos : 0 < agrsSurvival d σ ρ μ (N + 1) := agrsSurvival_pos hd hσ hρ μ N
  have hSn_le1 : agrsSurvival d σ ρ μ (N + 1) ≤ 1 := agrsSurvival_le_one hd hσ hρ μ N
  have hlog_np : Real.log (agrsSurvival d σ ρ μ (N + 1)) ≤ 0 := Real.log_nonpos hSn_pos.le hSn_le1
  have hnn : 0 ≤ agrsSurvival d σ ρ μ (N + 1) -
      agrsSurvival d σ ρ μ (N + 1) * Real.log (agrsSurvival d σ ρ μ (N + 1)) := by
    nlinarith
  linarith

lemma mul_log_ge_neg_exp_neg_one {s : ℝ} (hs : 0 < s) : -Real.exp (-1) ≤ s * Real.log s := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-1)) hs)
  rw [Real.log_div (Real.exp_pos _).ne' hs.ne', Real.log_exp] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hs.le
  have h3 : s * (Real.exp (-1) / s - 1) = Real.exp (-1) - s := by field_simp [hs.ne']
  linarith

/-- **Theorem 2(2):** Global affine runtime upper bound in all `d ≥ 1`, `d = 1` specialization,
uniform `D₀` multiple, and fixed-scale multiple. -/
theorem theorem_2_part2 {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    (∀ (μ : Fin d → ℝ) (B : ℕ → Set (Fin d → ℝ)), IsCoveringEqualMass d σ ρ μ B →
      expectedRuntime d σ ρ μ B ≤
        (1 / gammaRate d) * klGauss d σ ρ μ + 3 +
          (1 + Real.exp (-1) + max (Real.log (ballConst d)) 0) / gammaRate d) ∧
    (∀ (μ : Fin 1 → ℝ) (B : ℕ → Set (Fin 1 → ℝ)), IsCoveringEqualMass 1 σ ρ μ B →
      expectedRuntime 1 σ ρ μ B ≤
        (2 / Real.log 3) * klGauss 1 σ ρ μ + 3 + 2 * (1 + Real.exp (-1)) / Real.log 3) ∧
    (∀ D₀ : ℝ, 0 < D₀ → ∃ C : ℝ, 0 < C ∧
      ∀ (σ' ρ' : ℝ), 0 < σ' → 0 < ρ' → ∀ (μ : Fin 1 → ℝ) (B : ℕ → Set (Fin 1 → ℝ)),
        IsCoveringEqualMass 1 σ' ρ' μ B → D₀ ≤ klGauss 1 σ' ρ' μ →
        expectedRuntime 1 σ' ρ' μ B ≤ C * klGauss 1 σ' ρ' μ) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (μ : Fin 1 → ℝ) (B : ℕ → Set (Fin 1 → ℝ)),
      IsCoveringEqualMass 1 σ ρ μ B →
      expectedRuntime 1 σ ρ μ B ≤ C * klGauss 1 σ ρ μ) := by
  -- Prove the general d-dimensional global affine bound as a reusable helper
  have hgen : ∀ (d' : ℕ) (hd' : 1 ≤ d') (σ' ρ' : ℝ) (hσ' : 0 < σ') (hρ' : 0 < ρ')
      (μ : Fin d' → ℝ) (B : ℕ → Set (Fin d' → ℝ)), IsCoveringEqualMass d' σ' ρ' μ B →
      expectedRuntime d' σ' ρ' μ B ≤
        (1 / gammaRate d') * klGauss d' σ' ρ' μ + 3 +
          (1 + Real.exp (-1) + max (Real.log (ballConst d')) 0) / gammaRate d' := by
    intro d' hd' σ' ρ' hσ' hρ' μ B hB
    set P := proposalMeasure d' σ' ρ'
    set Q := targetMeasure d' μ ρ'
    -- KL = ∫ r_μ ln r_μ dP = ∫ (∑_{j=0}^{N-1} α_j) ln r_μ dP + ∫ (r_μ - ∑_{j=0}^{N-1} α_j) ln r_μ dP
    -- Note ∑_{j=0}^{N-1} α_j(x) = min(r_μ(x), L_N^μ) for every x!
    have hsum_alpha : ∀ (N : ℕ) (x : Fin d' → ℝ),
        ∑ j ∈ Finset.range N, alphaDensity d' σ' ρ' μ j x =
          min (densityRatio σ' ρ' μ x) (agrsLevel d' σ' ρ' μ N) := by
      intro N x
      induction N with
      | zero => simp [agrsLevel, (densityRatio_pos hσ' hρ' μ x).le]
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        unfold alphaDensity
        have hdiff : agrsLevel d' σ' ρ' μ (N + 1) - agrsLevel d' σ' ρ' μ N =
            agrsSurvival d' σ' ρ' μ (N + 1) / refMass d' σ' ρ' N := by
          change (agrsLevel d' σ' ρ' μ N + agrsSurvival d' σ' ρ' μ (N + 1) / refMass d' σ' ρ' N) - _ = _; ring
        rw [← hdiff]
        by_cases h0 : agrsLevel d' σ' ρ' μ N ≤ densityRatio σ' ρ' μ x
        · simp only [h0, ↓reduceIte]
          rw [min_eq_right h0]
          by_cases h1 : agrsLevel d' σ' ρ' μ (N + 1) ≤ densityRatio σ' ρ' μ x
          · rw [min_eq_right (by linarith), min_eq_right h1]; ring
          · rw [min_eq_left (by linarith), min_eq_left (le_of_not_ge h1)]; ring
        · simp only [h0, ↓reduceIte]
          rw [add_zero, min_eq_left (le_of_not_ge h0),
            min_eq_left (le_trans (le_of_not_ge h0) (agrsLevel_strictMono hd' hσ' hρ' μ (Nat.lt_succ_self N)).le)]
    -- Integrability of r_μ * ln r_μ under P
    have hrlog_int : Integrable (fun x => densityRatio σ' ρ' μ x * Real.log (densityRatio σ' ρ' μ x)) P := by
      have hkl_int : Integrable (fun x => Real.log (densityRatio σ' ρ' μ x)) Q :=
        integrable_log_densityRatio d' hσ' hρ' μ
      have hwd : Q = P.withDensity (fun x => ENNReal.ofReal (densityRatio σ' ρ' μ x)) :=
        targetMeasure_eq_withDensity_proposalMeasure d' hσ' hρ' μ
      rw [hwd] at hkl_int
      have h1 := (integrable_withDensity_iff_integrable_smul₀'
        ((densityRatio_measurable σ' ρ' μ).ennreal_ofReal.aemeasurable)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hkl_int
      refine h1.congr (ae_of_all _ fun x => ?_)
      simp [ENNReal.toReal_ofReal (densityRatio_pos hσ' hρ' μ x).le]
    have hkl_eq_P : klGauss d' σ' ρ' μ =
        ∫ x, densityRatio σ' ρ' μ x * Real.log (densityRatio σ' ρ' μ x) ∂P := by
      unfold klGauss
      rw [targetMeasure_eq_withDensity_proposalMeasure d' hσ' hρ' μ,
        integral_withDensity_eq_integral_toReal_smul
          ((densityRatio_measurable σ' ρ' μ).ennreal_ofReal)
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [ENNReal.toReal_ofReal (densityRatio_pos hσ' hρ' μ x).le]
    -- For every N ≥ 3, bound D_KL ≥ -e^{-1} + ∑_{j=2}^{N-1} ∫ α_j ln r_μ dP
    have hfinite_bound : ∀ N : ℕ, 3 ≤ N →
        gammaRate d' * (∑ j ∈ Finset.Ico 2 N, pmfK d' σ' ρ' μ B (j + 1) * ((j - 2 : ℕ) : ℝ)) ≤
          klGauss d' σ' ρ' μ + 1 + Real.exp (-1) + max (Real.log (ballConst d')) 0 := by
      intro N hN
      have hα_int_j : ∀ j : ℕ, Integrable (fun x => alphaDensity d' σ' ρ' μ j x *
          Real.log (densityRatio σ' ρ' μ x)) P := by
        intro j
        refine hrlog_int.mono ?_ (ae_of_all _ fun x => ?_)
        · have hm1 : Measurable (alphaDensity d' σ' ρ' μ j) := by
            unfold alphaDensity
            exact Measurable.ite
              (isClosed_le continuous_const (by unfold densityRatio normSq; fun_prop)).measurableSet
              (((by unfold densityRatio normSq; fun_prop : Measurable (densityRatio σ' ρ' μ)).sub
                measurable_const).min measurable_const) measurable_const
          exact (hm1.mul ((by unfold densityRatio normSq; fun_prop : Measurable (densityRatio σ' ρ' μ)).log)).aestronglyMeasurable
        · simp only [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (alphaDensity_nonneg hd' hσ' hρ' μ j x),
            abs_of_pos (densityRatio_pos hσ' hρ' μ x)]
          have hle : alphaDensity d' σ' ρ' μ j x ≤ densityRatio σ' ρ' μ x := by
            unfold alphaDensity
            split_ifs with h
            · linarith [min_le_left (densityRatio σ' ρ' μ x - agrsLevel d' σ' ρ' μ j)
                  (agrsSurvival d' σ' ρ' μ (j + 1) / refMass d' σ' ρ' j),
                agrsLevel_nonneg hd' hσ' hρ' μ j]
            · exact (densityRatio_pos hσ' hρ' μ x).le
          exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      -- Pointwise inequality: -e^{-1} + ∑_{j ∈ Ico 2 N} α_j ln r_μ ≤ r_μ ln r_μ
      have hpt_le : ∀ x : Fin d' → ℝ,
          -Real.exp (-1) + ∑ j ∈ Finset.Ico 2 N,
              alphaDensity d' σ' ρ' μ j x * Real.log (densityRatio σ' ρ' μ x) ≤
            densityRatio σ' ρ' μ x * Real.log (densityRatio σ' ρ' μ x) := by
        intro x
        have h1_pos : ∀ j : ℕ, 1 ≤ j →
            0 ≤ alphaDensity d' σ' ρ' μ j x * Real.log (densityRatio σ' ρ' μ x) := by
          intro j hj
          unfold alphaDensity
          split_ifs with h
          · have hL1 : 1 ≤ agrsLevel d' σ' ρ' μ j := by
              rw [← agrsLevel_one_eq_one hσ' hρ' μ]
              exact (agrsLevel_strictMono hd' hσ' hρ' μ).monotone hj
            exact mul_nonneg (le_min (sub_nonneg.mpr h)
                (div_nonneg (agrsSurvival_pos hd' hσ' hρ' μ j).le
                  (refSeq_strict_mono hd' hσ' hρ' j).2.2.2.1.le))
              (Real.log_nonneg (le_trans hL1 h))
          · simp
        by_cases hr1 : densityRatio σ' ρ' μ x ≤ 1
        · have hzero : ∀ j ∈ Finset.Ico 2 N,
              alphaDensity d' σ' ρ' μ j x * Real.log (densityRatio σ' ρ' μ x) = 0 := by
            intro j hj
            have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
            have hL_gt1 : 1 < agrsLevel d' σ' ρ' μ j := by
              rw [← agrsLevel_one_eq_one hσ' hρ' μ]
              exact agrsLevel_strictMono hd' hσ' hρ' μ (by omega)
            have hnot : ¬(agrsLevel d' σ' ρ' μ j ≤ densityRatio σ' ρ' μ x) := by linarith
            unfold alphaDensity
            simp only [hnot, ↓reduceIte, zero_mul]
          rw [Finset.sum_eq_zero hzero, add_zero]
          exact mul_log_ge_neg_exp_neg_one (densityRatio_pos hσ' hρ' μ x)
        · push Not at hr1
          have hlog_pos : 0 < Real.log (densityRatio σ' ρ' μ x) := Real.log_pos hr1
          have hsum_le_r : ∑ j ∈ Finset.Ico 2 N, alphaDensity d' σ' ρ' μ j x ≤ densityRatio σ' ρ' μ x := by
            calc ∑ j ∈ Finset.Ico 2 N, alphaDensity d' σ' ρ' μ j x
                ≤ ∑ j ∈ Finset.range N, alphaDensity d' σ' ρ' μ j x :=
                  Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
                    (fun j _ _ => alphaDensity_nonneg hd' hσ' hρ' μ j x)
              _ = min (densityRatio σ' ρ' μ x) (agrsLevel d' σ' ρ' μ N) := hsum_alpha N x
              _ ≤ densityRatio σ' ρ' μ x := min_le_left _ _
          rw [← Finset.sum_mul]
          have hmul := mul_le_mul_of_nonneg_right hsum_le_r hlog_pos.le
          linarith [Real.exp_pos (-1 : ℝ)]
      have hint_kl : -Real.exp (-1) + ∑ j ∈ Finset.Ico 2 N,
            ∫ x, alphaDensity d' σ' ρ' μ j x * Real.log (densityRatio σ' ρ' μ x) ∂P ≤
          klGauss d' σ' ρ' μ := by
        rw [hkl_eq_P]
        have hsum_int : Integrable (fun x => ∑ j ∈ Finset.Ico 2 N,
            alphaDensity d' σ' ρ' μ j x * Real.log (densityRatio σ' ρ' μ x)) P :=
          integrable_finsetSum _ fun j _ => hα_int_j j
        have h1 := integral_mono ((integrable_const (-Real.exp (-1))).add hsum_int)
          hrlog_int hpt_le
        change ∫ x, (-Real.exp (-1) + ∑ j ∈ Finset.Ico 2 N,
            alphaDensity d' σ' ρ' μ j x * Real.log (densityRatio σ' ρ' μ x)) ∂P ≤ _ at h1
        rw [integral_add (integrable_const (-Real.exp (-1))) hsum_int,
          integral_const, probReal_univ, one_smul, integral_finsetSum _ fun j _ => hα_int_j j] at h1
        exact h1
      -- Lower bound each term j ∈ Ico 2 N:
      -- On H_j^μ, r_μ(x) ≥ L_j^μ ≥ S_j^μ / w_{j-1} ≥ S_{j+1}^μ / (M_{d'} e^{-γ_{d'} (j - 2)})
      have hterm_j : ∀ j ∈ Finset.Ico 2 N,
          pmfK d' σ' ρ' μ B (j + 1) *
            (gammaRate d' * ((j - 2 : ℕ) : ℝ) + Real.log (agrsSurvival d' σ' ρ' μ (j + 1)) -
              max (Real.log (ballConst d')) 0) ≤
          ∫ x, alphaDensity d' σ' ρ' μ j x * Real.log (densityRatio σ' ρ' μ x) ∂P := by
        intro j hj
        have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
        have hSj1_pos : 0 < agrsSurvival d' σ' ρ' μ (j + 1) := agrsSurvival_pos hd' hσ' hρ' μ j
        have hSj_pos : 0 < agrsSurvival d' σ' ρ' μ j := by
          cases j with | zero => omega | succ m => exact agrsSurvival_pos hd' hσ' hρ' μ m
        have hS_mono : agrsSurvival d' σ' ρ' μ (j + 1) ≤ agrsSurvival d' σ' ρ' μ j := by
          cases j with
          | zero => omega
          | succ m =>
            have hp := pmfK_pos hd' hσ' hρ' μ hB m
            have heq := pmfK_eq_sub_survival hd' hσ' hρ' μ hB m
            linarith
        have hw_bd : refMass d' σ' ρ' (j - 1) < ballConst d' * Real.exp (-gammaRate d' * ((j - 2 : ℕ) : ℝ)) := by
          have hsub : j - 1 = (j - 2) + 1 := by omega
          rw [hsub]
          exact lt_trans (refMass_exp_bound hd' hσ' hρ' (j - 2)).1 (refMass_exp_bound hd' hσ' hρ' (j - 2)).2
        have hL_ge : agrsSurvival d' σ' ρ' μ (j + 1) /
            (ballConst d' * Real.exp (-gammaRate d' * ((j - 2 : ℕ) : ℝ))) ≤ agrsLevel d' σ' ρ' μ j := by
          have hj_eq : j = (j - 1) + 1 := by omega
          have hL_step : agrsSurvival d' σ' ρ' μ j / refMass d' σ' ρ' (j - 1) ≤ agrsLevel d' σ' ρ' μ j := by
            have hstep : agrsLevel d' σ' ρ' μ ((j - 1) + 1) =
                agrsLevel d' σ' ρ' μ (j - 1) +
                  agrsSurvival d' σ' ρ' μ ((j - 1) + 1) / refMass d' σ' ρ' (j - 1) := rfl
            conv_rhs => rw [hj_eq, hstep]
            rw [← hj_eq]
            linarith [agrsLevel_nonneg hd' hσ' hρ' μ (j - 1)]
          have hw_pos : 0 < refMass d' σ' ρ' (j - 1) := (refSeq_strict_mono hd' hσ' hρ' (j - 1)).2.2.2.1
          calc agrsSurvival d' σ' ρ' μ (j + 1) /
                (ballConst d' * Real.exp (-gammaRate d' * ((j - 2 : ℕ) : ℝ)))
              ≤ agrsSurvival d' σ' ρ' μ j /
                (ballConst d' * Real.exp (-gammaRate d' * ((j - 2 : ℕ) : ℝ))) :=
                div_le_div_of_nonneg_right hS_mono (by positivity [ballConst_pos hd'])
            _ ≤ agrsSurvival d' σ' ρ' μ j / refMass d' σ' ρ' (j - 1) :=
                div_le_div_of_nonneg_left hSj_pos.le hw_pos hw_bd.le
            _ ≤ agrsLevel d' σ' ρ' μ j := hL_step
        have hlog_L : gammaRate d' * ((j - 2 : ℕ) : ℝ) + Real.log (agrsSurvival d' σ' ρ' μ (j + 1)) -
            max (Real.log (ballConst d')) 0 ≤ Real.log (agrsLevel d' σ' ρ' μ j) := by
          have hlog_ge := Real.log_le_log
            (div_pos hSj1_pos (mul_pos (ballConst_pos hd') (Real.exp_pos _))) hL_ge
          rw [Real.log_div hSj1_pos.ne' (mul_pos (ballConst_pos hd') (Real.exp_pos _)).ne',
            Real.log_mul (ballConst_pos hd').ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_ge
          linarith [le_max_left (Real.log (ballConst d')) 0]
        set c_j := gammaRate d' * ((j - 2 : ℕ) : ℝ) + Real.log (agrsSurvival d' σ' ρ' μ (j + 1)) -
          max (Real.log (ballConst d')) 0
        have hpt : ∀ x, alphaDensity d' σ' ρ' μ j x * c_j ≤
            alphaDensity d' σ' ρ' μ j x * Real.log (densityRatio σ' ρ' μ x) := by
          intro x
          by_cases hxH : agrsLevel d' σ' ρ' μ j ≤ densityRatio σ' ρ' μ x
          · have hLpos : 0 < agrsLevel d' σ' ρ' μ j := by
              have h1 : agrsLevel d' σ' ρ' μ 1 = 1 := agrsLevel_one_eq_one hσ' hρ' μ
              linarith [agrsLevel_strictMono hd' hσ' hρ' μ (show 1 < j by omega)]
            exact mul_le_mul_of_nonneg_left (le_trans hlog_L (Real.log_le_log hLpos hxH))
              (alphaDensity_nonneg hd' hσ' hρ' μ j x)
          · unfold alphaDensity; simp only [hxH, ↓reduceIte, zero_mul, le_refl]
        have hα_int_plain : Integrable (alphaDensity d' σ' ρ' μ j) P := by
          have hfin : (∫⁻ x, ENNReal.ofReal (alphaDensity d' σ' ρ' μ j x) ∂P) < ∞ := by
            rw [← setLIntegral_univ, ← (agrsLaw_exact_layer hd' hσ' hρ' μ hB).2 j Set.univ MeasurableSet.univ]
            have : IsProbabilityMeasure (agrsLaw d' σ' ρ' B) := agrsLaw_isProb hd' hσ' hρ' μ hB
            exact measure_lt_top _ _
          have hm1 : Measurable (alphaDensity d' σ' ρ' μ j) := by
            unfold alphaDensity
            exact Measurable.ite
              (isClosed_le continuous_const (by unfold densityRatio normSq; fun_prop)).measurableSet
              (((by unfold densityRatio normSq; fun_prop : Measurable (densityRatio σ' ρ' μ)).sub
                measurable_const).min measurable_const) measurable_const
          refine ⟨hm1.aestronglyMeasurable, ?_⟩
          have hnn : ∀ x, ‖alphaDensity d' σ' ρ' μ j x‖ₑ = ENNReal.ofReal (alphaDensity d' σ' ρ' μ j x) :=
            fun x => Real.enorm_eq_ofReal (alphaDensity_nonneg hd' hσ' hρ' μ j x)
          simpa [HasFiniteIntegral, hnn] using hfin
        have hpmf_int : ∫ x, alphaDensity d' σ' ρ' μ j x ∂P = pmfK d' σ' ρ' μ B (j + 1) := by
          have h1 := (agrsLaw_exact_layer hd' hσ' hρ' μ hB).2 j Set.univ MeasurableSet.univ
          have hset : { ω | stopTime d' σ' ρ' μ B ω = ((j + 1 : ℕ) : ℕ∞) } =
              { ω | stopTime d' σ' ρ' μ B ω = ((j + 1 : ℕ) : ℕ∞) ∧ outputX d' σ' ρ' μ B ω ∈ Set.univ } := by
            ext ω; simp
          unfold pmfK
          rw [hset, h1, setLIntegral_univ,
            ← ofReal_integral_eq_lintegral_ofReal hα_int_plain
              (ae_of_all _ fun x => alphaDensity_nonneg hd' hσ' hρ' μ j x),
            ENNReal.toReal_ofReal (integral_nonneg fun x => alphaDensity_nonneg hd' hσ' hρ' μ j x)]
        have hmono := integral_mono (hα_int_plain.mul_const c_j) (hα_int_j j) hpt
        rwa [integral_mul_const, hpmf_int] at hmono
      have hsum_ge := Finset.sum_le_sum hterm_j
      -- Expand sum on LHS
      have hexpand : ∑ j ∈ Finset.Ico 2 N, pmfK d' σ' ρ' μ B (j + 1) *
            (gammaRate d' * ((j - 2 : ℕ) : ℝ) + Real.log (agrsSurvival d' σ' ρ' μ (j + 1)) -
              max (Real.log (ballConst d')) 0) =
          gammaRate d' * (∑ j ∈ Finset.Ico 2 N, pmfK d' σ' ρ' μ B (j + 1) * ((j - 2 : ℕ) : ℝ)) -
          (∑ j ∈ Finset.Ico 2 N, pmfK d' σ' ρ' μ B (j + 1) * (-Real.log (agrsSurvival d' σ' ρ' μ (j + 1)))) -
          (∑ j ∈ Finset.Ico 2 N, pmfK d' σ' ρ' μ B (j + 1)) * max (Real.log (ballConst d')) 0 := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_; ring
      have hlog_sum_le : ∑ j ∈ Finset.Ico 2 N,
          pmfK d' σ' ρ' μ B (j + 1) * (-Real.log (agrsSurvival d' σ' ρ' μ (j + 1))) ≤ 1 := by
        calc ∑ j ∈ Finset.Ico 2 N,
              pmfK d' σ' ρ' μ B (j + 1) * (-Real.log (agrsSurvival d' σ' ρ' μ (j + 1)))
            ≤ ∑ j ∈ Finset.range N,
              pmfK d' σ' ρ' μ B (j + 1) * (-Real.log (agrsSurvival d' σ' ρ' μ (j + 1))) :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
                (fun j _ _ => mul_nonneg (pmfK_pos hd' hσ' hρ' μ hB j).le
                  (neg_nonneg.mpr (Real.log_nonpos (agrsSurvival_pos hd' hσ' hρ' μ j).le
                    (agrsSurvival_le_one hd' hσ' hρ' μ j))))
          _ ≤ 1 := neg_sum_pmf_mul_log_survival_le_one hd' hσ' hρ' μ hB N
      have hp_sum_le1 : ∑ j ∈ Finset.Ico 2 N, pmfK d' σ' ρ' μ B (j + 1) ≤ 1 := by
        have htele : ∀ M : ℕ, ∑ j ∈ Finset.range M, pmfK d' σ' ρ' μ B (j + 1) =
            1 - agrsSurvival d' σ' ρ' μ (M + 1) := by
          intro M
          simp_rw [pmfK_eq_sub_survival hd' hσ' hρ' μ hB]
          induction M with
          | zero => simp [agrsSurvival, agrsLevel, survivalAt, superlevelSet_zero d' hσ' hρ' μ]
          | succ M ih => rw [Finset.sum_range_succ, ih]; ring
        calc ∑ j ∈ Finset.Ico 2 N, pmfK d' σ' ρ' μ B (j + 1)
            ≤ ∑ j ∈ Finset.range N, pmfK d' σ' ρ' μ B (j + 1) :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
                (fun j _ _ => (pmfK_pos hd' hσ' hρ' μ hB j).le)
          _ = 1 - agrsSurvival d' σ' ρ' μ (N + 1) := htele N
          _ ≤ 1 := by linarith [agrsSurvival_pos hd' hσ' hρ' μ N]
      have hmax_nn : 0 ≤ max (Real.log (ballConst d')) 0 := le_max_right _ _
      have htot : ∑ j ∈ Finset.Ico 2 N, pmfK d' σ' ρ' μ B (j + 1) *
            (gammaRate d' * ((j - 2 : ℕ) : ℝ) + Real.log (agrsSurvival d' σ' ρ' μ (j + 1)) -
              max (Real.log (ballConst d')) 0) ≤
          klGauss d' σ' ρ' μ + Real.exp (-1) := by linarith [hint_kl, hsum_ge]
      rw [hexpand] at htot
      nlinarith [hlog_sum_le, hp_sum_le1, hmax_nn]
    -- Relate ∑_{j ∈ Ico 2 N} p_{j+1} (j - 2) to ∑_{j ∈ range N} S_{j+1} - 3 - N * S_{N+1}
    have hE_eq := expectedRuntime_eq_tsum_survival hd' hσ' hρ' μ hB
    rw [hE_eq.2]
    have htsum_le : ∑' j : ℕ, agrsSurvival d' σ' ρ' μ (j + 1) ≤
        (1 / gammaRate d') * klGauss d' σ' ρ' μ + 3 +
          (1 + Real.exp (-1) + max (Real.log (ballConst d')) 0) / gammaRate d' := by
      -- For every M ≥ 3, ∑_{j ∈ range M} S_{j+1} ≤ 3 + ∑_{j ∈ Ico 2 M} p_{j+1} (j - 2) + M * S_{M+1}
      have hpart_bound : ∀ M : ℕ, 3 ≤ M →
          ∑ j ∈ Finset.range M, agrsSurvival d' σ' ρ' μ (j + 1) ≤
            3 + ∑ j ∈ Finset.Ico 2 M, pmfK d' σ' ρ' μ B (j + 1) * ((j - 2 : ℕ) : ℝ) +
              (M : ℝ) * agrsSurvival d' σ' ρ' μ (M + 1) := by
        intro M hM
        -- Summation by parts on S_{j+1} for j ≥ 3
        have hsbp : ∀ K : ℕ,
            ∑ i ∈ Finset.range K, agrsSurvival d' σ' ρ' μ (i + 4) =
              ∑ i ∈ Finset.range K, pmfK d' σ' ρ' μ B (i + 4) * ((i + 1 : ℕ) : ℝ) +
                (K : ℝ) * agrsSurvival d' σ' ρ' μ (K + 4) := by
          intro K
          induction K with
          | zero => simp
          | succ K ih =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ, ih,
              pmfK_eq_sub_survival hd' hσ' hρ' μ hB (K + 3)]
            push_cast; ring
        have hsplit : ∑ j ∈ Finset.range M, agrsSurvival d' σ' ρ' μ (j + 1) =
            (agrsSurvival d' σ' ρ' μ 1 + agrsSurvival d' σ' ρ' μ 2 + agrsSurvival d' σ' ρ' μ 3) +
              ∑ i ∈ Finset.range (M - 3), agrsSurvival d' σ' ρ' μ (i + 4) := by
          have hM3 : M = 3 + (M - 3) := by omega
          conv_lhs => rw [hM3, Finset.sum_range_add]
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
          congr 1; refine Finset.sum_congr rfl fun i _ => by congr 1; omega
        have hIco_shift : ∑ j ∈ Finset.Ico 2 M, pmfK d' σ' ρ' μ B (j + 1) * ((j - 2 : ℕ) : ℝ) =
            ∑ i ∈ Finset.range (M - 3), pmfK d' σ' ρ' μ B (i + 4) * ((i + 1 : ℕ) : ℝ) := by
          have h2 : Finset.Ico 2 M = insert 2 (Finset.Ico 3 M) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [h2, Finset.sum_insert (by simp), Nat.sub_self, Nat.cast_zero, mul_zero, zero_add]
          refine Finset.sum_bij (fun j _ => j - 3) (fun j hj => by simp only [Finset.mem_Ico] at hj; simp; omega)
            (fun j₁ hj₁ j₂ hj₂ h => by simp only [Finset.mem_Ico] at hj₁ hj₂; omega)
            (fun i hi => ⟨i + 3, by simp only [Finset.mem_range] at hi; simp; omega, by omega⟩)
            (fun j hj => by
              simp only [Finset.mem_Ico] at hj
              have e1 : j + 1 = (j - 3) + 4 := by omega
              have e2 : j - 2 = (j - 3) + 1 := by omega
              rw [e1, e2])
        rw [hsplit, hsbp (M - 3), ← hIco_shift]
        have hS1 : agrsSurvival d' σ' ρ' μ 1 ≤ 1 := agrsSurvival_le_one hd' hσ' hρ' μ 0
        have hS2 : agrsSurvival d' σ' ρ' μ 2 ≤ 1 := agrsSurvival_le_one hd' hσ' hρ' μ 1
        have hS3 : agrsSurvival d' σ' ρ' μ 3 ≤ 1 := agrsSurvival_le_one hd' hσ' hρ' μ 2
        have hM_eq : (M - 3) + 4 = M + 1 := by omega
        rw [hM_eq]
        have hMle : ((M - 3 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 3
        have hSpos := (agrsSurvival_pos hd' hσ' hρ' μ M).le
        nlinarith
      -- Take M → ∞: M * S_{M+1} → 0 exponentially!
      have hM_S_tendsto0 : Tendsto (fun M : ℕ => (M : ℝ) * agrsSurvival d' σ' ρ' μ (M + 1)) atTop (nhds 0) := by
        have hshift : Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * agrsSurvival d' σ' ρ' μ (j + 2)) atTop (nhds 0) := by
          refine squeeze_zero
            (g := fun j : ℕ => ((j + 1 : ℕ) : ℝ) * ((densityPeak d' σ' ρ' μ * ballConst d') * Real.exp (-gammaRate d' * (j : ℝ))))
            (fun j => mul_nonneg (Nat.cast_nonneg _) (agrsSurvival_pos hd' hσ' hρ' μ (j + 1)).le)
            (fun j => ?_) ?_
          · have hlc := layerCake_superlevel hd' hσ' hρ' μ (agrsLevel_nonneg hd' hσ' hρ' μ (j + 1))
              (agrsLevel_lt_peak hd' hσ' hρ' μ (j + 1))
            have hμ_lt : normSq μ < normSq (fun i : Fin d' => |μ i| + 1) := by
              unfold normSq
              refine Finset.sum_lt_sum (fun i _ => by nlinarith [sq_abs (μ i), abs_nonneg (μ i)])
                ⟨⟨0, hd'⟩, Finset.mem_univ _, by nlinarith [sq_abs (μ ⟨0, hd'⟩), abs_nonneg (μ ⟨0, hd'⟩)]⟩
            have hu_le_w := (theorem_1_part2 hd' hσ' hρ').2 (j + 1) μ μ (fun i => |μ i| + 1) (by omega) hμ_lt |>.2.2.2.2.2
            have hS_le_Q : agrsSurvival d' σ' ρ' μ (j + 2) ≤
                (targetMeasure d' μ ρ' (superlevelSet d' σ' ρ' μ (agrsLevel d' σ' ρ' μ (j + 1)))).toReal := by
              simp only [agrsSurvival, survivalAt]
              exact sub_le_self _ (mul_nonneg (agrsLevel_nonneg hd' hσ' hρ' μ (j + 1)) ENNReal.toReal_nonneg)
            have hQ_le : (targetMeasure d' μ ρ' (superlevelSet d' σ' ρ' μ (agrsLevel d' σ' ρ' μ (j + 1)))).toReal ≤
                densityPeak d' σ' ρ' μ * (proposalMeasure d' σ' ρ' (superlevelSet d' σ' ρ' μ (agrsLevel d' σ' ρ' μ (j + 1)))).toReal := by
              rw [hlc.2.1]
              have hle := setIntegral_mono_on
                ((integrableOn_rearrangement hd' hσ' hρ' μ).mono_set (Ioo_subset_Ioo_right hlc.1.2))
                (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
                measurableSet_Ioo fun s hs =>
                  (rearrangement_mem_Ioo hd' hσ' hρ' μ ⟨hs.1, lt_of_lt_of_le hs.2 hlc.1.2⟩).2.le
              rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
                ENNReal.toReal_ofReal hlc.1.1.le, smul_eq_mul, mul_comm] at hle
              exact hle
            have hw_bd := lt_trans (refMass_exp_bound hd' hσ' hρ' j).1 (refMass_exp_bound hd' hσ' hρ' j).2
            have hS_bd : agrsSurvival d' σ' ρ' μ (j + 2) ≤
                (densityPeak d' σ' ρ' μ * ballConst d') * Real.exp (-gammaRate d' * (j : ℝ)) := by
              have := mul_le_mul_of_nonneg_left (le_trans hu_le_w hw_bd.le) (densityPeak_pos d' hσ' hρ' μ).le
              linarith
            exact mul_le_mul_of_nonneg_left hS_bd (Nat.cast_nonneg _)
          · -- (j + 1) * e^{-γ j} → 0 since e^{γ j} ≥ 1 + γ j + (γ j)² / 2
            have hγ := gammaRate_pos hd'
            have hcore : Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * Real.exp (-gammaRate d' * (j : ℝ)))
                atTop (nhds 0) := by
              refine squeeze_zero (fun j => by positivity) (fun j => ?_)
                (show Tendsto (fun j : ℕ => (8 / gammaRate d' ^ 2) / ((j : ℝ) + 1)) atTop (nhds 0) by
                  exact tendsto_const_nhds.div_atTop
                    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
              by_cases hj0 : j = 0
              · subst hj0
                simp only [Nat.cast_zero, zero_add, mul_zero, Real.exp_zero, mul_one, div_one, Nat.cast_one]
                have hγ_lt1 : gammaRate d' < 1 := by
                  unfold gammaRate
                  have hlog_lt := Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 + 2 / (d' : ℝ))
                    (ne_of_gt (lt_add_of_pos_right 1 (by positivity : (0 : ℝ) < 2 / (d' : ℝ))))
                  have hd'_pos : (0 : ℝ) < (d' : ℝ) := by positivity
                  have h1 : (d' : ℝ) / 2 * (2 / (d' : ℝ)) = 1 := by field_simp [hd'_pos.ne']
                  nlinarith
                have hγ2_lt1 : gammaRate d' ^ 2 < 1 := by nlinarith
                rw [le_div_iff₀ (sq_pos_of_pos hγ)]
                linarith
              · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
                have hx_pos : 0 < gammaRate d' * (j : ℝ) := mul_pos hγ (by linarith)
                have hexp_ge : (gammaRate d' * (j : ℝ)) ^ 2 / 2 ≤ Real.exp (gammaRate d' * (j : ℝ)) := by
                  have h := Real.sum_le_exp_of_nonneg hx_pos.le 3
                  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
                    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
                    Nat.factorial_two, Nat.cast_ofNat] at h
                  linarith
                have hexp_inv : Real.exp (-gammaRate d' * (j : ℝ)) ≤ 2 / (gammaRate d' * (j : ℝ)) ^ 2 := by
                  rw [show -gammaRate d' * (j : ℝ) = -(gammaRate d' * (j : ℝ)) by ring, Real.exp_neg,
                    inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hx_pos)]
                  linarith
                have hstep : ((j + 1 : ℕ) : ℝ) * Real.exp (-gammaRate d' * (j : ℝ)) ≤
                    ((j : ℝ) + 1) * (2 / (gammaRate d' * (j : ℝ)) ^ 2) := by
                  push_cast
                  exact mul_le_mul_of_nonneg_left hexp_inv (by positivity)
                have hquad : ((j : ℝ) + 1) * (2 / (gammaRate d' * (j : ℝ)) ^ 2) ≤
                    (8 / gammaRate d' ^ 2) / ((j : ℝ) + 1) := by
                  have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
                  rw [mul_div_assoc', div_div, div_le_div_iff₀ (by positivity) (by positivity)]
                  have hsq : ((j : ℝ) + 1) ^ 2 ≤ 4 * (j : ℝ) ^ 2 := by nlinarith
                  nlinarith [sq_pos_of_pos hγ]
                exact le_trans hstep hquad
            simpa [mul_assoc, mul_left_comm] using hcore.const_mul (densityPeak d' σ' ρ' μ * ballConst d')
        exact (tendsto_add_atTop_iff_nat 1).mp hshift
      have hR : Tendsto (fun M : ℕ => (1 / gammaRate d') * klGauss d' σ' ρ' μ + 3 +
          (1 + Real.exp (-1) + max (Real.log (ballConst d')) 0) / gammaRate d' +
          (M : ℝ) * agrsSurvival d' σ' ρ' μ (M + 1)) atTop
          (nhds ((1 / gammaRate d') * klGauss d' σ' ρ' μ + 3 +
            (1 + Real.exp (-1) + max (Real.log (ballConst d')) 0) / gammaRate d')) := by
        simpa using tendsto_const_nhds.add hM_S_tendsto0
      refine le_of_tendsto_of_tendsto hE_eq.1.hasSum.tendsto_sum_nat hR
        (Filter.eventually_atTop.mpr ⟨3, fun M hM => ?_⟩)
      have hb1 := hpart_bound M hM
      have hb2 := hfinite_bound M hM
      have hγ := gammaRate_pos hd'
      have hb2' : ∑ j ∈ Finset.Ico 2 M, pmfK d' σ' ρ' μ B (j + 1) * ((j - 2 : ℕ) : ℝ) ≤
          (1 / gammaRate d') * klGauss d' σ' ρ' μ +
            (1 + Real.exp (-1) + max (Real.log (ballConst d')) 0) / gammaRate d' := by
        have := (le_div_iff₀' hγ).mpr hb2
        linarith [show (klGauss d' σ' ρ' μ + 1 + Real.exp (-1) + max (Real.log (ballConst d')) 0) / gammaRate d' =
          (1 / gammaRate d') * klGauss d' σ' ρ' μ +
            (1 + Real.exp (-1) + max (Real.log (ballConst d')) 0) / gammaRate d' by ring]
      linarith
    exact htsum_le
  -- Now package all 4 parts of Theorem 2(2)!
  have h1d : ∀ (σ' ρ' : ℝ) (hσ' : 0 < σ') (hρ' : 0 < ρ') (μ : Fin 1 → ℝ)
      (B : ℕ → Set (Fin 1 → ℝ)), IsCoveringEqualMass 1 σ' ρ' μ B →
      expectedRuntime 1 σ' ρ' μ B ≤
        (2 / Real.log 3) * klGauss 1 σ' ρ' μ + 3 + 2 * (1 + Real.exp (-1)) / Real.log 3 := by
    intro σ' ρ' hσ' hρ' μ B hB
    have h := hgen 1 le_rfl σ' ρ' hσ' hρ' μ B hB
    have hγ1 : gammaRate 1 = Real.log 3 / 2 := by
      unfold gammaRate; norm_num; ring
    have hM1 : ballConst 1 ≤ 1 := by
      unfold ballConst
      rw [Nat.cast_one, show (1 : ℝ) / 2 + 1 = 1 / 2 + 1 by norm_num,
        Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0), Real.Gamma_one_half_eq]
      have hpow : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
      rw [hpow, div_le_one (by positivity)]
      have hpi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
      have hsq : (Real.sqrt 2)⁻¹ < 1 / 2 * Real.sqrt Real.pi := by
        have h2 : (2 : ℝ) < Real.pi := hpi
        have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
        rw [inv_eq_one_div, div_lt_iff₀ hpos]
        have hprod : Real.sqrt Real.pi * Real.sqrt 2 = Real.sqrt (2 * Real.pi) := by
          rw [← Real.sqrt_mul Real.pi_pos.le, mul_comm]
        have hgt2 : (2 : ℝ) < Real.sqrt (2 * Real.pi) := by
          rw [Real.lt_sqrt zero_le_two]; linarith [Real.pi_gt_d2]
        nlinarith
      exact hsq.le
    have hlogM1 : max (Real.log (ballConst 1)) 0 = 0 :=
      max_eq_right (Real.log_nonpos (ballConst_pos le_rfl).le hM1)
    rw [hγ1, hlogM1, add_zero] at h
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hrhs : (1 / (Real.log 3 / 2)) * klGauss 1 σ' ρ' μ + 3 +
        (1 + Real.exp (-1)) / (Real.log 3 / 2) =
        (2 / Real.log 3) * klGauss 1 σ' ρ' μ + 3 + 2 * (1 + Real.exp (-1)) / Real.log 3 := by
      field_simp [hlog3.ne']
    rwa [hrhs] at h
  refine ⟨fun μ B hB => hgen d hd σ ρ hσ hρ μ B hB,
    fun μ B hB => h1d σ ρ hσ hρ μ B hB, ?_, ?_⟩
  · intro D₀ hD₀
    set C1 : ℝ := 3 + 2 * (1 + Real.exp (-1)) / Real.log 3
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hC1 : 0 < C1 := by dsimp [C1]; positivity
    refine ⟨2 / Real.log 3 + C1 / D₀, by positivity, fun σ' ρ' hσ' hρ' μ B hB hKL => ?_⟩
    have h := h1d σ' ρ' hσ' hρ' μ B hB
    have h1 : C1 ≤ (C1 / D₀) * klGauss 1 σ' ρ' μ := by
      have := mul_le_mul_of_nonneg_left hKL (div_nonneg hC1.le hD₀.le)
      rwa [div_mul_cancel₀ C1 hD₀.ne'] at this
    nlinarith
  · set C1 : ℝ := 3 + 2 * (1 + Real.exp (-1)) / Real.log 3
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hC1 : 0 < C1 := by dsimp [C1]; positivity
    have hD0_pos : 0 < klGauss 1 σ ρ 0 := klGauss_pos le_rfl hσ hρ 0
    refine ⟨2 / Real.log 3 + C1 / klGauss 1 σ ρ 0, by positivity, fun μ B hB => ?_⟩
    have h := h1d σ ρ hσ hρ μ B hB
    have hKL_ge : klGauss 1 σ ρ 0 ≤ klGauss 1 σ ρ μ := klGauss_ge_zero_mean 1 hσ hρ μ
    have h1 : C1 ≤ (C1 / klGauss 1 σ ρ 0) * klGauss 1 σ ρ μ := by
      have := mul_le_mul_of_nonneg_left hKL_ge (div_nonneg hC1.le hD0_pos.le)
      rwa [div_mul_cancel₀ C1 hD0_pos.ne'] at this
    nlinarith

/-! ### Theorem 2(3): Sharp Large-Shift Asymptotic Slope `1 / γ_d` and Monotonicity of `1 / γ_d` -/

/-- Level growth bound (Eq. 2.7), with one constant for all `μ` and `k`. The proof uses a positive lower
bound of `e^{γ_d n} w_n` over `n ≥ 0`, which `exists_refMass_exp_lower` states in logarithmic form. -/
lemma exists_agrsLevel_exp_upper {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (μ : Fin d → ℝ) (k : ℕ),
      agrsLevel d σ ρ μ k ≤ C' * Real.exp (gammaRate d * (k : ℝ)) := by
  obtain ⟨Cstar, hCstar_pos, ht⟩ := refMass_asymptotic_limit hd hσ hρ
  have hev : ∀ᶠ n : ℕ in atTop, Cstar / 2 < Real.exp (gammaRate d * (n : ℝ)) * refMass d σ ρ n :=
    ht (Ioi_mem_nhds (half_lt_self hCstar_pos))
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
  have hpos_all : ∀ n : ℕ, 0 < Real.exp (gammaRate d * (n : ℝ)) * refMass d σ ρ n := fun n =>
    mul_pos (Real.exp_pos _) (refSeq_strict_mono hd hσ hρ n).2.2.2.1
  -- Positive lower bound c_* over both n < N and n ≥ N
  have hex_fin : ∀ M : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ n < M, c₀ ≤ Real.exp (gammaRate d * (n : ℝ)) * refMass d σ ρ n := by
    intro M
    induction M with
    | zero => exact ⟨1, zero_lt_one, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ M ih =>
      obtain ⟨c₀, hc₀, hle₀⟩ := ih
      refine ⟨min c₀ (Real.exp (gammaRate d * (M : ℝ)) * refMass d σ ρ M),
        lt_min hc₀ (hpos_all M), fun n hn => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
      · exact le_trans (min_le_left _ _) (hle₀ n hlt)
      · exact min_le_right _ _
  have hex_c : ∃ cstar : ℝ, 0 < cstar ∧ ∀ n : ℕ, cstar ≤ Real.exp (gammaRate d * (n : ℝ)) * refMass d σ ρ n := by
    obtain ⟨c₀, hc₀, hle₀⟩ := hex_fin N
    refine ⟨min c₀ (Cstar / 2), lt_min hc₀ (half_pos hCstar_pos), fun n => ?_⟩
    by_cases hlt : n < N
    · exact le_trans (min_le_left _ _) (hle₀ n hlt)
    · exact le_trans (min_le_right _ _) (hN n (not_lt.mp hlt)).le
  rcases hex_c with ⟨cstar, hcstar_pos, hcstar_le⟩
  have hγ : 0 < gammaRate d := gammaRate_pos hd
  have he_gt1 : 1 < Real.exp (gammaRate d) := Real.one_lt_exp_iff.mpr hγ
  set C' : ℝ := 1 / (cstar * (Real.exp (gammaRate d) - 1))
  have hC'_pos : 0 < C' := by dsimp [C']; exact div_pos zero_lt_one (mul_pos hcstar_pos (sub_pos.mpr he_gt1))
  refine ⟨C', hC'_pos, fun μ k => ?_⟩
  have hL_sum : ∀ m : ℕ, agrsLevel d σ ρ μ m ≤
      (1 / cstar) * ∑ j ∈ Finset.range m, Real.exp (gammaRate d * (j : ℝ)) := by
    intro m
    induction m with
    | zero => simp [agrsLevel]
    | succ m ih =>
      change agrsLevel d σ ρ μ m + agrsSurvival d σ ρ μ (m + 1) / refMass d σ ρ m ≤ _
      rw [Finset.sum_range_succ, mul_add]
      have hw_pos : 0 < refMass d σ ρ m := (refSeq_strict_mono hd hσ hρ m).2.2.2.1
      have hterm : agrsSurvival d σ ρ μ (m + 1) / refMass d σ ρ m ≤
          (1 / cstar) * Real.exp (gammaRate d * (m : ℝ)) := by
        have hS1 : agrsSurvival d σ ρ μ (m + 1) ≤ 1 := agrsSurvival_le_one hd hσ hρ μ m
        have h1 : 1 / refMass d σ ρ m ≤ Real.exp (gammaRate d * (m : ℝ)) / cstar := by
          rw [div_le_div_iff₀ hw_pos hcstar_pos]; linarith [hcstar_le m]
        have h2 : agrsSurvival d σ ρ μ (m + 1) / refMass d σ ρ m ≤ 1 / refMass d σ ρ m :=
          div_le_div_of_nonneg_right hS1 hw_pos.le
        linarith [show Real.exp (gammaRate d * (m : ℝ)) / cstar = (1 / cstar) * Real.exp (gammaRate d * (m : ℝ)) by ring]
      linarith
  have hgeom : ∑ j ∈ Finset.range k, Real.exp (gammaRate d * (j : ℝ)) =
      (Real.exp (gammaRate d * (k : ℝ)) - 1) / (Real.exp (gammaRate d) - 1) := by
    have hpow : ∀ j : ℕ, Real.exp (gammaRate d * (j : ℝ)) = (Real.exp (gammaRate d)) ^ j := fun j => by
      rw [← Real.exp_nat_mul]; congr 1; ring
    simp_rw [hpow]
    rw [geom_sum_eq he_gt1.ne', ← Real.exp_nat_mul, mul_comm (k : ℝ)]
  calc agrsLevel d σ ρ μ k
      ≤ (1 / cstar) * ∑ j ∈ Finset.range k, Real.exp (gammaRate d * (j : ℝ)) := hL_sum k
    _ = (Real.exp (gammaRate d * (k : ℝ)) - 1) / (cstar * (Real.exp (gammaRate d) - 1)) := by
        rw [hgeom, div_mul_div_comm, one_mul]
    _ ≤ Real.exp (gammaRate d * (k : ℝ)) / (cstar * (Real.exp (gammaRate d) - 1)) :=
        div_le_div_of_nonneg_right (by linarith) (mul_nonneg hcstar_pos.le (sub_pos.mpr he_gt1).le)
    _ = C' * Real.exp (gammaRate d * (k : ℝ)) := by dsimp [C']; ring

/-- Fourth moment of a centered 1D Gaussian `N(0, 1)` is `3` (gives `Var(‖Z‖²) = 2 d`). -/
lemma integral_pow_four_stdGaussian : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  have hsq : (gaussianReal 0 1).map (fun x : ℝ => x ^ 2) = gammaMeasure (1 / 2) (1 / 2) :=
    gaussianReal_map_sq
  have hmeas_sq : Measurable (fun x : ℝ => x ^ 2) := by fun_prop
  have h4 : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = ∫ y : ℝ, y ^ 2 ∂(gammaMeasure (1 / 2) (1 / 2)) := by
    rw [← hsq, integral_map hmeas_sq.aemeasurable (by fun_prop)]
    congr 1; ext x; ring
  rw [h4]
  -- Evaluate ∫ y^2 * gammaPDF(1/2, 1/2, y) dy via Gamma(5/2) = (3/2)*(1/2)*Gamma(1/2)
  have : IsProbabilityMeasure (gammaMeasure (5 / 2) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
  have hpdf_eq : ∀ y : ℝ, ENNReal.ofReal (y ^ 2) * gammaPDF (1 / 2) (1 / 2) y =
      ENNReal.ofReal 3 * gammaPDF (5 / 2) (1 / 2) y := by
    intro y
    by_cases hy : 0 ≤ y
    · rw [gammaPDF_of_nonneg hy, gammaPDF_of_nonneg hy,
        ← ENNReal.ofReal_mul (sq_nonneg y), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
      congr 1
      have hG5 : Real.Gamma (5 / 2) = (3 / 2) * ((1 / 2) * Real.Gamma (1 / 2)) := by
        rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
          show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
      have hpow5 : (1 / 2 : ℝ) ^ (5 / 2 : ℝ) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
        norm_num
      have hy_pow : y ^ 2 * y ^ (1 / 2 - 1 : ℝ) = y ^ (5 / 2 - 1 : ℝ) := by
        by_cases hy0 : y = 0
        · subst hy0; norm_num
        · have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
          rw [← Real.rpow_natCast y 2, ← Real.rpow_add hypos]
          congr 1; norm_num
      rw [hG5, hpow5]
      have hG1 : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
      calc y ^ 2 * ((1 / 2) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) * y ^ (1 / 2 - 1 : ℝ) * Real.exp (-(1 / 2 * y)))
          = (1 / 2) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) * (y ^ 2 * y ^ (1 / 2 - 1 : ℝ)) * Real.exp (-(1 / 2 * y)) := by ring
        _ = (1 / 2) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) * y ^ (5 / 2 - 1 : ℝ) * Real.exp (-(1 / 2 * y)) := by rw [hy_pow]
        _ = 3 * (1 / 4 * (1 / 2) ^ (1 / 2 : ℝ) / (3 / 2 * (1 / 2 * Real.Gamma (1 / 2))) *
              y ^ (5 / 2 - 1 : ℝ) * Real.exp (-(1 / 2 * y))) := by
            field_simp [hG1]; ring
    · have hneg : y < 0 := not_le.mp hy
      rw [gammaPDF_of_neg hneg, gammaPDF_of_neg hneg, mul_zero, mul_zero]
  have hlin : ∫⁻ y : ℝ, ENNReal.ofReal (y ^ 2) ∂(gammaMeasure (1 / 2) (1 / 2)) = ENNReal.ofReal 3 := by
    have hmeas_g : Measurable (gammaPDF (1 / 2) (1 / 2)) :=
      (measurable_gammaPDFReal _ _).ennreal_ofReal
    rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul volume hmeas_g
      (by fun_prop : Measurable fun y : ℝ => ENNReal.ofReal (y ^ 2))]
    have hrew : (fun y : ℝ => gammaPDF (1 / 2) (1 / 2) y * ENNReal.ofReal (y ^ 2)) =
        fun y => ENNReal.ofReal 3 * gammaPDF (5 / 2) (1 / 2) y := by
      ext y; rw [mul_comm, hpdf_eq y]
    rw [show (gammaPDF (1 / 2) (1 / 2) * fun y => ENNReal.ofReal (y ^ 2)) =
      fun y => ENNReal.ofReal 3 * gammaPDF (5 / 2) (1 / 2) y from hrew,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_gammaPDF_eq_one (by norm_num) (by norm_num),
      mul_one]
  have hint : Integrable (fun y : ℝ => y ^ 2) (gammaMeasure (1 / 2) (1 / 2)) := by
    refine ⟨(by fun_prop : Continuous fun y : ℝ => y ^ 2).aestronglyMeasurable, ?_⟩
    have hnn : ∀ y : ℝ, ‖y ^ 2‖ₑ = ENNReal.ofReal (y ^ 2) := fun y => Real.enorm_eq_ofReal (sq_nonneg y)
    simp only [HasFiniteIntegral, hnn, hlin]
    exact ENNReal.ofReal_lt_top
  rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _),
    hlin, ENNReal.toReal_ofReal (by norm_num)]

/-- Exact variance of `ln r_μ(X)` under `X ~ Q_μ = N(μ, ρ² I_d)`:
`∫ (ln r_μ(x) - D_KL)² dQ_μ = d σ⁴ / (2 v²) + ρ² ‖μ‖² / v²`. -/
lemma second_central_moment_log_densityRatio {d : ℕ} {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) :
    Integrable (fun x => (Real.log (densityRatio σ ρ μ x) - klGauss d σ ρ μ) ^ 2)
      (targetMeasure d μ ρ) ∧
    ∫ x, (Real.log (densityRatio σ ρ μ x) - klGauss d σ ρ μ) ^ 2 ∂(targetMeasure d μ ρ) =
      (d : ℝ) * σ ^ 4 / (2 * (σ ^ 2 + ρ ^ 2) ^ 2) + ρ ^ 2 * normSq μ / (σ ^ 2 + ρ ^ 2) ^ 2 := by
  set v : ℝ := σ ^ 2 + ρ ^ 2
  have hv : 0 < v := by dsimp [v]; positivity
  -- Push forward Z ~ stdGauss d to X = μ + ρ Z ~ Q_μ
  let T : (Fin d → ℝ) → (Fin d → ℝ) := fun z i => μ i + ρ * z i
  have hT_meas : Measurable T := by unfold T; fun_prop
  have hT_map : (stdGauss d).map T = targetMeasure d μ ρ := by
    rw [targetMeasure_eq_pi]
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply hT_meas (MeasurableSet.univ_pi hs)]
    have hpre : T ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i => (fun t : ℝ => μ i + ρ * t) ⁻¹' s i := by
      ext z; simp [T]
    rw [hpre, stdGauss, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : (gaussianReal 0 1).map (fun t : ℝ => μ i + ρ * t) =
        gaussianReal (μ i) (targetVar ρ) := by
      have hsub : (fun t : ℝ => μ i + ρ * t) =
          (fun s : ℝ => s + μ i) ∘ (fun t : ℝ => ρ * t) := by
        ext t; simp [Function.comp]; ring
      rw [hsub, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
        gaussianReal_map_add_const]
      congr 1
      · simp
      · apply Subtype.ext; simp [targetVar]
    rw [← h1, Measure.map_apply (by fun_prop) (hs i)]
  -- Algebraic simplification of ln r_μ(μ + ρ z) - D_KL = ∑ i, f_i(z_i)
  let f : Fin d → ℝ → ℝ := fun i t =>
    (σ ^ 2 / (2 * v)) * (1 - t ^ 2) + (ρ / v) * μ i * t
  have hdiff_eq : ∀ z : Fin d → ℝ,
      Real.log (densityRatio σ ρ μ (T z)) - klGauss d σ ρ μ = ∑ i : Fin d, f i (z i) := by
    intro z
    have hsub_i : ∀ i : Fin d, (T z - modeCenter σ ρ μ) i =
        μ i + ρ * z i - (σ ^ 2 + ρ ^ 2) / σ ^ 2 * μ i := fun _ => rfl
    rw [klGauss_eq d hσ hρ μ]
    unfold densityRatio densityPeak normSq snrRatio f
    have h1lam : 0 < 1 + σ ^ 2 / ρ ^ 2 := by positivity
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (Real.rpow_pos_of_pos h1lam _).ne' (Real.exp_pos _).ne',
      Real.log_rpow h1lam, Real.log_exp, Real.log_exp]
    simp_rw [hsub_i]
    have hcoord : ∀ i : Fin d,
        (μ i + ρ * z i - (σ ^ 2 + ρ ^ 2) / σ ^ 2 * μ i) ^ 2 /
          (2 * (ρ ^ 2 * (σ ^ 2 + ρ ^ 2) / σ ^ 2)) =
        (μ i) ^ 2 / (2 * σ ^ 2) - (μ i) ^ 2 / (2 * v) - (ρ / v) * μ i * z i +
          (σ ^ 2 / (2 * v)) * (z i) ^ 2 := by
      intro i
      dsimp only [v]
      have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
      have hρ2 : ρ ^ 2 ≠ 0 := (sq_pos_of_pos hρ).ne'
      have hv0 : σ ^ 2 + ρ ^ 2 ≠ 0 := by positivity
      field_simp [hσ2, hρ2, hv0]
      ring
    rw [neg_div]
    have hsum_ratio : (∑ i : Fin d, (μ i + ρ * z i - (σ ^ 2 + ρ ^ 2) / σ ^ 2 * μ i) ^ 2) /
        (2 * (ρ ^ 2 * (σ ^ 2 + ρ ^ 2) / σ ^ 2)) =
        (∑ i : Fin d, (μ i) ^ 2) / (2 * σ ^ 2) - (∑ i : Fin d, (μ i) ^ 2) / (2 * v) -
        (∑ i : Fin d, (ρ / v) * μ i * z i) + (σ ^ 2 / (2 * v)) * (∑ i : Fin d, (z i) ^ 2) := by
      rw [Finset.sum_div]
      simp_rw [hcoord, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
        ← Finset.mul_sum]
    have hrhs : ∑ i : Fin d, ((σ ^ 2 / (2 * v)) * (1 - (z i) ^ 2) + (ρ / v) * μ i * z i) =
        (σ ^ 2 / (2 * v)) * (d : ℝ) - (σ ^ 2 / (2 * v)) * (∑ i : Fin d, (z i) ^ 2) +
        (∑ i : Fin d, (ρ / v) * μ i * z i) := by
      simp_rw [mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    rw [hsum_ratio, hrhs]
    have hv0 : σ ^ 2 + ρ ^ 2 ≠ 0 := by positivity
    dsimp only [v]
    field_simp [hv0]
    ring
  -- Expand (∑ i, f i (z i))² = ∑ i, ∑ j, f i (z i) * f j (z j) and integrate termwise on stdGauss d
  have hf_int1 : ∀ i : Fin d, Integrable (f i) (gaussianReal 0 1) := by
    intro i
    have hid : Integrable (fun t : ℝ => t) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).integrable one_le_two
    have hsq : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).integrable_sq
    dsimp only [f]
    exact (((integrable_const (1 : ℝ)).sub hsq).const_mul _).add (hid.const_mul _)
  have hf_mean0 : ∀ i : Fin d, ∫ t : ℝ, f i t ∂(gaussianReal 0 1) = 0 := by
    intro i
    have hid : Integrable (fun t : ℝ => t) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).integrable one_le_two
    have hsq : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).integrable_sq
    have h1 : ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 1) = 1 := by
      have h := integral_sq_sub_gaussianReal 0 0 1
      simpa using h
    have hf1 : Integrable (fun t : ℝ => (σ ^ 2 / (2 * v)) * (1 - t ^ 2)) (gaussianReal 0 1) :=
      ((integrable_const (1 : ℝ)).sub hsq).const_mul _
    have hf2 : Integrable (fun t : ℝ => (ρ / v) * μ i * t) (gaussianReal 0 1) :=
      hid.const_mul _
    dsimp only [f]
    rw [integral_add hf1 hf2, integral_const_mul,
      integral_sub (integrable_const (1 : ℝ)) hsq, integral_const, probReal_univ,
      one_smul, h1, sub_self, mul_zero, zero_add, integral_const_mul, integral_id_gaussianReal,
      mul_zero]
  have hf_sq_val : ∀ i : Fin d,
      Integrable (fun t : ℝ => (f i t) ^ 2) (gaussianReal 0 1) ∧
      ∫ t : ℝ, (f i t) ^ 2 ∂(gaussianReal 0 1) =
        σ ^ 4 / (2 * v ^ 2) + ρ ^ 2 * (μ i) ^ 2 / v ^ 2 := by
    intro i
    have hid : Integrable (fun t : ℝ => t) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).integrable one_le_two
    have hsq : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).integrable_sq
    have hm4 : MemLp (fun t : ℝ => t) 4 (gaussianReal 0 1) := memLp_id_gaussianReal 4
    have h4 : Integrable (fun t : ℝ => t ^ 4) (gaussianReal 0 1) := by
      have h := hm4.integrable_norm_rpow (by norm_num) (by norm_num)
      refine h.congr (ae_of_all _ fun t => ?_)
      dsimp only
      rw [Real.norm_eq_abs, show (4 : ℝ≥0∞).toReal = (4 : ℕ) by norm_num, Real.rpow_natCast,
        show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    have h3 : Integrable (fun t : ℝ => t ^ 3) (gaussianReal 0 1) := by
      have hm3 : MemLp (fun t : ℝ => t) 3 (gaussianReal 0 1) := memLp_id_gaussianReal 3
      have h := hm3.integrable_norm_rpow (by norm_num) (by norm_num)
      refine h.mono' (by fun_prop) (ae_of_all _ fun t => ?_)
      rw [Real.norm_eq_abs, abs_pow, Real.norm_eq_abs, show (3 : ℝ≥0∞).toReal = (3 : ℕ) by norm_num,
        Real.rpow_natCast]
    have hsym_odd : ∀ k : ℕ, ∫ t : ℝ, t ^ (2 * k + 1) ∂(gaussianReal 0 1) = 0 := by
      intro k
      have hneg : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
        simpa [neg_one_mul] using gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (-1 : ℝ)
      have h1 : ∫ t : ℝ, t ^ (2 * k + 1) ∂(gaussianReal 0 1) =
          ∫ t : ℝ, (-t) ^ (2 * k + 1) ∂(gaussianReal 0 1) := by
        conv_lhs => rw [← hneg]
        exact integral_map measurable_neg.aemeasurable (by fun_prop)
      have h2 : (fun t : ℝ => (-t) ^ (2 * k + 1)) = fun t => -(t ^ (2 * k + 1)) := by
        ext t; exact Odd.neg_pow ⟨k, rfl⟩ t
      rw [h2, integral_neg] at h1
      linarith
    have hexp : (fun t : ℝ => (f i t) ^ 2) = fun t =>
        ((σ ^ 2 / (2 * v)) ^ 2 * t ^ 4 +
          (-2 * (σ ^ 2 / (2 * v)) * (ρ / v * μ i)) * t ^ 3) +
        (((ρ / v * μ i) ^ 2 - 2 * (σ ^ 2 / (2 * v)) ^ 2) * t ^ 2 +
          ((2 * (σ ^ 2 / (2 * v)) * (ρ / v * μ i)) * t + (σ ^ 2 / (2 * v)) ^ 2)) := by
      ext t; dsimp only [f]; ring
    have ha4 : Integrable (fun t : ℝ => (σ ^ 2 / (2 * v)) ^ 2 * t ^ 4) (gaussianReal 0 1) := h4.const_mul _
    have ha3 : Integrable (fun t : ℝ => (-2 * (σ ^ 2 / (2 * v)) * (ρ / v * μ i)) * t ^ 3) (gaussianReal 0 1) :=
      h3.const_mul _
    have ha2 : Integrable (fun t : ℝ => ((ρ / v * μ i) ^ 2 - 2 * (σ ^ 2 / (2 * v)) ^ 2) * t ^ 2) (gaussianReal 0 1) :=
      hsq.const_mul _
    have ha1 : Integrable (fun t : ℝ => (2 * (σ ^ 2 / (2 * v)) * (ρ / v * μ i)) * t) (gaussianReal 0 1) :=
      hid.const_mul _
    have ha0 : Integrable (fun _ : ℝ => (σ ^ 2 / (2 * v)) ^ 2) (gaussianReal 0 1) := integrable_const _
    have ha43 : Integrable (fun t : ℝ => (σ ^ 2 / (2 * v)) ^ 2 * t ^ 4 +
        (-2 * (σ ^ 2 / (2 * v)) * (ρ / v * μ i)) * t ^ 3) (gaussianReal 0 1) := ha4.add ha3
    have ha10 : Integrable (fun t : ℝ => (2 * (σ ^ 2 / (2 * v)) * (ρ / v * μ i)) * t +
        (σ ^ 2 / (2 * v)) ^ 2) (gaussianReal 0 1) := ha1.add ha0
    have ha210 : Integrable (fun t : ℝ => ((ρ / v * μ i) ^ 2 - 2 * (σ ^ 2 / (2 * v)) ^ 2) * t ^ 2 +
        ((2 * (σ ^ 2 / (2 * v)) * (ρ / v * μ i)) * t + (σ ^ 2 / (2 * v)) ^ 2)) (gaussianReal 0 1) := ha2.add ha10
    have hint_sq : Integrable (fun t : ℝ => (f i t) ^ 2) (gaussianReal 0 1) := by
      rw [hexp]; exact ha43.add ha210
    refine ⟨hint_sq, ?_⟩
    rw [hexp, integral_add ha43 ha210, integral_add ha4 ha3, integral_add ha2 ha10,
      integral_add ha1 ha0,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul,
      integral_pow_four_stdGaussian,
      show (∫ t : ℝ, t ^ 3 ∂(gaussianReal 0 1)) = 0 from hsym_odd 1,
      show (∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 1)) = 1 by simpa using integral_sq_sub_gaussianReal 0 0 1,
      integral_id_gaussianReal]
    field_simp [hv.ne']
    ring
  -- Cross terms vanish by independence of coordinates under stdGauss d = Measure.pi
  have hpair : ∀ i j : Fin d,
      Integrable (fun z : Fin d → ℝ => f i (z i) * f j (z j)) (stdGauss d) ∧
      ∫ z : Fin d → ℝ, f i (z i) * f j (z j) ∂(stdGauss d) =
        if i = j then σ ^ 4 / (2 * v ^ 2) + ρ ^ 2 * (μ i) ^ 2 / v ^ 2 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hmp : MeasurePreserving (fun z : Fin d → ℝ => z i) (stdGauss d) (gaussianReal 0 1) := by
        unfold stdGauss; exact measurePreserving_eval _ i
      have hsq_eq : (fun z : Fin d → ℝ => f i (z i) * f i (z i)) = (fun t => (f i t) ^ 2) ∘ (fun z => z i) := by
        ext z; simp [sq]
      rw [hsq_eq]; simp only [↓reduceIte]
      refine ⟨hmp.integrable_comp_of_integrable (hf_sq_val i).1, ?_⟩
      have hm_eq := integral_map (μ := stdGauss d) (measurable_pi_apply i).aemeasurable
        (by unfold f; fun_prop : Continuous fun t => (f i t) ^ 2).aestronglyMeasurable
      rw [hmp.map_eq] at hm_eq
      exact hm_eq.symm.trans (hf_sq_val i).2
    · simp only [hij, ↓reduceIte]
      -- Product representation on Fin d via Integrable.fintype_prod_dep and integral_fintype_prod_eq_prod
      let g : Fin d → ℝ → ℝ := fun k t => if k = i then f i t else if k = j then f j t else 1
      have hprod_eq : (fun z : Fin d → ℝ => f i (z i) * f j (z j)) =
          fun z => ∏ k : Fin d, g k (z k) := by
        ext z
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
        have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, g k (z k) = 1 :=
          Finset.prod_eq_one fun k hk => by
            have h1 : k ≠ j := (Finset.mem_erase.mp hk).1
            have h2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [g, h1, h2]
        simp [g, Ne.symm hij, hrest]
      rw [hprod_eq]
      have hg_int : ∀ k : Fin d, Integrable (g k) (gaussianReal 0 1) := fun k => by
        dsimp only [g]; split_ifs
        · exact hf_int1 i
        · exact hf_int1 j
        · exact integrable_const 1
      unfold stdGauss
      refine ⟨Integrable.fintype_prod_dep hg_int, ?_⟩
      rw [MeasureTheory.integral_fintype_prod_eq_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hf_mean0 i])
  have hsq_expand : (fun z : Fin d → ℝ => (∑ i : Fin d, f i (z i)) ^ 2) =
      fun z => ∑ i : Fin d, ∑ j : Fin d, f i (z i) * f j (z j) := by
    ext z; rw [sq, Finset.sum_mul_sum]
  have hint_z : Integrable (fun z : Fin d → ℝ => (Real.log (densityRatio σ ρ μ (T z)) - klGauss d σ ρ μ) ^ 2)
      (stdGauss d) := by
    simp_rw [hdiff_eq]
    rw [hsq_expand]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hpair i j).1
  have hcont_sq : Continuous (fun x => (Real.log (densityRatio σ ρ μ x) - klGauss d σ ρ μ) ^ 2) :=
    (((densityRatio_continuous σ ρ μ).log fun x => (densityRatio_pos hσ hρ μ x).ne').sub
      continuous_const).pow 2
  have hint_target : Integrable (fun x => (Real.log (densityRatio σ ρ μ x) - klGauss d σ ρ μ) ^ 2)
      (targetMeasure d μ ρ) := by
    rw [← hT_map]
    exact (integrable_map_measure hcont_sq.aestronglyMeasurable hT_meas.aemeasurable).mpr hint_z
  refine ⟨hint_target, ?_⟩
  rw [← hT_map, integral_map hT_meas.aemeasurable hcont_sq.aestronglyMeasurable]
  simp_rw [hdiff_eq]
  rw [hsq_expand, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hpair i j).1]
  have hinner : ∀ i : Fin d,
      ∫ z : Fin d → ℝ, (∑ j : Fin d, f i (z i) * f j (z j)) ∂(stdGauss d) =
        σ ^ 4 / (2 * v ^ 2) + ρ ^ 2 * (μ i) ^ 2 / v ^ 2 := by
    intro i
    rw [integral_finsetSum _ fun j _ => (hpair i j).1]
    simp_rw [(hpair i _).2]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
  unfold normSq; dsimp only [v]; ring

/-- Chebyshev lower bound for large-shift `E[K|μ] / D_KL`, factored out to keep `theorem_2_part3` fast. -/
lemma agrs_large_shift_lower_bound {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    {C' δ ε : ℝ} (hC'_pos : 0 < C')
    (hL_upper : ∀ (μ : Fin d → ℝ) (k : ℕ),
      agrsLevel d σ ρ μ k ≤ C' * Real.exp (gammaRate d * (k : ℝ)))
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2) (hδ_ε : δ / gammaRate d ≤ ε / 4)
    {μ : Fin d → ℝ} {B : ℕ → Set (Fin d → ℝ)} (hB : IsCoveringEqualMass d σ ρ μ B)
    (hD_ge1 : 1 ≤ klGauss d σ ρ μ)
    (hD_var : (16 / δ ^ 3) * ((d : ℝ) * σ ^ 4 / (2 * (σ ^ 2 + ρ ^ 2) ^ 2) +
      (d : ℝ) * ρ ^ 2 / (σ ^ 2 + ρ ^ 2) + 2 * ρ ^ 2 / (σ ^ 2 + ρ ^ 2) + 1) ≤ klGauss d σ ρ μ)
    (hD_logC : 8 * (|Real.log C'| + gammaRate d + 1) / δ ≤ klGauss d σ ρ μ)
    (hD_exp : 8 * Real.log (4 / δ) / δ + 2 ≤ klGauss d σ ρ μ) :
    1 / gammaRate d - ε < expectedRuntime d σ ρ μ B / klGauss d σ ρ μ := by
  have hγ : 0 < gammaRate d := gammaRate_pos hd
  have hv : 0 < σ ^ 2 + ρ ^ 2 := by positivity
  have hD_pos : 0 < klGauss d σ ρ μ := klGauss_pos hd hσ hρ μ
  let Eset : Set (Fin d → ℝ) := { x | (1 - δ / 2) * klGauss d σ ρ μ ≤ Real.log (densityRatio σ ρ μ x) }
  have hE_meas : MeasurableSet Eset :=
    (isClosed_le continuous_const
      ((densityRatio_continuous σ ρ μ).log fun x => (densityRatio_pos hσ hρ μ x).ne')).measurableSet
  have hmom := second_central_moment_log_densityRatio hσ hρ μ
  -- Chebyshev bound: Q_μ(Esetᶜ) ≤ Var / ((δ/2) D)² ≤ δ / 4
  have hQ_compl : (targetMeasure d μ ρ Esetᶜ).toReal ≤ δ / 4 := by
    have hmarkov : (δ / 2 * klGauss d σ ρ μ) ^ 2 * (targetMeasure d μ ρ Esetᶜ).toReal ≤
        ∫ x, (Real.log (densityRatio σ ρ μ x) - klGauss d σ ρ μ) ^ 2 ∂(targetMeasure d μ ρ) := by
      have hsub_le : ∫ x in Esetᶜ, (δ / 2 * klGauss d σ ρ μ) ^ 2 ∂(targetMeasure d μ ρ) ≤
          ∫ x in Esetᶜ, (Real.log (densityRatio σ ρ μ x) - klGauss d σ ρ μ) ^ 2 ∂(targetMeasure d μ ρ) := by
        refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
          hmom.1.integrableOn hE_meas.compl fun x hx => ?_
        simp only [mem_compl_iff, Eset, Set.mem_ofPred_eq, not_le] at hx
        have hdiff : δ / 2 * klGauss d σ ρ μ < klGauss d σ ρ μ - Real.log (densityRatio σ ρ μ x) := by linarith
        have hpos : 0 < δ / 2 * klGauss d σ ρ μ := mul_pos (half_pos hδ_pos) hD_pos
        nlinarith only [hdiff, hpos]
      have hset_le : ∫ x in Esetᶜ, (Real.log (densityRatio σ ρ μ x) - klGauss d σ ρ μ) ^ 2 ∂(targetMeasure d μ ρ) ≤
          ∫ x, (Real.log (densityRatio σ ρ μ x) - klGauss d σ ρ μ) ^ 2 ∂(targetMeasure d μ ρ) :=
        setIntegral_le_integral hmom.1 (ae_of_all _ fun _ => sq_nonneg _)
      rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm] at hsub_le
      exact le_trans hsub_le hset_le
    rw [hmom.2] at hmarkov
    have hnorm_le : normSq μ ≤ 2 * (σ ^ 2 + ρ ^ 2) * klGauss d σ ρ μ + (d : ℝ) * (σ ^ 2 + ρ ^ 2) := by
      have h0 : 0 < klGauss d σ ρ 0 := klGauss_pos hd hσ hρ 0
      have hkl : klGauss d σ ρ μ = klGauss d σ ρ 0 + normSq μ / (2 * (σ ^ 2 + ρ ^ 2)) := by
        rw [klGauss_eq d hσ hρ μ, klGauss_eq d hσ hρ 0, normSq_zero, zero_div, add_zero]
      have h3 : normSq μ / (2 * (σ ^ 2 + ρ ^ 2)) ≤ klGauss d σ ρ μ := by linarith
      have h4 := (div_le_iff₀ (by positivity : 0 < 2 * (σ ^ 2 + ρ ^ 2))).mp h3
      have hdv : 0 ≤ (d : ℝ) * (σ ^ 2 + ρ ^ 2) := by positivity
      linarith
    have hvar_le : (d : ℝ) * σ ^ 4 / (2 * (σ ^ 2 + ρ ^ 2) ^ 2) + ρ ^ 2 * normSq μ / (σ ^ 2 + ρ ^ 2) ^ 2 ≤
        ((d : ℝ) * σ ^ 4 / (2 * (σ ^ 2 + ρ ^ 2) ^ 2) + (d : ℝ) * ρ ^ 2 / (σ ^ 2 + ρ ^ 2) +
          2 * ρ ^ 2 / (σ ^ 2 + ρ ^ 2) + 1) * klGauss d σ ρ μ := by
      have h1 : ρ ^ 2 * normSq μ / (σ ^ 2 + ρ ^ 2) ^ 2 ≤
          (2 * ρ ^ 2 / (σ ^ 2 + ρ ^ 2)) * klGauss d σ ρ μ + (d : ℝ) * ρ ^ 2 / (σ ^ 2 + ρ ^ 2) := by
        have := mul_le_mul_of_nonneg_left hnorm_le
          (div_nonneg (sq_nonneg ρ) (sq_nonneg (σ ^ 2 + ρ ^ 2)))
        have hrew1 : ρ ^ 2 / (σ ^ 2 + ρ ^ 2) ^ 2 * normSq μ = ρ ^ 2 * normSq μ / (σ ^ 2 + ρ ^ 2) ^ 2 := by ring
        have hrew2 : ρ ^ 2 / (σ ^ 2 + ρ ^ 2) ^ 2 *
            (2 * (σ ^ 2 + ρ ^ 2) * klGauss d σ ρ μ + (d : ℝ) * (σ ^ 2 + ρ ^ 2)) =
            (2 * ρ ^ 2 / (σ ^ 2 + ρ ^ 2)) * klGauss d σ ρ μ + (d : ℝ) * ρ ^ 2 / (σ ^ 2 + ρ ^ 2) := by
          field_simp [hv.ne']
        linarith
      have h2 : (d : ℝ) * σ ^ 4 / (2 * (σ ^ 2 + ρ ^ 2) ^ 2) + (d : ℝ) * ρ ^ 2 / (σ ^ 2 + ρ ^ 2) ≤
          ((d : ℝ) * σ ^ 4 / (2 * (σ ^ 2 + ρ ^ 2) ^ 2) + (d : ℝ) * ρ ^ 2 / (σ ^ 2 + ρ ^ 2)) *
            klGauss d σ ρ μ := by
        nlinarith only [hD_ge1, show 0 ≤ (d : ℝ) * σ ^ 4 / (2 * (σ ^ 2 + ρ ^ 2) ^ 2) +
          (d : ℝ) * ρ ^ 2 / (σ ^ 2 + ρ ^ 2) by positivity]
      have h3 : ((d : ℝ) * σ ^ 4 / (2 * (σ ^ 2 + ρ ^ 2) ^ 2) + (d : ℝ) * ρ ^ 2 / (σ ^ 2 + ρ ^ 2)) *
            klGauss d σ ρ μ + (2 * ρ ^ 2 / (σ ^ 2 + ρ ^ 2)) * klGauss d σ ρ μ + klGauss d σ ρ μ =
          ((d : ℝ) * σ ^ 4 / (2 * (σ ^ 2 + ρ ^ 2) ^ 2) + (d : ℝ) * ρ ^ 2 / (σ ^ 2 + ρ ^ 2) +
            2 * ρ ^ 2 / (σ ^ 2 + ρ ^ 2) + 1) * klGauss d σ ρ μ := by ring
      linarith only [h1, h2, h3, hD_pos]
    have hCvar_D : ((d : ℝ) * σ ^ 4 / (2 * (σ ^ 2 + ρ ^ 2) ^ 2) + (d : ℝ) * ρ ^ 2 / (σ ^ 2 + ρ ^ 2) +
        2 * ρ ^ 2 / (σ ^ 2 + ρ ^ 2) + 1) * klGauss d σ ρ μ ≤
        (δ / 4) * (δ / 2 * klGauss d σ ρ μ) ^ 2 := by
      have h1 : (d : ℝ) * σ ^ 4 / (2 * (σ ^ 2 + ρ ^ 2) ^ 2) + (d : ℝ) * ρ ^ 2 / (σ ^ 2 + ρ ^ 2) +
          2 * ρ ^ 2 / (σ ^ 2 + ρ ^ 2) + 1 ≤ (δ ^ 3 / 16) * klGauss d σ ρ μ := by
        have hmul := mul_le_mul_of_nonneg_left hD_var
          (div_nonneg (pow_nonneg hδ_pos.le 3) (by norm_num : (0 : ℝ) ≤ 16))
        have hsimp : δ ^ 3 / 16 * ((16 / δ ^ 3) * ((d : ℝ) * σ ^ 4 / (2 * (σ ^ 2 + ρ ^ 2) ^ 2) +
            (d : ℝ) * ρ ^ 2 / (σ ^ 2 + ρ ^ 2) + 2 * ρ ^ 2 / (σ ^ 2 + ρ ^ 2) + 1)) =
            (d : ℝ) * σ ^ 4 / (2 * (σ ^ 2 + ρ ^ 2) ^ 2) + (d : ℝ) * ρ ^ 2 / (σ ^ 2 + ρ ^ 2) +
            2 * ρ ^ 2 / (σ ^ 2 + ρ ^ 2) + 1 := by
          field_simp [hδ_pos.ne']
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hD_pos.le
      have h3 : (δ ^ 3 / 16) * klGauss d σ ρ μ * klGauss d σ ρ μ =
          (δ / 4) * (δ / 2 * klGauss d σ ρ μ) ^ 2 := by ring
      linarith
    have hQ_le : (δ / 2 * klGauss d σ ρ μ) ^ 2 * (targetMeasure d μ ρ Esetᶜ).toReal ≤
        (δ / 2 * klGauss d σ ρ μ) ^ 2 * (δ / 4) := by
      linarith
    exact le_of_mul_le_mul_left hQ_le (sq_pos_of_pos (mul_pos (half_pos hδ_pos) hD_pos))
  have hQ_E : 1 - δ / 4 ≤ (targetMeasure d μ ρ Eset).toReal := by
    have hsum : (targetMeasure d μ ρ Eset).toReal + (targetMeasure d μ ρ Esetᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_add_measure_compl hE_meas, measure_univ, ENNReal.toReal_one]
    linarith
  have hlogC_le : |Real.log C'| ≤ (δ / 8) * klGauss d σ ρ μ := by
    have h1 : 8 * |Real.log C'| / δ ≤ klGauss d σ ρ μ := le_trans
      (div_le_div_of_nonneg_right (by linarith [hγ]) hδ_pos.le) hD_logC
    have h2 := (div_le_iff₀ hδ_pos).mp h1
    linarith
  have hexp_le : Real.exp (-(δ / 2) * klGauss d σ ρ μ) ≤ δ / 4 := by
    have hlog4_pos : 0 < Real.log (4 / δ) := Real.log_pos (by
      rw [one_lt_div hδ_pos]; linarith)
    have h1 : Real.log (4 / δ) ≤ (δ / 2) * klGauss d σ ρ μ := by
      have hdiv : 8 * Real.log (4 / δ) / δ ≤ klGauss d σ ρ μ := by linarith
      have h2 := (div_le_iff₀ hδ_pos).mp hdiv
      linarith
    calc Real.exp (-(δ / 2) * klGauss d σ ρ μ)
        ≤ Real.exp (-Real.log (4 / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (4 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ / 4 := by field_simp [hδ_pos.ne']
  -- Choose k₀ = ⌊((1 - δ) D - ln C') / γ_d⌋
  let k₀ : ℕ := Nat.floor (((1 - δ) * klGauss d σ ρ μ - Real.log C') / gammaRate d)
  -- Equation (2.8): S_{k+1}^μ ≥ (1 - δ/2) for all k ≤ k₀
  have hS_lower : ∀ k : ℕ, k ≤ k₀ → 1 - δ / 2 ≤ agrsSurvival d σ ρ μ (k + 1) := by
    intro k hk
    have hk_real : (k : ℝ) ≤ ((1 - δ) * klGauss d σ ρ μ - Real.log C') / gammaRate d := by
      have hnn : 0 ≤ ((1 - δ) * klGauss d σ ρ μ - Real.log C') / gammaRate d := by
        refine div_nonneg ?_ hγ.le
        have hle := (abs_le.mp hlogC_le).2
        nlinarith only [hδ_le, hD_pos, hle]
      exact le_trans (Nat.cast_le.mpr hk) (Nat.floor_le hnn)
    have hL_le : agrsLevel d σ ρ μ k ≤ Real.exp ((1 - δ) * klGauss d σ ρ μ) := by
      calc agrsLevel d σ ρ μ k
          ≤ C' * Real.exp (gammaRate d * (k : ℝ)) := hL_upper μ k
        _ ≤ C' * Real.exp ((1 - δ) * klGauss d σ ρ μ - Real.log C') := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC'_pos.le
            have := (le_div_iff₀ hγ).mp hk_real; linarith
        _ = Real.exp ((1 - δ) * klGauss d σ ρ μ) := by
            rw [Real.exp_sub, Real.exp_log hC'_pos]; field_simp [hC'_pos.ne']
    have hE_sub : Eset ⊆ superlevelSet d σ ρ μ (agrsLevel d σ ρ μ k) := by
      intro x hx
      have hrx : Real.exp ((1 - δ / 2) * klGauss d σ ρ μ) ≤ densityRatio σ ρ μ x := by
        rw [← Real.exp_log (densityRatio_pos hσ hρ μ x)]
        exact Real.exp_le_exp.mpr hx
      have hexp_lt : Real.exp ((1 - δ) * klGauss d σ ρ μ) ≤ Real.exp ((1 - δ / 2) * klGauss d σ ρ μ) :=
        Real.exp_le_exp.mpr (by nlinarith only [hδ_pos, hD_pos])
      exact le_trans hL_le (le_trans hexp_lt hrx)
    have hH_meas : MeasurableSet (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ k)) :=
      (isClosed_le continuous_const (by unfold densityRatio normSq; fun_prop)).measurableSet
    have hdiff_nn : 0 ≤ (targetMeasure d μ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ k) \ Eset)).toReal -
        agrsLevel d σ ρ μ k *
          (proposalMeasure d σ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ k) \ Eset)).toReal := by
      have hQ_ge : ENNReal.ofReal (agrsLevel d σ ρ μ k) *
          proposalMeasure d σ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ k) \ Eset) ≤
          targetMeasure d μ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ k) \ Eset) := by
        rw [targetMeasure_eq_withDensity_proposalMeasure d hσ hρ μ,
          withDensity_apply _ (hH_meas.diff hE_meas), ← setLIntegral_const]
        exact lintegral_mono_ae
          (ae_restrict_of_forall_mem (hH_meas.diff hE_meas) fun x hx =>
            ENNReal.ofReal_le_ofReal hx.1)
      have hr := ENNReal.toReal_mono (measure_ne_top _ _) hQ_ge
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (agrsLevel_nonneg hd hσ hρ μ k)] at hr
      linarith
    have hsplit_M : ∀ M : Measure (Fin d → ℝ), IsFiniteMeasure M →
        (M (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ k))).toReal =
          (M Eset).toReal +
          (M (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ k) \ Eset)).toReal := fun M _ => by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ← measure_union disjoint_sdiff_self_right (hH_meas.diff hE_meas),
        union_sdiff_cancel hE_sub]
    have hPE_le : Real.exp ((1 - δ / 2) * klGauss d σ ρ μ) * (proposalMeasure d σ ρ Eset).toReal ≤
        (targetMeasure d μ ρ Eset).toReal := by
      have hQ_ge : ENNReal.ofReal (Real.exp ((1 - δ / 2) * klGauss d σ ρ μ)) * proposalMeasure d σ ρ Eset ≤
          targetMeasure d μ ρ Eset := by
        rw [targetMeasure_eq_withDensity_proposalMeasure d hσ hρ μ,
          withDensity_apply _ hE_meas, ← setLIntegral_const]
        exact lintegral_mono_ae
          (ae_restrict_of_forall_mem hE_meas fun x hx => ENNReal.ofReal_le_ofReal (by
            rw [← Real.exp_log (densityRatio_pos hσ hρ μ x)]
            exact Real.exp_le_exp.mpr hx))
      have hr := ENNReal.toReal_mono (measure_ne_top _ _) hQ_ge
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hr
    have hLP_le : agrsLevel d σ ρ μ k * (proposalMeasure d σ ρ Eset).toReal ≤
        Real.exp (-(δ / 2) * klGauss d σ ρ μ) * (targetMeasure d μ ρ Eset).toReal := by
      have h1 : agrsLevel d σ ρ μ k * (proposalMeasure d σ ρ Eset).toReal ≤
          Real.exp ((1 - δ) * klGauss d σ ρ μ) * (proposalMeasure d σ ρ Eset).toReal :=
        mul_le_mul_of_nonneg_right hL_le ENNReal.toReal_nonneg
      have h2 : Real.exp ((1 - δ) * klGauss d σ ρ μ) =
          Real.exp (-(δ / 2) * klGauss d σ ρ μ) * Real.exp ((1 - δ / 2) * klGauss d σ ρ μ) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 := mul_le_mul_of_nonneg_left hPE_le (Real.exp_pos (-(δ / 2) * klGauss d σ ρ μ)).le
      rw [h2, mul_assoc] at h1
      exact le_trans h1 h3
    have hS_ge_E : (1 - Real.exp (-(δ / 2) * klGauss d σ ρ μ)) * (targetMeasure d μ ρ Eset).toReal ≤
        agrsSurvival d σ ρ μ (k + 1) := by
      simp only [agrsSurvival, survivalAt]
      rw [hsplit_M (targetMeasure d μ ρ) inferInstance, hsplit_M (proposalMeasure d σ ρ) inferInstance]
      linarith
    have h1 : (1 - δ / 4) * (1 - δ / 4) ≤
        (1 - Real.exp (-(δ / 2) * klGauss d σ ρ μ)) * (targetMeasure d μ ρ Eset).toReal :=
      mul_le_mul (by linarith) hQ_E (by linarith) (by linarith)
    have hsq : 1 - δ / 2 ≤ (1 - δ / 4) * (1 - δ / 4) := by nlinarith only [sq_nonneg (δ / 4)]
    linarith only [hsq, h1, hS_ge_E]
  -- Sum survival probabilities S_{j+1}^μ over j = 0 .. k₀
  have hrt := expectedRuntime_eq_tsum_survival hd hσ hρ μ hB
  have hsum_le : ∑ j ∈ Finset.range (k₀ + 1), agrsSurvival d σ ρ μ (j + 1) ≤
      expectedRuntime d σ ρ μ B := by
    rw [hrt.2]
    exact hrt.1.sum_le_tsum (Finset.range (k₀ + 1)) fun j _ => (agrsSurvival_pos hd hσ hρ μ j).le
  have hsum_ge : ((k₀ + 1 : ℕ) : ℝ) * (1 - δ / 2) ≤
      ∑ j ∈ Finset.range (k₀ + 1), agrsSurvival d σ ρ μ (j + 1) := by
    have h := Finset.sum_le_sum (s := Finset.range (k₀ + 1))
      (f := fun _ => 1 - δ / 2) (g := fun j => agrsSurvival d σ ρ μ (j + 1))
      fun j hj => hS_lower j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    exact h
  have hk0_gt : ((1 - δ) * klGauss d σ ρ μ - Real.log C') / gammaRate d < ((k₀ + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  have hE_gt : (((1 - δ) * klGauss d σ ρ μ - Real.log C') / gammaRate d) * (1 - δ / 2) <
      expectedRuntime d σ ρ μ B :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hk0_gt (by linarith)) (le_trans hsum_ge hsum_le)
  have hnum_ge : (1 - 9 * δ / 8) * klGauss d σ ρ μ ≤ (1 - δ) * klGauss d σ ρ μ - Real.log C' := by
    have hle := (abs_le.mp hlogC_le).2; linarith
  have hprod_ge : (1 - 2 * δ) * klGauss d σ ρ μ ≤
      ((1 - δ) * klGauss d σ ρ μ - Real.log C') * (1 - δ / 2) := by
    have h2 : (1 - 2 * δ) ≤ (1 - 9 * δ / 8) * (1 - δ / 2) := by nlinarith only [hδ_pos, hδ_le]
    calc (1 - 2 * δ) * klGauss d σ ρ μ
        ≤ ((1 - 9 * δ / 8) * (1 - δ / 2)) * klGauss d σ ρ μ :=
          mul_le_mul_of_nonneg_right h2 hD_pos.le
      _ = ((1 - 9 * δ / 8) * klGauss d σ ρ μ) * (1 - δ / 2) := by ring
      _ ≤ ((1 - δ) * klGauss d σ ρ μ - Real.log C') * (1 - δ / 2) :=
          mul_le_mul_of_nonneg_right hnum_ge (by linarith)
  have hdiv_gt : (1 - 2 * δ) / gammaRate d < expectedRuntime d σ ρ μ B / klGauss d σ ρ μ := by
    rw [lt_div_iff₀ hD_pos]
    calc (1 - 2 * δ) / gammaRate d * klGauss d σ ρ μ
        = (1 - 2 * δ) * klGauss d σ ρ μ / gammaRate d := by ring
      _ ≤ ((1 - δ) * klGauss d σ ρ μ - Real.log C') * (1 - δ / 2) / gammaRate d :=
          div_le_div_of_nonneg_right hprod_ge hγ.le
      _ = (((1 - δ) * klGauss d σ ρ μ - Real.log C') / gammaRate d) * (1 - δ / 2) := by ring
      _ < expectedRuntime d σ ρ μ B := hE_gt
  have hrew : (1 - 2 * δ) / gammaRate d = 1 / gammaRate d - 2 * (δ / gammaRate d) := by ring
  linarith only [hdiv_gt, hrew, hδ_ε, div_pos hδ_pos hγ]

/-- Monotonicity, `d = 1` value, and limit of `1 / gammaRate (n + 1)`. -/
lemma gammaRate_inv_properties :
    StrictAnti (fun n : ℕ => 1 / gammaRate (n + 1)) ∧
    1 / gammaRate 1 = 2 / Real.log 3 ∧
    Tendsto (fun n : ℕ => 1 / gammaRate (n + 1)) atTop (nhds 1) := by
  have h1 : 1 / gammaRate 1 = 2 / Real.log 3 := by
    unfold gammaRate; norm_num; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne']
  have hstrict_gamma : StrictMono (fun n : ℕ => gammaRate (n + 1)) := by
    let g : ℝ → ℝ := fun x => Real.log (1 + 2 * x) / (2 * x)
    have hg_anti : StrictAntiOn g (Ioi (0 : ℝ)) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ fun x hx => ?_
      · intro x hx
        have hx0 : 0 < x := hx
        have h12 : 0 < 1 + 2 * x := by linarith
        have h2x : 0 < 2 * x := by linarith
        dsimp only [g]
        exact (((by fun_prop : ContinuousAt (fun t : ℝ => 1 + 2 * t) x).log h12.ne').div
          (by fun_prop : ContinuousAt (fun t : ℝ => 2 * t) x) h2x.ne').continuousWithinAt
      · rw [interior_Ioi] at hx
        have hx0 : 0 < x := hx
        have h12 : 0 < 1 + 2 * x := by linarith
        have h2x : 0 < 2 * x := by linarith
        have hd0 : HasDerivAt (fun t : ℝ => 1 + 2 * t) (2 * 1) x :=
          ((hasDerivAt_id' x).const_mul (2 : ℝ)).const_add (1 : ℝ)
        rw [mul_one] at hd0
        have hd1 : HasDerivAt (fun t : ℝ => Real.log (1 + 2 * t)) (2 / (1 + 2 * x)) x :=
          hd0.log h12.ne'
        have hd2 : HasDerivAt (fun t => 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
        have hdiv := hd1.div hd2 h2x.ne'
        have hfg : ((fun t => Real.log (1 + 2 * t)) / fun t => 2 * t) = g := rfl
        rw [hfg] at hdiv
        rw [hdiv.deriv]
        have hnum : (2 / (1 + 2 * x) * (2 * x) - Real.log (1 + 2 * x) * 2) < 0 := by
          have hlog_gt : 2 * x / (1 + 2 * x) < Real.log (1 + 2 * x) := by
            have h := Real.log_lt_sub_one_of_pos (div_pos zero_lt_one h12)
              (by rw [ne_eq, div_eq_one_iff_eq h12.ne']; linarith)
            rw [Real.log_div one_ne_zero h12.ne', Real.log_one, zero_sub] at h
            have hrew : 1 - 1 / (1 + 2 * x) = 2 * x / (1 + 2 * x) := by
              field_simp [h12.ne']; ring
            linarith
          have hsimp : 2 / (1 + 2 * x) * (2 * x) = 2 * (2 * x / (1 + 2 * x)) := by ring
          linarith
        exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos h2x)
    intro m n hmn
    have hm : 0 < 1 / ((m + 1 : ℕ) : ℝ) := by positivity
    have hn : 0 < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    have hlt : 1 / ((n + 1 : ℕ) : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) :=
      one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.succ_lt_succ hmn)
    have hga := hg_anti hn hm hlt
    have heq : ∀ k : ℕ, gammaRate (k + 1) = g (1 / ((k + 1 : ℕ) : ℝ)) := by
      intro k; unfold gammaRate; dsimp only [g]
      have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hk]
    dsimp only
    rwa [heq m, heq n]
  have hanti : StrictAnti (fun n : ℕ => 1 / gammaRate (n + 1)) := fun m n hmn =>
    one_div_lt_one_div_of_lt (gammaRate_pos (by omega)) (hstrict_gamma hmn)
  have htend_gamma : Tendsto (fun n : ℕ => gammaRate (n + 1)) atTop (nhds 1) := by
    have hderiv1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) 1 0 := by
      have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id 0)).log (by norm_num)
      simpa using h
    have hslope : Tendsto (fun u : ℝ => Real.log (1 + u) / u) (𝓝[≠] 0) (nhds 1) := by
      have h := hasDerivAt_iff_tendsto_slope_zero.mp hderiv1
      simpa [smul_eq_mul, div_eq_inv_mul] using h
    have hu_tend : Tendsto (fun n : ℕ => 2 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)),
        Eventually.of_forall fun n => (by positivity : (0 : ℝ) < 2 / ((n + 1 : ℕ) : ℝ)).ne'⟩
    have hcomp := hslope.comp hu_tend
    refine hcomp.congr fun n => ?_
    dsimp only [Function.comp_apply]
    unfold gammaRate
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hn]
  have htend : Tendsto (fun n : ℕ => 1 / gammaRate (n + 1)) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div htend_gamma one_ne_zero
    rw [div_one] at h
    exact h
  exact ⟨hanti, h1, htend⟩

/-- **Theorem 2(3):** Sharp large-shift asymptotic slope `lim_{‖μ‖→∞} E[K|μ]/D_KL = 1 / γ_d`,
strict monotonicity `StrictAnti (fun n => 1 / gammaRate (n + 1))`, `1 / γ₁ = 2 / ln 3`, and limit `1`. -/
theorem theorem_2_part3 {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ (μ : Fin d → ℝ) (B : ℕ → Set (Fin d → ℝ)),
      IsCoveringEqualMass d σ ρ μ B → M ≤ normSq μ →
      |expectedRuntime d σ ρ μ B / klGauss d σ ρ μ - 1 / gammaRate d| < ε) ∧
    StrictAnti (fun n : ℕ => 1 / gammaRate (n + 1)) ∧
    1 / gammaRate 1 = 2 / Real.log 3 ∧
    Tendsto (fun n : ℕ => 1 / gammaRate (n + 1)) atTop (nhds 1) := by
  have hγ : 0 < gammaRate d := gammaRate_pos hd
  have hlim : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ (μ : Fin d → ℝ) (B : ℕ → Set (Fin d → ℝ)),
      IsCoveringEqualMass d σ ρ μ B → M ≤ normSq μ →
      |expectedRuntime d σ ρ μ B / klGauss d σ ρ μ - 1 / gammaRate d| < ε := by
    intro ε hε
    obtain ⟨C', hC'_pos, hL_upper⟩ := exists_agrsLevel_exp_upper hd hσ hρ
    set δ : ℝ := min (1 / 2) (ε * gammaRate d / 4)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_ε : δ / gammaRate d ≤ ε / 4 := by
      rw [div_le_iff₀ hγ]
      have := min_le_right (1 / 2) (ε * gammaRate d / 4)
      linarith
    set v : ℝ := σ ^ 2 + ρ ^ 2
    have hv : 0 < v := by dsimp [v]; positivity
    set C_aff : ℝ := 3 + (1 + Real.exp (-1) + max (Real.log (ballConst d)) 0) / gammaRate d
    have hC_aff_pos : 0 < C_aff := by dsimp [C_aff]; positivity
    set C_var : ℝ := (d : ℝ) * σ ^ 4 / (2 * v ^ 2) + (d : ℝ) * ρ ^ 2 / v + 2 * ρ ^ 2 / v + 1
    set D_min : ℝ := max (C_aff / ε + 1)
      (max ((16 / (δ ^ 3)) * C_var)
        (max (8 * (|Real.log C'| + gammaRate d + 1) / δ) (8 * Real.log (4 / δ) / δ + 2)))
    set M : ℝ := 2 * v * (D_min + (d : ℝ) / 2)
    refine ⟨M, fun μ B hB hμM => ?_⟩
    have hD_pos : 0 < klGauss d σ ρ μ := klGauss_pos hd hσ hρ μ
    have hD_ge : D_min ≤ klGauss d σ ρ μ := by
      have h0 : 0 < klGauss d σ ρ 0 := klGauss_pos hd hσ hρ 0
      have hkl : klGauss d σ ρ μ = klGauss d σ ρ 0 + normSq μ / (2 * v) := by
        dsimp only [v]
        rw [klGauss_eq d hσ hρ μ, klGauss_eq d hσ hρ 0, normSq_zero, zero_div, add_zero]
      have h3 : D_min + (d : ℝ) / 2 ≤ normSq μ / (2 * v) := by
        rw [le_div_iff₀ (by positivity : 0 < 2 * v)]; dsimp [M] at hμM; linarith
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
      linarith
    have hupper : expectedRuntime d σ ρ μ B / klGauss d σ ρ μ - 1 / gammaRate d < ε := by
      have h2 := (theorem_2_part2 hd hσ hρ).1 μ B hB
      have hdiv := div_le_div_of_nonneg_right h2 hD_pos.le
      have hrew : ((1 / gammaRate d) * klGauss d σ ρ μ + C_aff) / klGauss d σ ρ μ =
          1 / gammaRate d + C_aff / klGauss d σ ρ μ := by
        field_simp [hD_pos.ne']
      have hD_gt : C_aff / ε < klGauss d σ ρ μ :=
        lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) hD_ge)
      have hC_lt : C_aff / klGauss d σ ρ μ < ε := (div_lt_iff₀ hD_pos).mpr (by
        have := (div_lt_iff₀ hε).mp hD_gt; linarith)
      have h2' : expectedRuntime d σ ρ μ B / klGauss d σ ρ μ ≤
          ((1 / gammaRate d) * klGauss d σ ρ μ + C_aff) / klGauss d σ ρ μ := by
        dsimp only [C_aff] at hdiv ⊢
        simpa [add_assoc] using hdiv
      linarith
    have hD_ge1 : 1 ≤ klGauss d σ ρ μ :=
      le_trans (by linarith [div_pos hC_aff_pos hε]) (le_trans (le_max_left _ _) hD_ge)
    have hD_var : (16 / δ ^ 3) * C_var ≤ klGauss d σ ρ μ :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD_ge
    have hD_logC : 8 * (|Real.log C'| + gammaRate d + 1) / δ ≤ klGauss d σ ρ μ :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hD_ge
    have hD_exp : 8 * Real.log (4 / δ) / δ + 2 ≤ klGauss d σ ρ μ :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hD_ge
    have hlower := agrs_large_shift_lower_bound hd hσ hρ hC'_pos hL_upper hδ_pos hδ_le hδ_ε hB
      hD_ge1 hD_var hD_logC hD_exp
    rw [abs_lt]; constructor <;> linarith
  have hgp := gammaRate_inv_properties
  exact ⟨hlim, hgp.1, hgp.2.1, hgp.2.2⟩

end GaussianAGRS
