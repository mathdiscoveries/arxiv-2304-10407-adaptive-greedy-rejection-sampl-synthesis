/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GaussianAGRS.AlgorithmCore

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Uniform Two-Sided Iterated-Logarithm Runtime Law in 1D Gaussian AGRS

Proves:
1. Scaled 1D recursion `y_{k+1} = G_t(y_k)` (Eqs. 3.1–3.2), Lemma 3.1 (monotonicity of `G_t`,
   quadratic lower bound for `0 < y ≤ 1`, crossover `y_J ∈ (1/√2, 2]`, and uniform
   post-crossover mass bounds Eq. 3.3).
2. **Theorem 3(1):** `log*(1/t) - 2 ≤ J(t) ≤ log*(1/t) + 1`.
3. Lemma 3.2 (exact accepted-layer `(X, U)` coupling and universal level bounds Eqs. 3.4–3.5).
4. Lemma 3.3 (fixed-mean two-sided concentration of `K` around `J(t)`, Eq. 3.6).
5. **Theorem 3(2)–(4):** pointwise iterated-logarithm runtime law, Gaussian-prior average-case
   `log*(e^I)` law, exact `E[K|μ]/D_KL` ratio classification, and small-KL lower barrier as `t ↑ 1`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace GaussianAGRS

/-! ### 1D Parameter Identities and Scaled Recursion (Eqs. 3.1–3.2) -/

lemma snrRatio_eq_noiseRatio {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    snrRatio σ ρ = (1 - (noiseRatio σ ρ) ^ 2) / (noiseRatio σ ρ) ^ 2 := by
  have h1 := one_add_snrRatio_eq_inv_noiseRatio_sq hσ hρ
  rw [inv_pow, ← one_div] at h1
  have ht : (noiseRatio σ ρ) ^ 2 ≠ 0 := (sq_pos_of_pos (noiseRatio_pos hσ hρ)).ne'
  rw [sub_div, div_self ht]
  linarith

lemma mutualInfo_one_eq_log_inv_noiseRatio {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    mutualInfo 1 σ ρ = Real.log (1 / noiseRatio σ ρ) := by
  unfold mutualInfo
  rw [one_add_snrRatio_eq_inv_noiseRatio_sq hσ hρ, Real.log_pow, ← one_div]
  push_cast
  ring

lemma exp_mutualInfo_one {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    Real.exp (mutualInfo 1 σ ρ) = 1 / noiseRatio σ ρ := by
  rw [mutualInfo_one_eq_log_inv_noiseRatio hσ hρ,
    Real.exp_log (div_pos one_pos (noiseRatio_pos hσ hρ))]

lemma klGauss_one_eq_noiseRatio {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (μ : Fin 1 → ℝ) :
    klGauss 1 σ ρ μ =
      Real.log (1 / noiseRatio σ ρ) +
        (normSq μ / (σ ^ 2 + ρ ^ 2) - (1 - (noiseRatio σ ρ) ^ 2)) / 2 := by
  rw [klGauss_eq 1 hσ hρ μ]
  have hI : ((1 : ℕ) : ℝ) / 2 * Real.log (1 + snrRatio σ ρ) = Real.log (1 / noiseRatio σ ρ) := by
    simpa [mutualInfo] using mutualInfo_one_eq_log_inv_noiseRatio hσ hρ
  have hratio : snrRatio σ ρ / (1 + snrRatio σ ρ) = 1 - (noiseRatio σ ρ) ^ 2 := by
    rw [one_sub_noiseRatio_sq hσ hρ]; unfold snrRatio
    field_simp [(sq_pos_of_pos hρ).ne', (by positivity : σ ^ 2 + ρ ^ 2 ≠ 0)]
    ring
  rw [mul_sub, hI, hratio]
  push_cast
  field_simp [(by positivity : σ ^ 2 + ρ ^ 2 ≠ 0)]
  ring

lemma radialPrefactor_one : radialPrefactor 1 = Real.sqrt (2 / Real.pi) := by
  unfold radialPrefactor
  have h1 : ((1 : ℕ) : ℝ) / 2 = 1 / 2 := by norm_num
  rw [h1, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [Real.sqrt_div zero_le_two]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  field_simp [h2.ne', hpi.ne']
  linarith

lemma refMass_one_eq_integral {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) {k : ℕ} (hk : 1 ≤ k) :
    refMass 1 σ ρ k =
      Real.sqrt (2 / Real.pi) *
        ∫ u in (0 : ℝ)..(refNormRadius 1 σ ρ k), Real.exp (-u ^ 2 / 2) := by
  rw [refMass_eq_integral le_rfl hσ hρ hk, radialPrefactor_one]
  simp

lemma denInt_pos {y : ℝ} (hy : 0 < y) : 0 < denInt y := by
  unfold denInt
  have hmin : y * Real.exp (-y ^ 2 / 2) ≤ ∫ u in (0 : ℝ)..y, Real.exp (-u ^ 2 / 2) := by
    have hc : ∫ _u in (0 : ℝ)..y, Real.exp (-y ^ 2 / 2) = y * Real.exp (-y ^ 2 / 2) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [← hc]
    exact intervalIntegral.integral_mono_on hy.le (continuous_const.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu =>
        Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2])
  exact lt_of_lt_of_le (mul_pos hy (Real.exp_pos _)) hmin

lemma numInt_gt_denInt {t y : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hy : 0 < y) :
    denInt y < numInt t y := by
  unfold numInt denInt
  rw [← sub_pos, ← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  let g : ℝ → ℝ := fun u => Real.exp (-(t * u) ^ 2 / 2) - Real.exp (-u ^ 2 / 2)
  have hg_cont : Continuous g := by unfold g; fun_prop
  have hg_nn : ∀ u ∈ Icc (0 : ℝ) y, 0 ≤ g u := fun u hu => by
    dsimp only [g]
    have h1 : -u ^ 2 / 2 ≤ -(t * u) ^ 2 / 2 := by
      have : t ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg u]
    linarith [Real.exp_le_exp.mpr h1]
  have hg_mid : 0 < g (y / 2) := by
    dsimp only [g]
    have h1 : -(y / 2) ^ 2 / 2 < -(t * (y / 2)) ^ 2 / 2 := by
      have : t ^ 2 < 1 := by nlinarith
      have : 0 < (y / 2) ^ 2 := by positivity
      nlinarith
    linarith [Real.exp_lt_exp.mpr h1]
  rw [intervalIntegral.integral_of_le hy.le, integral_Ioc_eq_integral_Ioo]
  have hnhds : { u | g (y / 2) / 2 < g u } ∈ 𝓝 (y / 2) :=
    hg_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hg_mid))
  rcases Metric.mem_nhds_iff.mp
      (Filter.inter_mem hnhds ((isOpen_Ioo (a := (0 : ℝ)) (b := y)).mem_nhds ⟨by linarith, by linarith⟩))
    with ⟨δ, hδ, hball⟩
  let a := y / 2 - δ / 2
  let b := y / 2 + δ / 2
  have hsub : Icc a b ⊆ Ioo (0 : ℝ) y := fun u hu => by
    dsimp only [a, b] at hu
    have hdist : dist u (y / 2) < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]
    exact (hball hdist).2
  have hlow : ∀ u ∈ Icc a b, g (y / 2) / 2 ≤ g u := fun u hu => by
    dsimp only [a, b] at hu
    have hdist : dist u (y / 2) < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]
    exact (hball hdist).1.le
  have h1 : ∫ _u in Icc a b, (g (y / 2) / 2) ≤ ∫ u in Icc a b, g u :=
    setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
      hg_cont.integrableOn_Icc measurableSet_Icc hlow
  have h2 : ∫ u in Icc a b, g u ≤ ∫ u in Ioo (0 : ℝ) y, g u :=
    setIntegral_mono_set (hg_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => hg_nn u ⟨hu.1.le, hu.2.le⟩)
      (Eventually.of_forall hsub)
  have hval : ∫ _u in Icc a b, (g (y / 2) / 2) = δ * (g (y / 2) / 2) := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc,
      show b - a = δ by dsimp [a, b]; ring, ENNReal.toReal_ofReal hδ.le, smul_eq_mul]
  linarith [mul_pos hδ (half_pos hg_mid)]

lemma numInt_pos {t y : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hy : 0 < y) : 0 < numInt t y :=
  lt_trans (denInt_pos hy) (numInt_gt_denInt ht0 ht1 hy)

lemma denInt_lt_sqrt_pi_div_two {y : ℝ} (hy : 0 < y) : denInt y < Real.sqrt (Real.pi / 2) := by
  unfold denInt
  rw [intervalIntegral.integral_of_le hy.le]
  have hint_all : Integrable (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hint_eq : (fun u : ℝ => Real.exp (-u ^ 2 / 2)) = fun u => Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
    ext u; congr 1; ring
  rw [hint_eq]
  have hhalf : ∫ u in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * u ^ 2) = Real.sqrt (Real.pi / 2) := by
    have hfull : ∫ u : ℝ, Real.exp (-(1 / 2 : ℝ) * u ^ 2) = Real.sqrt (2 * Real.pi) := by
      have h := integral_gaussian (1 / 2 : ℝ)
      rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring] at h
      exact h
    have hsplit : ∫ u : ℝ, Real.exp (-(1 / 2 : ℝ) * u ^ 2) =
        (∫ u in Iio (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * u ^ 2)) +
        (∫ u in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * u ^ 2)) := by
      have hunion : Iio (0 : ℝ) ∪ Ioi 0 =ᵐ[volume] Set.univ := by
        have hc : Iio (0 : ℝ) ∪ Ioi 0 = ({0} : Set ℝ)ᶜ := by
          ext u; simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
          exact (ne_iff_lt_or_gt (a := u) (b := 0)).symm
        rw [hc]; exact ae_eq_univ.mpr (by simp)
      have h1 : ∫ u in Iio (0 : ℝ) ∪ Ioi 0, Real.exp (-(1 / 2 : ℝ) * u ^ 2) =
          (∫ u in Iio (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * u ^ 2)) +
          (∫ u in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * u ^ 2)) :=
        setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm h1 h2) measurableSet_Ioi
          hint_all.integrableOn hint_all.integrableOn
      rw [← setIntegral_univ, ← setIntegral_congr_set hunion, h1]
    have hsym : ∫ u in Iio (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * u ^ 2) =
        ∫ u in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
        ← integral_neg_eq_self]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp only
      have hm : -u ∈ Iio (0 : ℝ) ↔ u ∈ Ioi 0 := by simp
      by_cases hu : u ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem (hm.mpr hu), indicator_of_mem hu, neg_sq]
      · rw [indicator_of_notMem (mt hm.mp hu), indicator_of_notMem hu]
    rw [hsplit, hsym, ← two_mul] at hfull
    have hsqrt : Real.sqrt (2 * Real.pi) / 2 = Real.sqrt (Real.pi / 2) := by
      rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul zero_le_two]
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
      linarith
    linarith
  rw [← hhalf]
  have hsplit_y : ∫ u in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * u ^ 2) =
      (∫ u in Ioc (0 : ℝ) y, Real.exp (-(1 / 2 : ℝ) * u ^ 2)) +
      (∫ u in Ioi y, Real.exp (-(1 / 2 : ℝ) * u ^ 2)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hy.le]
    exact setIntegral_union (s := Ioc (0 : ℝ) y) (t := Ioi y)
      (Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2)
      measurableSet_Ioi hint_all.integrableOn hint_all.integrableOn
  have htail_pos : 0 < ∫ u in Ioi y, Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
    have h1 : ∫ u in Icc (y + 1) (y + 2), Real.exp (-(1 / 2 : ℝ) * (y + 2) ^ 2) ≤
        ∫ u in Icc (y + 1) (y + 2), Real.exp (-(1 / 2 : ℝ) * u ^ 2) :=
      setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        hint_all.integrableOn measurableSet_Icc fun u hu =>
          Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2])
    have h2 : ∫ u in Icc (y + 1) (y + 2), Real.exp (-(1 / 2 : ℝ) * u ^ 2) ≤
        ∫ u in Ioi y, Real.exp (-(1 / 2 : ℝ) * u ^ 2) :=
      setIntegral_mono_set hint_all.integrableOn (ae_of_all _ fun _ => (Real.exp_pos _).le)
        (Eventually.of_forall fun u hu => show y < u by linarith [hu.1])
    have hval : ∫ _u in Icc (y + 1) (y + 2), Real.exp (-(1 / 2 : ℝ) * (y + 2) ^ 2) =
        Real.exp (-(1 / 2 : ℝ) * (y + 2) ^ 2) := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc,
        show (y + 2) - (y + 1) = 1 by ring, ENNReal.toReal_ofReal zero_le_one, one_smul]
    linarith [Real.exp_pos (-(1 / 2 : ℝ) * (y + 2) ^ 2)]
  linarith

lemma scaledStep_sq {t y : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hy : 0 < y) :
    (scaledStep t y) ^ 2 = (2 / (1 - t ^ 2)) * Real.log (numInt t y / denInt y) := by
  unfold scaledStep
  have hlog : 0 < Real.log (numInt t y / denInt y) :=
    Real.log_pos ((one_lt_div (denInt_pos hy)).mpr (numInt_gt_denInt ht0 ht1 hy))
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  exact Real.sq_sqrt (mul_nonneg (by positivity) hlog.le)

lemma scaledStep_pos {t y : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hy : 0 < y) : 0 < scaledStep t y := by
  unfold scaledStep
  have hlog : 0 < Real.log (numInt t y / denInt y) :=
    Real.log_pos ((one_lt_div (denInt_pos hy)).mpr (numInt_gt_denInt ht0 ht1 hy))
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  exact Real.sqrt_pos.mpr (mul_pos (by positivity) hlog)

/-- Equation (3.1): Exact formula for `y₁² = W₁` and bounds `y₁ > 1`, `R₁ < 1`. -/
lemma scaledRad_one_sq {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    (scaledRad σ ρ 1) ^ 2 = 2 * Real.log (1 / noiseRatio σ ρ) / (1 - (noiseRatio σ ρ) ^ 2) ∧
    1 < (scaledRad σ ρ 1) ^ 2 ∧
    refNormRadius 1 σ ρ 1 < 1 := by
  have ht0 := noiseRatio_pos hσ hρ
  have ht1 := noiseRatio_lt_one hσ hρ
  have hR1 := refNormRadius_one_sq le_rfl hσ hρ
  have h1 : (scaledRad σ ρ 1) ^ 2 =
      2 * Real.log (1 / noiseRatio σ ρ) / (1 - (noiseRatio σ ρ) ^ 2) := by
    unfold scaledRad
    rw [div_pow, hR1.1, one_add_snrRatio_eq_inv_noiseRatio_sq hσ hρ, snrRatio_eq_noiseRatio hσ hρ,
      Real.log_pow, ← one_div]
    have h1t : 1 - (noiseRatio σ ρ) ^ 2 ≠ 0 := by nlinarith
    have ht2 : (noiseRatio σ ρ) ^ 2 ≠ 0 := (sq_pos_of_pos ht0).ne'
    norm_num
    field_simp [h1t, ht2]
  have hgt1 : 1 < (scaledRad σ ρ 1) ^ 2 := by
    rw [h1, one_lt_div (by nlinarith : 0 < 1 - (noiseRatio σ ρ) ^ 2)]
    have hlog := Real.log_lt_sub_one_of_pos (sq_pos_of_pos ht0) (by nlinarith)
    have h2 : Real.log ((noiseRatio σ ρ) ^ 2) = -2 * Real.log (1 / noiseRatio σ ρ) := by
      rw [Real.log_pow, Real.log_div one_ne_zero ht0.ne', Real.log_one, zero_sub]; ring
    linarith
  have hR1_lt : refNormRadius 1 σ ρ 1 < 1 := by
    have hpos := refNormRadius_pos le_rfl hσ hρ le_rfl
    have hsq : (refNormRadius 1 σ ρ 1) ^ 2 < 1 := by simpa using hR1.2
    nlinarith
  exact ⟨h1, hgt1, hR1_lt⟩

lemma refNormRadius_one_lt_one {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) {k : ℕ} (hk : 1 ≤ k) :
    refNormRadius 1 σ ρ k < 1 := by
  have hpos := refNormRadius_pos le_rfl hσ hρ hk
  have hgeom := refNormRadius_sq_le_geom le_rfl hσ hρ (k - 1)
  rw [Nat.sub_add_cancel hk] at hgeom
  have hR1 := (scaledRad_one_sq hσ hρ).2.2
  have hpow : ((1 : ℕ) / ((1 : ℕ) + 2 : ℝ)) ^ (k - 1) ≤ 1 := by
    refine pow_le_one₀ (by positivity) (by norm_num)
  have hsq : (refNormRadius 1 σ ρ k) ^ 2 < 1 := by
    have h1 : (refNormRadius 1 σ ρ 1) ^ 2 < 1 := by nlinarith [refNormRadius_pos le_rfl hσ hρ le_rfl]
    calc (refNormRadius 1 σ ρ k) ^ 2
        ≤ (refNormRadius 1 σ ρ 1) ^ 2 * ((1 : ℝ) / ((1 : ℝ) + 2)) ^ (k - 1) := by simpa using hgeom
      _ ≤ (refNormRadius 1 σ ρ 1) ^ 2 * 1 := mul_le_mul_of_nonneg_left (by simpa using hpow) (sq_nonneg _)
      _ < 1 := by linarith
  nlinarith

/-- Equation (3.2): Exact scaled recursion `y_{k+1} = G_t(y_k)` for all `k ≥ 1`. -/
lemma scaledRad_succ {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) {k : ℕ} (hk : 1 ≤ k) :
    scaledRad σ ρ (k + 1) = scaledStep (noiseRatio σ ρ) (scaledRad σ ρ k) := by
  set t := noiseRatio σ ρ
  have ht0 : 0 < t := noiseRatio_pos hσ hρ
  have ht1 : t < 1 := noiseRatio_lt_one hσ hρ
  have hy_pos : 0 < scaledRad σ ρ k := div_pos (refNormRadius_pos le_rfl hσ hρ hk) ht0
  have hy_next_pos : 0 < scaledRad σ ρ (k + 1) := div_pos (refNormRadius_pos le_rfl hσ hρ (by omega)) ht0
  have hrec := refNormRadius_recursion le_rfl hσ hρ hk
  simp only [Nat.sub_self, pow_zero, one_mul] at hrec
  have hRk : refNormRadius 1 σ ρ k = t * scaledRad σ ρ k := by
    unfold scaledRad; dsimp only [t]; exact (mul_div_cancel₀ _ (noiseRatio_pos hσ hρ).ne').symm
  have hnum_sub : ∫ r in (0 : ℝ)..(refNormRadius 1 σ ρ k),
      Real.exp (-(1 + snrRatio σ ρ) * r ^ 2 / 2) = t * denInt (scaledRad σ ρ k) := by
    rw [hRk]
    have h := intervalIntegral.integral_comp_mul_left (fun r => Real.exp (-(1 + snrRatio σ ρ) * r ^ 2 / 2))
      ht0.ne' (a := 0) (b := scaledRad σ ρ k)
    simp only [mul_zero] at h
    have h2 := congrArg (t * ·) h
    simp only [smul_eq_mul, mul_inv_cancel_left₀ ht0.ne'] at h2
    rw [← h2]
    unfold denInt
    exact congrArg (t * ·) (intervalIntegral.integral_congr fun u _ => by
      rw [one_add_snrRatio_eq_inv_noiseRatio_sq hσ hρ, inv_pow]
      congr 1; dsimp only [t]; field_simp [(noiseRatio_pos hσ hρ).ne'])
  have hden_sub : ∫ r in (0 : ℝ)..(refNormRadius 1 σ ρ k),
      Real.exp (-r ^ 2 / 2) = t * numInt t (scaledRad σ ρ k) := by
    rw [hRk]
    have h := intervalIntegral.integral_comp_mul_left (fun r => Real.exp (-r ^ 2 / 2))
      ht0.ne' (a := 0) (b := scaledRad σ ρ k)
    simp only [mul_zero] at h
    have h2 := congrArg (t * ·) h
    simp only [smul_eq_mul, mul_inv_cancel_left₀ ht0.ne'] at h2
    rw [← h2]
    unfold numInt
    rfl
  rw [hnum_sub, hden_sub, mul_div_mul_left _ _ ht0.ne'] at hrec
  have hexp_eq : Real.exp (((1 - t ^ 2) / 2) * (scaledRad σ ρ (k + 1)) ^ 2) =
      numInt t (scaledRad σ ρ k) / denInt (scaledRad σ ρ k) := by
    have hlhs : -(snrRatio σ ρ / 2) * (refNormRadius 1 σ ρ (k + 1)) ^ 2 =
        -(((1 - t ^ 2) / 2) * (scaledRad σ ρ (k + 1)) ^ 2) := by
      unfold scaledRad
      rw [snrRatio_eq_noiseRatio hσ hρ, div_pow]
      dsimp only [t]; field_simp [ht0.ne']
    rw [hlhs, Real.exp_neg] at hrec
    have := congrArg Inv.inv hrec
    simpa [inv_div] using this
  have hsq : (scaledRad σ ρ (k + 1)) ^ 2 = (scaledStep t (scaledRad σ ρ k)) ^ 2 := by
    rw [scaledStep_sq ht0 ht1 hy_pos]
    have hlog := congrArg Real.log hexp_eq
    rw [Real.log_exp] at hlog
    have h1t : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [h1t] at hlog ⊢
    linarith
  have hG_pos : 0 < scaledStep t (scaledRad σ ρ k) := scaledStep_pos ht0 ht1 hy_pos
  nlinarith

/-! ### Lemma 3.1: Properties of `G_t`, Crossover `J(t)`, and Post-Crossover Mass Bounds -/

/-- Lemma 3.1(1): `G_t` is strictly increasing on `(0, ∞)`. -/
lemma scaledStep_strictMonoOn {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    StrictMonoOn (scaledStep t) (Ioi (0 : ℝ)) := by
  let q : ℝ → ℝ := fun y => numInt t y / denInt y
  have hq_mono : StrictMonoOn q (Ioi (0 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ fun y hy => ?_
    · intro y hy
      have hy0 : 0 < y := hy
      have hcN : Continuous (numInt t) :=
        intervalIntegral.continuous_primitive (fun a b => (Continuous.intervalIntegrable (by fun_prop) a b)) 0
      have hcD : Continuous denInt :=
        intervalIntegral.continuous_primitive (fun a b => (Continuous.intervalIntegrable (by fun_prop) a b)) 0
      exact (hcN.continuousAt.div hcD.continuousAt (denInt_pos hy0).ne').continuousWithinAt
    · rw [interior_Ioi] at hy
      have hy0 : 0 < y := hy
      have hdN : HasDerivAt (numInt t) (Real.exp (-(t * y) ^ 2 / 2)) y :=
        intervalIntegral.integral_hasDerivAt_right
          ((Continuous.intervalIntegrable (by fun_prop) 0 y))
          (Continuous.stronglyMeasurableAtFilter (by fun_prop) volume (𝓝 y))
          (Continuous.continuousAt (by fun_prop))
      have hdD : HasDerivAt denInt (Real.exp (-y ^ 2 / 2)) y :=
        intervalIntegral.integral_hasDerivAt_right
          ((Continuous.intervalIntegrable (by fun_prop) 0 y))
          (Continuous.stronglyMeasurableAtFilter (by fun_prop) volume (𝓝 y))
          (Continuous.continuousAt (by fun_prop))
      have hfg : (numInt t / denInt) = q := rfl
      rw [← hfg, (hdN.div hdD (denInt_pos hy0).ne').deriv]
      refine div_pos ?_ (sq_pos_of_pos (denInt_pos hy0))
      -- Show exp(-(t y)²/2) * D(y) - N_t(y) * exp(-y²/2) > 0
      unfold numInt denInt
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const,
        ← intervalIntegral.integral_sub
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
      let g : ℝ → ℝ := fun u =>
        Real.exp (-(t * y) ^ 2 / 2) * Real.exp (-u ^ 2 / 2) -
          Real.exp (-(t * u) ^ 2 / 2) * Real.exp (-y ^ 2 / 2)
      have hg_cont : Continuous g := by unfold g; fun_prop
      have hg_nn : ∀ u ∈ Icc (0 : ℝ) y, 0 ≤ g u := fun u hu => by
        dsimp only [g]
        rw [← Real.exp_add, ← Real.exp_add]
        have h1 : -(t * u) ^ 2 / 2 + -y ^ 2 / 2 ≤ -(t * y) ^ 2 / 2 + -u ^ 2 / 2 := by
          have : 0 ≤ (1 - t ^ 2) * (y ^ 2 - u ^ 2) := mul_nonneg (by nlinarith) (by nlinarith [hu.1, hu.2])
          linarith
        linarith [Real.exp_le_exp.mpr h1]
      have hg_mid : 0 < g (y / 2) := by
        dsimp only [g]
        rw [← Real.exp_add, ← Real.exp_add]
        have h1 : -(t * (y / 2)) ^ 2 / 2 + -y ^ 2 / 2 < -(t * y) ^ 2 / 2 + -(y / 2) ^ 2 / 2 := by
          have : 0 < (1 - t ^ 2) * (y ^ 2 - (y / 2) ^ 2) := mul_pos (by nlinarith) (by nlinarith)
          linarith
        linarith [Real.exp_lt_exp.mpr h1]
      rw [intervalIntegral.integral_of_le hy0.le, integral_Ioc_eq_integral_Ioo]
      have hnhds : { u | g (y / 2) / 2 < g u } ∈ 𝓝 (y / 2) :=
        hg_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hg_mid))
      rcases Metric.mem_nhds_iff.mp
          (Filter.inter_mem hnhds ((isOpen_Ioo (a := (0 : ℝ)) (b := y)).mem_nhds ⟨by linarith, by linarith⟩))
        with ⟨δ, hδ, hball⟩
      let a := y / 2 - δ / 2
      let b := y / 2 + δ / 2
      have hsub : Icc a b ⊆ Ioo (0 : ℝ) y := fun u hu => by
        dsimp only [a, b] at hu
        have hdist : dist u (y / 2) < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]
        exact (hball hdist).2
      have hlow : ∀ u ∈ Icc a b, g (y / 2) / 2 ≤ g u := fun u hu => by
        dsimp only [a, b] at hu
        have hdist : dist u (y / 2) < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]
        exact (hball hdist).1.le
      have h1 : ∫ _u in Icc a b, (g (y / 2) / 2) ≤ ∫ u in Icc a b, g u :=
        setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
          hg_cont.integrableOn_Icc measurableSet_Icc hlow
      have h2 : ∫ u in Icc a b, g u ≤ ∫ u in Ioo (0 : ℝ) y, g u :=
        setIntegral_mono_set (hg_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => hg_nn u ⟨hu.1.le, hu.2.le⟩)
          (Eventually.of_forall hsub)
      have hval : ∫ _u in Icc a b, (g (y / 2) / 2) = δ * (g (y / 2) / 2) := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc,
          show b - a = δ by dsimp [a, b]; ring, ENNReal.toReal_ofReal hδ.le, smul_eq_mul]
      linarith [mul_pos hδ (half_pos hg_mid)]
  intro x hx y hy hxy
  unfold scaledStep
  have h1t : 0 < 2 / (1 - t ^ 2) := div_pos zero_lt_two (by nlinarith)
  have hqx_pos : 0 < q x := div_pos (numInt_pos ht0 ht1 hx) (denInt_pos hx)
  have hlt := Real.log_lt_log hqx_pos (hq_mono hx hy hxy)
  have hnn : 0 ≤ (2 / (1 - t ^ 2)) * Real.log (q x) :=
    mul_nonneg h1t.le (Real.log_nonneg ((one_le_div (denInt_pos hx)).mpr (numInt_gt_denInt ht0 ht1 hx).le))
  exact Real.sqrt_lt_sqrt hnn (mul_lt_mul_of_pos_left hlt h1t)

/-- Lemma 3.1(2): Quadratic lower bound `G_t(y)² ≥ (y² / 3)(1 - (2/3) y²)` for `y ∈ (0, 1]`. -/
lemma scaledStep_sq_ge {t y : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (y ^ 2 / 3) * (1 - (2 / 3) * y ^ 2) ≤ (scaledStep t y) ^ 2 := by
  set θ : ℝ := (1 - t ^ 2) / 2
  have hθ0 : 0 < θ := by dsimp [θ]; nlinarith
  have hθ1 : θ < 1 / 2 := by dsimp [θ]; nlinarith
  have hN_pos : 0 < numInt t y := numInt_pos ht0 ht1 hy0
  -- 1 - θ G² ≤ exp(-θ G²) = D(y) / N_t(y)
  have hlhs : 1 - θ * (scaledStep t y) ^ 2 ≤ denInt y / numInt t y := by
    have h1 := exp_neg_ge_one_sub (θ * (scaledStep t y) ^ 2)
    have hexp : Real.exp (-(θ * (scaledStep t y) ^ 2)) = denInt y / numInt t y := by
      rw [scaledStep_sq ht0 ht1 hy0]
      have harg : -(θ * ((2 / (1 - t ^ 2)) * Real.log (numInt t y / denInt y))) =
          -Real.log (numInt t y / denInt y) := by
        dsimp only [θ]; field_simp [(by nlinarith : 1 - t ^ 2 ≠ 0)]
      rw [harg, Real.exp_neg, Real.exp_log (div_pos hN_pos (denInt_pos hy0)), inv_div]
    linarith
  -- D(y) ≤ N_t(y) - θ I₂ + (θ²/2) I₄ via exp(-θ u²) ≤ 1 - θ u² + (θ²/2) u⁴
  set I2 : ℝ := ∫ u in (0 : ℝ)..y, u ^ 2 * Real.exp (-(t * u) ^ 2 / 2)
  set I4 : ℝ := ∫ u in (0 : ℝ)..y, u ^ 4 * Real.exp (-(t * u) ^ 2 / 2)
  have hD_le : denInt y ≤ numInt t y - θ * I2 + (θ ^ 2 / 2) * I4 := by
    have hint_le : denInt y ≤ ∫ u in (0 : ℝ)..y,
        (Real.exp (-(t * u) ^ 2 / 2) - θ * (u ^ 2 * Real.exp (-(t * u) ^ 2 / 2)) +
          (θ ^ 2 / 2) * (u ^ 4 * Real.exp (-(t * u) ^ 2 / 2))) := by
      unfold denInt
      refine intervalIntegral.integral_mono_on hy0.le
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun u _ => ?_
      have hsplit : Real.exp (-u ^ 2 / 2) = Real.exp (-(t * u) ^ 2 / 2) * Real.exp (-(θ * u ^ 2)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [θ]; ring
      rw [hsplit]
      have hq := exp_neg_le_quadratic (mul_nonneg hθ0.le (sq_nonneg u))
      have hmul := mul_le_mul_of_nonneg_left hq (Real.exp_pos (-(t * u) ^ 2 / 2)).le
      linarith [show Real.exp (-(t * u) ^ 2 / 2) * (1 - θ * u ^ 2 + (θ * u ^ 2) ^ 2 / 2) =
        Real.exp (-(t * u) ^ 2 / 2) - θ * (u ^ 2 * Real.exp (-(t * u) ^ 2 / 2)) +
          (θ ^ 2 / 2) * (u ^ 4 * Real.exp (-(t * u) ^ 2 / 2)) by ring]
    rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_le
    exact hint_le
  -- Chebyshev centering bound: I₄ ≤ (y⁴/5) * N_t(y)
  have hI4_le : I4 ≤ (y ^ 4 / 5) * numInt t y := by
    set c : ℝ := y * (1 / 5 : ℝ) ^ (1 / 4 : ℝ)
    have hc_pos : 0 < c := by dsimp [c]; positivity
    have hc4 : c ^ 4 = y ^ 4 / 5 := by
      dsimp only [c]
      rw [mul_pow, ← Real.rpow_natCast ((1 / 5 : ℝ) ^ (1 / 4 : ℝ)) 4,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 5)]
      norm_num; ring
    have hnonpos : ∫ u in (0 : ℝ)..y, (u ^ 4 - y ^ 4 / 5) *
        (Real.exp (-(t * u) ^ 2 / 2) - Real.exp (-(t * c) ^ 2 / 2)) ≤ 0 := by
      have h0 : ∫ _u in (0 : ℝ)..y, (0 : ℝ) = 0 := by simp
      conv_rhs => rw [← h0]
      refine intervalIntegral.integral_mono_on hy0.le
        (Continuous.intervalIntegrable (μ := volume) (by fun_prop : Continuous fun u : ℝ =>
          (u ^ 4 - y ^ 4 / 5) * (Real.exp (-(t * u) ^ 2 / 2) - Real.exp (-(t * c) ^ 2 / 2))) _ _)
        (continuous_const.intervalIntegrable (μ := volume) _ _) fun u hu => ?_
      by_cases huc : u ≤ c
      · have h1 : u ^ 4 - y ^ 4 / 5 ≤ 0 := by
          rw [← hc4]; nlinarith [pow_le_pow_left₀ hu.1 huc 4]
        have h2 : 0 ≤ Real.exp (-(t * u) ^ 2 / 2) - Real.exp (-(t * c) ^ 2 / 2) := by
          have htu : t * u ≤ t * c := mul_le_mul_of_nonneg_left huc ht0.le
          have : -(t * c) ^ 2 / 2 ≤ -(t * u) ^ 2 / 2 := by nlinarith [mul_nonneg ht0.le hu.1, htu]
          linarith [Real.exp_le_exp.mpr this]
        exact mul_nonpos_of_nonpos_of_nonneg h1 h2
      · have hcu : c ≤ u := (not_le.mp huc).le
        have h1 : 0 ≤ u ^ 4 - y ^ 4 / 5 := by
          rw [← hc4]; nlinarith [pow_le_pow_left₀ hc_pos.le hcu 4]
        have h2 : Real.exp (-(t * u) ^ 2 / 2) - Real.exp (-(t * c) ^ 2 / 2) ≤ 0 := by
          have htu : t * c ≤ t * u := mul_le_mul_of_nonneg_left hcu ht0.le
          have : -(t * u) ^ 2 / 2 ≤ -(t * c) ^ 2 / 2 := by nlinarith [mul_nonneg ht0.le hc_pos.le, htu]
          linarith [Real.exp_le_exp.mpr this]
        exact mul_nonpos_of_nonneg_of_nonpos h1 h2
    have hzero : ∫ u in (0 : ℝ)..y, (u ^ 4 - y ^ 4 / 5) = 0 := by
      rw [intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (μ := volume) (by fun_prop : Continuous fun u : ℝ => u ^ 4) _ _)
        (continuous_const.intervalIntegrable (μ := volume) _ _), integral_pow, intervalIntegral.integral_const]
      norm_num; ring
    have hexpand : ∫ u in (0 : ℝ)..y, (u ^ 4 - y ^ 4 / 5) *
        (Real.exp (-(t * u) ^ 2 / 2) - Real.exp (-(t * c) ^ 2 / 2)) =
        I4 - (y ^ 4 / 5) * numInt t y := by
      have hfun : (fun u : ℝ => (u ^ 4 - y ^ 4 / 5) *
          (Real.exp (-(t * u) ^ 2 / 2) - Real.exp (-(t * c) ^ 2 / 2))) =
          fun u => (u ^ 4 * Real.exp (-(t * u) ^ 2 / 2) - (y ^ 4 / 5) * Real.exp (-(t * u) ^ 2 / 2)) -
            Real.exp (-(t * c) ^ 2 / 2) * (u ^ 4 - y ^ 4 / 5) := by ext u; ring
      rw [hfun, intervalIntegral.integral_sub
          (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_sub
          (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hzero, mul_zero, sub_zero]
      rfl
    linarith
  -- Second moment lower bound: (y²/3) N_t(y) - I₂ ≤ (t² y⁵ / 10)
  have hI2_diff : (y ^ 2 / 3) * numInt t y - I2 ≤ t ^ 2 * y ^ 5 / 10 := by
    have hzero2 : ∫ u in (0 : ℝ)..y, (u ^ 2 - y ^ 2 / 3) = 0 := by
      rw [intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (μ := volume) (by fun_prop : Continuous fun u : ℝ => u ^ 2) _ _)
        (continuous_const.intervalIntegrable (μ := volume) _ _), integral_pow, intervalIntegral.integral_const]
      norm_num; ring
    have heq : (y ^ 2 / 3) * numInt t y - I2 =
        ∫ u in (0 : ℝ)..y, (u ^ 2 - y ^ 2 / 3) * (1 - Real.exp (-(t * u) ^ 2 / 2)) := by
      have hfun : (fun u : ℝ => (u ^ 2 - y ^ 2 / 3) * (1 - Real.exp (-(t * u) ^ 2 / 2))) =
          fun u => (u ^ 2 - y ^ 2 / 3) +
            ((y ^ 2 / 3) * Real.exp (-(t * u) ^ 2 / 2) - u ^ 2 * Real.exp (-(t * u) ^ 2 / 2)) := by
        ext u; ring
      rw [hfun, intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
        hzero2, zero_add, intervalIntegral.integral_sub
          (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul]
      rfl
    rw [heq]
    have hbound : ∫ u in (0 : ℝ)..y, (u ^ 2 - y ^ 2 / 3) * (1 - Real.exp (-(t * u) ^ 2 / 2)) ≤
        ∫ u in (0 : ℝ)..y, (t ^ 2 / 2) * u ^ 4 := by
      refine intervalIntegral.integral_mono_on hy0.le
        (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu => ?_
      have h1e_nn : 0 ≤ 1 - Real.exp (-(t * u) ^ 2 / 2) := by
        linarith [Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (t * u)] : -(t * u) ^ 2 / 2 ≤ 0)]
      have h1e_le : 1 - Real.exp (-(t * u) ^ 2 / 2) ≤ (t * u) ^ 2 / 2 := by
        have := exp_neg_ge_one_sub ((t * u) ^ 2 / 2)
        have hrew : -((t * u) ^ 2 / 2) = -(t * u) ^ 2 / 2 := by ring
        rw [hrew] at this; linarith
      by_cases hsign : u ^ 2 ≤ y ^ 2 / 3
      · have hnp : (u ^ 2 - y ^ 2 / 3) * (1 - Real.exp (-(t * u) ^ 2 / 2)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) h1e_nn
        have hrhs_nn : 0 ≤ (t ^ 2 / 2) * u ^ 4 := by positivity
        linarith
      · have hpos : 0 ≤ u ^ 2 - y ^ 2 / 3 := by linarith
        have hle_u2 : u ^ 2 - y ^ 2 / 3 ≤ u ^ 2 := by nlinarith
        calc (u ^ 2 - y ^ 2 / 3) * (1 - Real.exp (-(t * u) ^ 2 / 2))
            ≤ u ^ 2 * ((t * u) ^ 2 / 2) := mul_le_mul hle_u2 h1e_le h1e_nn (sq_nonneg u)
          _ = (t ^ 2 / 2) * u ^ 4 := by ring
    have heval : ∫ u in (0 : ℝ)..y, (t ^ 2 / 2) * u ^ 4 = t ^ 2 * y ^ 5 / 10 := by
      rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring
    linarith
  -- Lower bound N_t(y) ≥ exp(-1/2) * y (since t * u ≤ 1 on [0, y])
  have hN_ge : Real.exp (-(1 / 2 : ℝ)) * y ≤ numInt t y := by
    have hc : ∫ _u in (0 : ℝ)..y, Real.exp (-(1 / 2 : ℝ)) = Real.exp (-(1 / 2 : ℝ)) * y := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    rw [← hc]
    unfold numInt
    refine intervalIntegral.integral_mono_on hy0.le (continuous_const.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu => ?_
    refine Real.exp_le_exp.mpr ?_
    have htu : t * u ≤ 1 := by nlinarith [hu.1, hu.2]
    nlinarith [mul_nonneg ht0.le hu.1]
  have hI2_div : y ^ 2 / 3 - I2 / numInt t y ≤ (Real.exp (1 / 2 : ℝ) / 10) * y ^ 4 := by
    have h1 : (y ^ 2 / 3) - I2 / numInt t y = ((y ^ 2 / 3) * numInt t y - I2) / numInt t y := by
      field_simp [hN_pos.ne']
    rw [h1]
    have hstep1 : ((y ^ 2 / 3) * numInt t y - I2) / numInt t y ≤ (t ^ 2 * y ^ 5 / 10) / (Real.exp (-(1 / 2 : ℝ)) * y) := by
      calc ((y ^ 2 / 3) * numInt t y - I2) / numInt t y
          ≤ (t ^ 2 * y ^ 5 / 10) / numInt t y := div_le_div_of_nonneg_right hI2_diff hN_pos.le
        _ ≤ (t ^ 2 * y ^ 5 / 10) / (Real.exp (-(1 / 2 : ℝ)) * y) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos (Real.exp_pos _) hy0) hN_ge
    have hrew : (t ^ 2 * y ^ 5 / 10) / (Real.exp (-(1 / 2 : ℝ)) * y) =
        t ^ 2 * ((Real.exp (1 / 2 : ℝ) / 10) * y ^ 4) := by
      rw [Real.exp_neg]; field_simp [hy0.ne', (Real.exp_pos (1 / 2 : ℝ)).ne']
    have ht2_le : t ^ 2 ≤ 1 := by nlinarith
    have hrhs_nn : 0 ≤ (Real.exp (1 / 2 : ℝ) / 10) * y ^ 4 := by positivity
    nlinarith
  -- Combine all estimates and check numerical constant (6 e^{1/2} + 3) / 20 ≤ 2 / 3
  have hconst : (6 * Real.exp (1 / 2 : ℝ) + 3) / 20 ≤ 2 / 3 := by
    have he : Real.exp 1 < 68 / 25 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    have hsqrt_e : Real.exp (1 / 2 : ℝ) < 31 / 18 := by
      have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      nlinarith
    linarith
  have hdiv : denInt y / numInt t y ≤ 1 - θ * (I2 / numInt t y) + (θ ^ 2 / 2) * (I4 / numInt t y) := by
    have h := div_le_div_of_nonneg_right hD_le hN_pos.le
    have hrew : (numInt t y - θ * I2 + (θ ^ 2 / 2) * I4) / numInt t y =
        1 - θ * (I2 / numInt t y) + (θ ^ 2 / 2) * (I4 / numInt t y) := by
      field_simp [hN_pos.ne']
    linarith
  have hI4_div : I4 / numInt t y ≤ y ^ 4 / 5 := (div_le_iff₀ hN_pos).mpr (by linarith)
  have hstep : θ * (scaledStep t y) ^ 2 ≥ θ * (I2 / numInt t y) - (θ ^ 2 / 2) * (y ^ 4 / 5) := by
    have h1 := mul_le_mul_of_nonneg_left hI4_div (by positivity : 0 ≤ θ ^ 2 / 2)
    linarith [hlhs, hdiv, h1]
  have hstep2 : (scaledStep t y) ^ 2 ≥ I2 / numInt t y - (θ / 2) * (y ^ 4 / 5) := by
    have : θ * (I2 / numInt t y - (θ / 2) * (y ^ 4 / 5)) ≤ θ * (scaledStep t y) ^ 2 := by linarith
    exact le_of_mul_le_mul_left this hθ0
  have hstep3 : I2 / numInt t y - (θ / 2) * (y ^ 4 / 5) ≥
      (y ^ 2 / 3) * (1 - ((6 * Real.exp (1 / 2 : ℝ) + 3) / 20) * y ^ 2) := by
    have hθ_bd : (θ / 2) * (y ^ 4 / 5) ≤ y ^ 4 / 20 := by nlinarith [pow_nonneg hy0.le 4]
    have hrew : (y ^ 2 / 3) * (1 - ((6 * Real.exp (1 / 2 : ℝ) + 3) / 20) * y ^ 2) =
        y ^ 2 / 3 - (Real.exp (1 / 2 : ℝ) / 10) * y ^ 4 - y ^ 4 / 20 := by ring
    linarith
  have hstep4 : (y ^ 2 / 3) * (1 - (2 / 3) * y ^ 2) ≤
      (y ^ 2 / 3) * (1 - ((6 * Real.exp (1 / 2 : ℝ) + 3) / 20) * y ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right hconst (sq_nonneg y)]) (by positivity)
  linarith

lemma crossoverIndex_mem {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    1 ≤ crossoverIndex σ ρ ∧
    scaledRad σ ρ (crossoverIndex σ ρ) ≤ 2 ∧
    ∀ j : ℕ, 1 ≤ j → j < crossoverIndex σ ρ → 2 < scaledRad σ ρ j := by
  set S : Set ℕ := { j : ℕ | 1 ≤ j ∧ refNormRadius 1 σ ρ j ≤ 2 * noiseRatio σ ρ }
  have ht0 := noiseRatio_pos hσ hρ
  have hS_ne : S.Nonempty := by
    have htend : Tendsto (fun n : ℕ => ((1 : ℝ) / 3) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rcases Filter.eventually_atTop.mp (htend (Iio_mem_nhds (sq_pos_of_pos (mul_pos zero_lt_two ht0))))
      with ⟨N, hN⟩
    refine ⟨N + 1, by omega, ?_⟩
    have hgeom := refNormRadius_sq_le_geom le_rfl hσ hρ N
    have hR1_sq : (refNormRadius 1 σ ρ 1) ^ 2 < 1 := by simpa using (refNormRadius_one_sq le_rfl hσ hρ).2
    have hsq : (refNormRadius 1 σ ρ (N + 1)) ^ 2 ≤ (2 * noiseRatio σ ρ) ^ 2 := by
      calc (refNormRadius 1 σ ρ (N + 1)) ^ 2
          ≤ (refNormRadius 1 σ ρ 1) ^ 2 * ((1 : ℝ) / ((1 : ℝ) + 2)) ^ N := by simpa using hgeom
        _ ≤ 1 * ((1 : ℝ) / 3) ^ N := by
            have h13 : ((1 : ℝ) / ((1 : ℝ) + 2)) = 1 / 3 := by norm_num
            rw [h13]
            exact mul_le_mul_of_nonneg_right hR1_sq.le (by positivity)
        _ ≤ (2 * noiseRatio σ ρ) ^ 2 := by rw [one_mul]; exact le_of_lt (hN N le_rfl)
    have hpos := refNormRadius_pos le_rfl hσ hρ (by omega : 1 ≤ N + 1)
    nlinarith
  have hmem : crossoverIndex σ ρ ∈ S := Nat.sInf_mem hS_ne
  refine ⟨hmem.1, (div_le_iff₀ ht0).mpr hmem.2, fun j hj hlt => ?_⟩
  by_contra hle
  have hj_mem : j ∈ S := ⟨hj, (div_le_iff₀ ht0).mp (not_lt.mp hle)⟩
  exact not_lt_of_ge (Nat.sInf_le hj_mem) hlt

/-- Lemma 3.1(3), lower half: `1 / √2 < y_J` (`y_J ≤ 2` is in `crossoverIndex_mem`). -/
lemma scaledRad_crossover_gt {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    1 / Real.sqrt 2 < scaledRad σ ρ (crossoverIndex σ ρ) := by
  set t := noiseRatio σ ρ
  set J := crossoverIndex σ ρ
  have ht0 : 0 < t := noiseRatio_pos hσ hρ
  have ht1 : t < 1 := noiseRatio_lt_one hσ hρ
  have hJ := crossoverIndex_mem hσ hρ
  by_cases hJ1 : J = 1
  · rw [hJ1]
    have hy1 : 1 < scaledRad σ ρ 1 := by
      have h1 := (scaledRad_one_sq hσ hρ).2.1
      have hpos : 0 < scaledRad σ ρ 1 := div_pos (refNormRadius_pos le_rfl hσ hρ le_rfl) ht0
      nlinarith
    have hrt : 1 / Real.sqrt 2 < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr zero_lt_two)]
      have hsq : (1 : ℝ) < Real.sqrt 2 := by
        rw [Real.lt_sqrt zero_le_one]; norm_num
      exact hsq
    linarith
  · have hJ2 : 2 ≤ J := by omega
    have hprev_gt : 2 < scaledRad σ ρ (J - 1) := hJ.2.2 (J - 1) (by omega) (by omega)
    have hRprev : refNormRadius 1 σ ρ (J - 1) < 1 := refNormRadius_one_lt_one hσ hρ (by omega)
    have ht_half : t < 1 / 2 := by
      have hmul : t * scaledRad σ ρ (J - 1) = refNormRadius 1 σ ρ (J - 1) := by
        unfold scaledRad; dsimp only [t]; exact mul_div_cancel₀ _ (noiseRatio_pos hσ hρ).ne'
      nlinarith
    have hyJ_gt : scaledStep t 2 < scaledRad σ ρ J := by
      have hsucc := scaledRad_succ hσ hρ (k := J - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ J)] at hsucc
      change scaledRad σ ρ J = scaledStep t (scaledRad σ ρ (J - 1)) at hsucc
      rw [hsucc]
      exact scaledStep_strictMonoOn ht0 ht1 (by norm_num) (show (0 : ℝ) < scaledRad σ ρ (J - 1) by linarith) hprev_gt
    -- Lower bound N_t(2) > 5/3
    have hN2 : (5 : ℝ) / 3 < numInt t 2 := by
      unfold numInt
      have h1 : ∫ u in (0 : ℝ)..2, (1 - u ^ 2 / 8) = 5 / 3 := by
        rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable (μ := volume) _ _)
          (Continuous.intervalIntegrable (μ := volume) (by fun_prop : Continuous fun u : ℝ => u ^ 2 / 8) _ _),
          intervalIntegral.integral_div, integral_pow, intervalIntegral.integral_const]
        norm_num
      rw [← h1, ← sub_pos, ← intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
      let g : ℝ → ℝ := fun u => Real.exp (-(t * u) ^ 2 / 2) - (1 - u ^ 2 / 8)
      have hg_cont : Continuous g := by unfold g; fun_prop
      have hg_nn : ∀ u ∈ Icc (0 : ℝ) 2, 0 ≤ g u := fun u _ => by
        dsimp only [g]
        have h1 := exp_neg_ge_one_sub ((t * u) ^ 2 / 2)
        rw [show -((t * u) ^ 2 / 2) = -(t * u) ^ 2 / 2 by ring] at h1
        have ht2 : t ^ 2 < 1 / 4 := by nlinarith
        nlinarith [sq_nonneg u]
      have hg_pos : 0 < g 1 := by
        dsimp only [g]
        have h1 := exp_neg_ge_one_sub ((t * 1) ^ 2 / 2)
        rw [show -((t * 1) ^ 2 / 2) = -(t * 1) ^ 2 / 2 by ring] at h1
        have ht2 : t ^ 2 < 1 / 4 := by nlinarith
        linarith
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2), integral_Ioc_eq_integral_Ioo]
      have hnhds : { u | g 1 / 2 < g u } ∈ 𝓝 (1 : ℝ) :=
        hg_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hg_pos))
      rcases Metric.mem_nhds_iff.mp
          (Filter.inter_mem hnhds ((isOpen_Ioo (a := (0 : ℝ)) (b := 2)).mem_nhds ⟨by norm_num, by norm_num⟩))
        with ⟨δ, hδ, hball⟩
      let a := 1 - δ / 2; let b := 1 + δ / 2
      have hsub : Icc a b ⊆ Ioo (0 : ℝ) 2 := fun u hu => by
        dsimp only [a, b] at hu
        have hdist : dist u 1 < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]
        exact (hball hdist).2
      have hlow : ∀ u ∈ Icc a b, g 1 / 2 ≤ g u := fun u hu => by
        dsimp only [a, b] at hu
        have hdist : dist u 1 < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]
        exact (hball hdist).1.le
      have hi1 := setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        (hg_cont.integrableOn_Icc (μ := volume)) measurableSet_Icc hlow
      have hi2 := setIntegral_mono_set ((hg_cont.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => hg_nn u ⟨hu.1.le, hu.2.le⟩)
        (Eventually.of_forall hsub)
      have hval : ∫ _u in Icc a b, (g 1 / 2) = δ * (g 1 / 2) := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc,
          show b - a = δ by dsimp [a, b]; ring, ENNReal.toReal_ofReal hδ.le, smul_eq_mul]
      linarith [mul_pos hδ (half_pos hg_pos)]
    have hD2 : denInt 2 < Real.sqrt (Real.pi / 2) := denInt_lt_sqrt_pi_div_two (by norm_num)
    have hratio : (5 / 3 : ℝ) / Real.sqrt (Real.pi / 2) < numInt t 2 / denInt 2 := by
      have h1 : (5 / 3 : ℝ) / Real.sqrt (Real.pi / 2) < (5 / 3 : ℝ) / denInt 2 :=
        div_lt_div_of_pos_left (by norm_num) (denInt_pos (by norm_num)) hD2
      have h2 : (5 / 3 : ℝ) / denInt 2 < numInt t 2 / denInt 2 :=
        div_lt_div_of_pos_right hN2 (denInt_pos (by norm_num))
      linarith
    have hlog_gt : (1 : ℝ) / 4 < Real.log (numInt t 2 / denInt 2) := by
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hexp_lt : Real.exp (1 / 4 : ℝ) < (5 / 3 : ℝ) / Real.sqrt (Real.pi / 2) := by
        have hpos1 : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
        have hpos2 : 0 < (5 / 3 : ℝ) / Real.sqrt (Real.pi / 2) := by positivity
        have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have hsq2 : ((5 / 3 : ℝ) / Real.sqrt (Real.pi / 2)) ^ 2 = 50 / (9 * Real.pi) := by
          rw [div_pow, Real.sq_sqrt (by positivity)]; ring
        have hgt74 : (7 / 4 : ℝ) < 50 / (9 * Real.pi) := by
          rw [lt_div_iff₀ (by positivity)]; linarith
        have hpow4 : (Real.exp (1 / 4 : ℝ)) ^ 4 < ((5 / 3 : ℝ) / Real.sqrt (Real.pi / 2)) ^ 4 := by
          rw [h4, show ((5 / 3 : ℝ) / Real.sqrt (Real.pi / 2)) ^ 4 =
            (((5 / 3 : ℝ) / Real.sqrt (Real.pi / 2)) ^ 2) ^ 2 by ring, hsq2]
          nlinarith
        by_contra hnot
        have hle := pow_le_pow_left₀ hpos2.le (not_lt.mp hnot) 4
        linarith
      have := Real.log_lt_log (Real.exp_pos _) (lt_trans hexp_lt hratio)
      rwa [Real.log_exp] at this
    have hG2_sq : 1 / 2 < (scaledStep t 2) ^ 2 := by
      rw [scaledStep_sq ht0 ht1 (by norm_num)]
      have h1t : 0 < 1 - t ^ 2 := by nlinarith
      have h1t_le : 1 - t ^ 2 < 1 := by nlinarith
      have hdiv : 2 < 2 / (1 - t ^ 2) := (lt_div_iff₀ h1t).mpr (by linarith)
      nlinarith
    have hrt_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
    have hG2_gt : 1 / Real.sqrt 2 < scaledStep t 2 := by
      have hpos := scaledStep_pos ht0 ht1 (by norm_num : (0 : ℝ) < 2)
      nlinarith [div_pos one_pos (Real.sqrt_pos.mpr zero_lt_two)]
    linarith

/-- Helper: `scaledRad σ ρ (k + n) ≤ scaledRad σ ρ k * 3^{-n/2}` for all `k ≥ 1, n ≥ 0`. -/
lemma scaledRad_add_le {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    scaledRad σ ρ (k + n) ≤ scaledRad σ ρ k * (3 : ℝ) ^ (-(n : ℝ) / 2) := by
  have ht0 := noiseRatio_pos hσ hρ
  have hsq : (scaledRad σ ρ (k + n)) ^ 2 ≤ (scaledRad σ ρ k) ^ 2 * (1 / 3 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := refNormRadius_succ_sq_lt le_rfl hσ hρ (k := k + n) (by omega)
      have hstep_y : (scaledRad σ ρ (k + n + 1)) ^ 2 < (1 / 3 : ℝ) * (scaledRad σ ρ (k + n)) ^ 2 := by
        unfold scaledRad
        rw [div_pow, div_pow]
        have h13 : ((1 : ℕ) : ℝ) / ((1 : ℕ) + 2 : ℝ) = 1 / 3 := by norm_num
        rw [h13] at hstep
        have := div_lt_div_of_pos_right hstep (sq_pos_of_pos ht0)
        linarith [show (1 / 3 : ℝ) * (refNormRadius 1 σ ρ (k + n)) ^ 2 / (noiseRatio σ ρ) ^ 2 =
          (1 / 3 : ℝ) * ((refNormRadius 1 σ ρ (k + n)) ^ 2 / (noiseRatio σ ρ) ^ 2) by ring]
      rw [← Nat.add_assoc]
      calc (scaledRad σ ρ (k + n + 1)) ^ 2
          ≤ (1 / 3 : ℝ) * (scaledRad σ ρ (k + n)) ^ 2 := hstep_y.le
        _ ≤ (1 / 3 : ℝ) * ((scaledRad σ ρ k) ^ 2 * (1 / 3 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (scaledRad σ ρ k) ^ 2 * (1 / 3 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
  have hrhs_sq : (scaledRad σ ρ k * (3 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 =
      (scaledRad σ ρ k) ^ 2 * (1 / 3 : ℝ) ^ n := by
    rw [mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ (-(n : ℝ) / 2)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      show (-(n : ℝ) / 2) * (2 : ℕ) = -(n : ℝ) by push_cast; ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast, one_div, inv_pow]
  have hpos1 : 0 ≤ scaledRad σ ρ (k + n) :=
    div_nonneg (refNormRadius_pos le_rfl hσ hρ (by omega)).le ht0.le
  have hpos2 : 0 ≤ scaledRad σ ρ k * (3 : ℝ) ^ (-(n : ℝ) / 2) :=
    mul_nonneg (div_nonneg (refNormRadius_pos le_rfl hσ hρ hk).le ht0.le) (by positivity)
  nlinarith

/-- Lemma 3.1(4) (Eq. 3.3): Uniform post-crossover mass bounds `(3/20) t 3^{-n/2} < w_{J+n} < (8/5) t 3^{-n/2}`. -/
lemma refMass_crossover_bounds {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (n : ℕ) :
    (3 / 20 : ℝ) * noiseRatio σ ρ * (3 : ℝ) ^ (-(n : ℝ) / 2) <
      refMass 1 σ ρ (crossoverIndex σ ρ + n) ∧
    refMass 1 σ ρ (crossoverIndex σ ρ + n) <
      (8 / 5 : ℝ) * noiseRatio σ ρ * (3 : ℝ) ^ (-(n : ℝ) / 2) := by
  set t := noiseRatio σ ρ
  set J := crossoverIndex σ ρ
  have ht0 : 0 < t := noiseRatio_pos hσ hρ
  have ht1 : t < 1 := noiseRatio_lt_one hσ hρ
  have hJ := crossoverIndex_mem hσ hρ
  have hJn_ge1 : 1 ≤ J + n := by omega
  -- Upper bound: w_{J+n} < √(2/π) R_{J+n} ≤ 2 √(2/π) t 3^{-n/2} < (8/5) t 3^{-n/2}
  have hupper : refMass 1 σ ρ (J + n) < (8 / 5 : ℝ) * t * (3 : ℝ) ^ (-(n : ℝ) / 2) := by
    have hvol := refMass_lt_volume le_rfl hσ hρ hJn_ge1
    have hpref : (refNormRadius 1 σ ρ (J + n)) ^ 1 /
        (2 ^ (((1 : ℕ) : ℝ) / 2) * Real.Gamma (((1 : ℕ) : ℝ) / 2 + 1)) =
        Real.sqrt (2 / Real.pi) * refNormRadius 1 σ ρ (J + n) := by
      have h1 : ((1 : ℕ) : ℝ) / 2 = 1 / 2 := by norm_num
      rw [h1, pow_one, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
        ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_two]
      have h2 := Real.mul_self_sqrt zero_le_two
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
      rw [Real.sq_sqrt zero_le_two]
    rw [hpref] at hvol
    have hR_le : refNormRadius 1 σ ρ (J + n) ≤ 2 * t * (3 : ℝ) ^ (-(n : ℝ) / 2) := by
      have hy := scaledRad_add_le hσ hρ hJ.1 n
      have hR_eq : refNormRadius 1 σ ρ (J + n) = t * scaledRad σ ρ (J + n) := by
        unfold scaledRad; dsimp only [t]; exact (mul_div_cancel₀ _ (noiseRatio_pos hσ hρ).ne').symm
      rw [hR_eq]
      calc t * scaledRad σ ρ (J + n)
          ≤ t * (scaledRad σ ρ J * (3 : ℝ) ^ (-(n : ℝ) / 2)) := mul_le_mul_of_nonneg_left hy ht0.le
        _ ≤ t * (2 * (3 : ℝ) ^ (-(n : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJ.2.1 (by positivity)) ht0.le
        _ = 2 * t * (3 : ℝ) ^ (-(n : ℝ) / 2) := by ring
    have hconst : 2 * Real.sqrt (2 / Real.pi) < 8 / 5 := by
      have hpi : 3.14 < Real.pi := Real.pi_gt_d2
      have hsq : (2 * Real.sqrt (2 / Real.pi)) ^ 2 = 8 / Real.pi := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hlt : 8 / Real.pi < (8 / 5 : ℝ) ^ 2 := by
        rw [div_lt_iff₀ Real.pi_pos]; linarith
      nlinarith [Real.sqrt_nonneg (2 / Real.pi)]
    calc refMass 1 σ ρ (J + n)
        < Real.sqrt (2 / Real.pi) * refNormRadius 1 σ ρ (J + n) := hvol
      _ ≤ Real.sqrt (2 / Real.pi) * (2 * t * (3 : ℝ) ^ (-(n : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hR_le (Real.sqrt_nonneg _)
      _ = (2 * Real.sqrt (2 / Real.pi)) * (t * (3 : ℝ) ^ (-(n : ℝ) / 2)) := by ring
      _ < (8 / 5 : ℝ) * (t * (3 : ℝ) ^ (-(n : ℝ) / 2)) :=
          mul_lt_mul_of_pos_right hconst (by positivity)
      _ = (8 / 5 : ℝ) * t * (3 : ℝ) ^ (-(n : ℝ) / 2) := by ring
  -- Lower bound: show 3^{n/2} y_{J+n} > 1/3 for all n ≥ 0
  have hy_low : (1 / 3 : ℝ) * (3 : ℝ) ^ (-(n : ℝ) / 2) < scaledRad σ ρ (J + n) := by
    have hyJ_gt : 1 / Real.sqrt 2 < scaledRad σ ρ J := scaledRad_crossover_gt hσ hρ
    have hyJ1_gt : 1 / 3 < scaledRad σ ρ (J + 1) := by
      have hsucc := scaledRad_succ hσ hρ hJ.1
      change scaledRad σ ρ (J + 1) = scaledStep t (scaledRad σ ρ J) at hsucc
      rw [hsucc]
      have hmono := scaledStep_strictMonoOn ht0 ht1 (by positivity : 0 < 1 / Real.sqrt 2)
        (show 0 < scaledRad σ ρ J from div_pos (refNormRadius_pos le_rfl hσ hρ hJ.1) ht0) hyJ_gt
      have hge := scaledStep_sq_ge ht0 ht1 (by positivity : 0 < 1 / Real.sqrt 2) (by
        rw [div_le_one (Real.sqrt_pos.mpr zero_lt_two)]
        have : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt zero_le_one zero_le_two]; norm_num
        exact this)
      have hrt2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
      rw [hrt2] at hge
      have hG1 : 1 / 3 ≤ scaledStep t (1 / Real.sqrt 2) := by
        have hpos := scaledStep_pos ht0 ht1 (by positivity : 0 < 1 / Real.sqrt 2)
        nlinarith
      linarith
    have hyJ2_gt : 5 / 27 < scaledRad σ ρ (J + 2) := by
      have hsucc := scaledRad_succ hσ hρ (k := J + 1) (by omega)
      change scaledRad σ ρ (J + 1 + 1) = scaledStep t (scaledRad σ ρ (J + 1)) at hsucc
      rw [show J + 2 = J + 1 + 1 by omega, hsucc]
      have hmono := scaledStep_strictMonoOn ht0 ht1 (by norm_num : (0 : ℝ) < 1 / 3)
        (show 0 < scaledRad σ ρ (J + 1) by linarith) hyJ1_gt
      have hge := scaledStep_sq_ge ht0 ht1 (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num)
      have hG2 : 5 / 27 ≤ scaledStep t (1 / 3) := by
        have hpos := scaledStep_pos ht0 ht1 (by norm_num : (0 : ℝ) < 1 / 3)
        nlinarith
      linarith
    match n with
    | 0 =>
      simp only [Nat.add_zero, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one]
      have h13 : (1 / 3 : ℝ) < 1 / Real.sqrt 2 := by
        rw [one_div_lt_one_div (by norm_num) (Real.sqrt_pos.mpr zero_lt_two)]
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    | 1 =>
      have h3 : (3 : ℝ) ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt 3 := by
        rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), ← Real.sqrt_eq_rpow, one_div]
      simp only [Nat.cast_one]
      rw [h3]
      have hlt : 1 / 3 * (1 / Real.sqrt 3) < 1 / 3 := by
        have : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt zero_le_one]; norm_num
        have : 1 / Real.sqrt 3 < 1 := (div_lt_one (Real.sqrt_pos.mpr (by norm_num))).mpr this
        linarith
      linarith
    | m + 2 =>
      -- Induction for m ≥ 0: 3^{m+2} y_{J+m+2}² > (5/9)² * exp(-(16/3) ∑_{j=2}^{m+1} 3^{-j})
      have hind : ∀ k : ℕ, (5 / 9 : ℝ) ^ 2 * Real.exp (-(16 / 3 : ℝ) * ∑ j ∈ Finset.range k, (1 / 3 : ℝ) ^ (j + 2)) <
          (3 : ℝ) ^ (k + 2) * (scaledRad σ ρ (J + (k + 2))) ^ 2 := by
        intro k
        induction k with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Real.exp_zero, mul_one, zero_add]
          have hpos : 0 < scaledRad σ ρ (J + 2) := by linarith
          nlinarith
        | succ k ih =>
          have hle1 : scaledRad σ ρ (J + (k + 2)) ≤ 2 * (3 : ℝ) ^ (-((k + 2 : ℕ) : ℝ) / 2) := by
            have h1 := scaledRad_add_le hσ hρ hJ.1 (k + 2)
            exact le_trans h1 (mul_le_mul_of_nonneg_right hJ.2.1 (by positivity))
          have hsq_le : (scaledRad σ ρ (J + (k + 2))) ^ 2 ≤ 4 * (1 / 3 : ℝ) ^ (k + 2) := by
            have hpos := div_nonneg (refNormRadius_pos le_rfl hσ hρ (by omega : 1 ≤ J + (k + 2))).le ht0.le
            have h2 := pow_le_pow_left₀ hpos hle1 2
            have hrhs : (2 * (3 : ℝ) ^ (-((k + 2 : ℕ) : ℝ) / 2)) ^ 2 = 4 * (1 / 3 : ℝ) ^ (k + 2) := by
              rw [mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ _) 2,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
                show (-((k + 2 : ℕ) : ℝ) / 2) * (2 : ℕ) = -((k + 2 : ℕ) : ℝ) by push_cast; ring,
                Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast, one_div, inv_pow]
              ring
            rw [hrhs] at h2; exact h2
          have hy_le1 : scaledRad σ ρ (J + (k + 2)) ≤ 1 := by
            have hpow_le : (1 / 3 : ℝ) ^ (k + 2) ≤ 1 / 9 := by
              rw [pow_add]
              have : (1 / 3 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
              nlinarith
            have hpos := div_nonneg (refNormRadius_pos le_rfl hσ hρ (by omega : 1 ≤ J + (k + 2))).le ht0.le
            nlinarith
          have hstep_sq := scaledStep_sq_ge ht0 ht1
            (show 0 < scaledRad σ ρ (J + (k + 2)) from
              div_pos (refNormRadius_pos le_rfl hσ hρ (by omega : 1 ≤ J + (k + 2))) ht0) hy_le1
          have hsucc_k := scaledRad_succ hσ hρ (k := J + (k + 2)) (by omega)
          change scaledRad σ ρ (J + (k + 2) + 1) = scaledStep t (scaledRad σ ρ (J + (k + 2))) at hsucc_k
          rw [← hsucc_k] at hstep_sq
          have hx_le : (8 / 3 : ℝ) * (1 / 3 : ℝ) ^ (k + 2) ≤ 1 / 2 := by
            rw [pow_add]
            have : (1 / 3 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            nlinarith
          have h1sub : Real.exp (-(16 / 3 : ℝ) * (1 / 3 : ℝ) ^ (k + 2)) ≤
              1 - (2 / 3 : ℝ) * (scaledRad σ ρ (J + (k + 2))) ^ 2 := by
            have hlog := log_one_sub_ge_neg_two_mul (by positivity : 0 ≤ (8 / 3 : ℝ) * (1 / 3 : ℝ) ^ (k + 2)) hx_le
            have hexp := Real.exp_le_exp.mpr hlog
            rw [Real.exp_log (by linarith)] at hexp
            have harg : -2 * ((8 / 3 : ℝ) * (1 / 3 : ℝ) ^ (k + 2)) = -(16 / 3 : ℝ) * (1 / 3 : ℝ) ^ (k + 2) := by ring
            rw [harg] at hexp
            nlinarith
          rw [Finset.sum_range_succ, mul_add, Real.exp_add, ← mul_assoc]
          have hrew_idx : J + (k + 1 + 2) = J + (k + 2) + 1 := by omega
          rw [hrew_idx]
          have hmul := mul_lt_mul_of_pos_right ih (Real.exp_pos (-(16 / 3 : ℝ) * (1 / 3 : ℝ) ^ (k + 2)))
          calc (5 / 9 : ℝ) ^ 2 * Real.exp (-(16 / 3 : ℝ) * ∑ j ∈ Finset.range k, (1 / 3 : ℝ) ^ (j + 2)) *
                Real.exp (-(16 / 3 : ℝ) * (1 / 3 : ℝ) ^ (k + 2))
              < (3 : ℝ) ^ (k + 2) * (scaledRad σ ρ (J + (k + 2))) ^ 2 *
                  Real.exp (-(16 / 3 : ℝ) * (1 / 3 : ℝ) ^ (k + 2)) := hmul
            _ ≤ (3 : ℝ) ^ (k + 2) * (scaledRad σ ρ (J + (k + 2))) ^ 2 *
                  (1 - (2 / 3 : ℝ) * (scaledRad σ ρ (J + (k + 2))) ^ 2) :=
                mul_le_mul_of_nonneg_left h1sub (by positivity)
            _ = (3 : ℝ) ^ (k + 1 + 2) *
                  (((scaledRad σ ρ (J + (k + 2))) ^ 2 / 3) * (1 - (2 / 3 : ℝ) * (scaledRad σ ρ (J + (k + 2))) ^ 2)) := by
                rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]; ring
            _ ≤ (3 : ℝ) ^ (k + 1 + 2) * (scaledRad σ ρ (J + (k + 2) + 1)) ^ 2 :=
                mul_le_mul_of_nonneg_left hstep_sq (by positivity)
      have hsum_le : ∑ j ∈ Finset.range m, (1 / 3 : ℝ) ^ (j + 2) ≤ 1 / 6 := by
        have h1 : ∑ j ∈ Finset.range m, (1 / 3 : ℝ) ^ (j + 2) =
            (1 / 9 : ℝ) * ∑ j ∈ Finset.range m, (1 / 3 : ℝ) ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [pow_add]; ring
        rw [h1, geom_sum_eq (by norm_num : (1 / 3 : ℝ) ≠ 1)]
        have hnn : 0 ≤ (1 / 3 : ℝ) ^ m := by positivity
        have hrew : (1 / 9 : ℝ) * (((1 / 3 : ℝ) ^ m - 1) / (1 / 3 - 1)) =
            1 / 6 - (1 / 6) * (1 / 3 : ℝ) ^ m := by ring
        linarith
      have hexp_ge : (1 / 9 : ℝ) < (5 / 9 : ℝ) ^ 2 * Real.exp (-(8 / 9 : ℝ)) := by
        -- e^{8/9} < 25/9 ↔ e^8 < (25/9)^9, true since e < 2.72 and 2.72^8 < 3000 < (25/9)^9
        have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h8 : Real.exp 8 < (25 / 9 : ℝ) ^ 9 := by
          rw [show (8 : ℝ) = (8 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          calc (Real.exp 1) ^ 8 < (2.72 : ℝ) ^ 8 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
            _ < (25 / 9 : ℝ) ^ 9 := by norm_num
        have h89 : Real.exp (8 / 9 : ℝ) < 25 / 9 := by
          by_contra hnot
          have h9 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 25 / 9) (not_lt.mp hnot) 9
          rw [← Real.exp_nat_mul, show ((9 : ℕ) : ℝ) * (8 / 9 : ℝ) = 8 by norm_num] at h9
          linarith
        rw [Real.exp_neg]
        have hlt_inv : (5 / 9 : ℝ) ^ 2 / (25 / 9 : ℝ) < (5 / 9 : ℝ) ^ 2 / Real.exp (8 / 9) :=
          div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < (5 / 9 : ℝ) ^ 2) (Real.exp_pos (8 / 9)) h89
        have hrhs1 : (5 / 9 : ℝ) ^ 2 / (25 / 9 : ℝ) = 1 / 9 := by norm_num
        have hrhs2 : (5 / 9 : ℝ) ^ 2 / Real.exp (8 / 9) = (5 / 9 : ℝ) ^ 2 * (Real.exp (8 / 9))⁻¹ := by ring
        linarith
      have hsq_gt : (1 / 9 : ℝ) < (3 : ℝ) ^ (m + 2) * (scaledRad σ ρ (J + (m + 2))) ^ 2 :=
        lt_trans hexp_ge (lt_of_le_of_lt
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)) (hind m))
      have hrhs_sq : ((1 / 3 : ℝ) * (3 : ℝ) ^ (-((m + 2 : ℕ) : ℝ) / 2)) ^ 2 =
          (1 / 9 : ℝ) / (3 : ℝ) ^ (m + 2) := by
        rw [mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ _) 2,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
          show (-((m + 2 : ℕ) : ℝ) / 2) * (2 : ℕ) = -((m + 2 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast, div_eq_mul_inv]
        ring
      have hsq_gt' : ((1 / 3 : ℝ) * (3 : ℝ) ^ (-((m + 2 : ℕ) : ℝ) / 2)) ^ 2 <
          (scaledRad σ ρ (J + (m + 2))) ^ 2 := by
        rw [hrhs_sq, div_lt_iff₀ (by positivity), mul_comm]
        exact hsq_gt
      have hpos : 0 < scaledRad σ ρ (J + (m + 2)) :=
        div_pos (refNormRadius_pos le_rfl hσ hρ (by omega : 1 ≤ J + (m + 2))) ht0
      nlinarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 3) (by positivity : (0 : ℝ) < (3 : ℝ) ^ (-((m + 2 : ℕ) : ℝ) / 2))]
  -- Deduce w_{J+n} ≥ √(2/(π e)) R_{J+n} > (3/20) t 3^{-n/2}
  have hlower : (3 / 20 : ℝ) * t * (3 : ℝ) ^ (-(n : ℝ) / 2) < refMass 1 σ ρ (J + n) := by
    have hge := refMass_ge_exp_volume le_rfl hσ hρ hJn_ge1
    have hR1 : refNormRadius 1 σ ρ (J + n) < 1 := refNormRadius_one_lt_one hσ hρ hJn_ge1
    have hexp_ge : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-(refNormRadius 1 σ ρ (J + n)) ^ 2 / 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hpos := refNormRadius_pos le_rfl hσ hρ hJn_ge1
      nlinarith
    have hpref : (refNormRadius 1 σ ρ (J + n)) ^ 1 /
        (2 ^ (((1 : ℕ) : ℝ) / 2) * Real.Gamma (((1 : ℕ) : ℝ) / 2 + 1)) =
        Real.sqrt (2 / Real.pi) * refNormRadius 1 σ ρ (J + n) := by
      have h1 : ((1 : ℕ) : ℝ) / 2 = 1 / 2 := by norm_num
      rw [h1, pow_one, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
        ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_two]
      have h2 := Real.mul_self_sqrt zero_le_two
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
      rw [Real.sq_sqrt zero_le_two]
    rw [hpref] at hge
    have hR_gt : (1 / 3 : ℝ) * t * (3 : ℝ) ^ (-(n : ℝ) / 2) < refNormRadius 1 σ ρ (J + n) := by
      have hR_eq : refNormRadius 1 σ ρ (J + n) = t * scaledRad σ ρ (J + n) := by
        unfold scaledRad; dsimp only [t]; exact (mul_div_cancel₀ _ (noiseRatio_pos hσ hρ).ne').symm
      rw [hR_eq]
      nlinarith
    have hconst : (3 / 20 : ℝ) < Real.exp (-(1 / 2 : ℝ)) * Real.sqrt (2 / Real.pi) * (1 / 3) := by
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : (Real.exp (-(1 / 2 : ℝ)) * Real.sqrt (2 / Real.pi) * (1 / 3)) ^ 2 =
          2 / (9 * Real.pi * Real.exp 1) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
        norm_num
        rw [Real.exp_neg]; ring
      have hgt : (3 / 20 : ℝ) ^ 2 < 2 / (9 * Real.pi * Real.exp 1) := by
        rw [lt_div_iff₀ (by positivity)]
        have : Real.pi * Real.exp 1 < 3.15 * 2.72 := mul_lt_mul'' hpi he Real.pi_pos.le (Real.exp_pos 1).le
        linarith
      nlinarith [mul_pos (mul_pos (Real.exp_pos (-(1 / 2 : ℝ))) (Real.sqrt_pos.mpr (by positivity : 0 < 2 / Real.pi)))
        (by norm_num : (0 : ℝ) < 1 / 3)]
    have hpos_R : 0 < Real.sqrt (2 / Real.pi) * refNormRadius 1 σ ρ (J + n) :=
      mul_pos (Real.sqrt_pos.mpr (by positivity)) (refNormRadius_pos le_rfl hσ hρ hJn_ge1)
    calc (3 / 20 : ℝ) * t * (3 : ℝ) ^ (-(n : ℝ) / 2)
        = (3 / 20 : ℝ) * (t * (3 : ℝ) ^ (-(n : ℝ) / 2)) := by ring
      _ < (Real.exp (-(1 / 2 : ℝ)) * Real.sqrt (2 / Real.pi) * (1 / 3)) * (t * (3 : ℝ) ^ (-(n : ℝ) / 2)) :=
          mul_lt_mul_of_pos_right hconst (by positivity)
      _ = Real.exp (-(1 / 2 : ℝ)) * Real.sqrt (2 / Real.pi) * ((1 / 3 : ℝ) * t * (3 : ℝ) ^ (-(n : ℝ) / 2)) := by ring
      _ < Real.exp (-(1 / 2 : ℝ)) * Real.sqrt (2 / Real.pi) * refNormRadius 1 σ ρ (J + n) :=
          mul_lt_mul_of_pos_left hR_gt (by positivity)
      _ = Real.exp (-(1 / 2 : ℝ)) * (Real.sqrt (2 / Real.pi) * refNormRadius 1 σ ρ (J + n)) := by ring
      _ ≤ Real.exp (-(refNormRadius 1 σ ρ (J + n)) ^ 2 / 2) *
            (Real.sqrt (2 / Real.pi) * refNormRadius 1 σ ρ (J + n)) :=
          mul_le_mul_of_nonneg_right hexp_ge hpos_R.le
      _ ≤ refMass 1 σ ρ (J + n) := hge
  exact ⟨hlower, hupper⟩

/-! ### `logStar` Properties and Theorem 3(1) -/

lemma exists_iterLog_le_one (x : ℝ) : ∃ n : ℕ, iterLog n x ≤ 1 := by
  have aux : ∀ k : ℕ, ∀ y : ℝ, y ≤ (k : ℝ) + 1 → ∃ n : ℕ, iterLog n y ≤ 1 := by
    intro k
    induction k with
    | zero => intro y hy; exact ⟨0, by simpa [iterLog] using hy⟩
    | succ k ih =>
      intro y hy
      by_cases hy1 : y ≤ 1
      · exact ⟨0, by simpa [iterLog] using hy1⟩
      · have hy_pos : 0 < y := by linarith
        have hlog : Real.log y ≤ (k : ℝ) + 1 := by
          have := Real.log_le_sub_one_of_pos hy_pos
          push_cast at hy; linarith
        obtain ⟨m, hm⟩ := ih (Real.log y) hlog
        exact ⟨m + 1, hm⟩
  exact aux (Nat.ceil (max x 0)) x (by
    have h1 := Nat.le_ceil (max x 0)
    have h2 := le_max_left x 0
    linarith)

lemma logStar_eq_zero_iff {x : ℝ} : logStar x = 0 ↔ x ≤ 1 := by
  unfold logStar
  have hne : { n : ℕ | iterLog n x ≤ 1 }.Nonempty := exists_iterLog_le_one x
  constructor
  · intro h0
    have hmem : 0 ∈ { n : ℕ | iterLog n x ≤ 1 } := h0 ▸ Nat.sInf_mem hne
    simpa [iterLog] using hmem
  · intro hx
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le (show 0 ∈ { n : ℕ | iterLog n x ≤ 1 } by simpa [iterLog] using hx))

lemma logStar_eq_succ_log {x : ℝ} (hx : 1 < x) : logStar x = logStar (Real.log x) + 1 := by
  have hne1 : { n : ℕ | iterLog n x ≤ 1 }.Nonempty := exists_iterLog_le_one x
  have hne2 : { m : ℕ | iterLog m (Real.log x) ≤ 1 }.Nonempty := exists_iterLog_le_one (Real.log x)
  apply le_antisymm
  · exact Nat.sInf_le (show logStar (Real.log x) + 1 ∈ { n : ℕ | iterLog n x ≤ 1 } from
      Nat.sInf_mem hne2)
  · have hmem : logStar x ∈ { n : ℕ | iterLog n x ≤ 1 } := Nat.sInf_mem hne1
    have hpos : 0 < logStar x := Nat.pos_of_ne_zero (fun h0 => not_le_of_gt hx (logStar_eq_zero_iff.mp h0))
    have hpred : logStar x - 1 ∈ { m : ℕ | iterLog m (Real.log x) ≤ 1 } := by
      have heq : logStar x - 1 + 1 = logStar x := Nat.sub_add_cancel hpos
      change iterLog (logStar x - 1 + 1) x ≤ 1
      rwa [heq]
    have hle := Nat.sInf_le hpred
    change logStar (Real.log x) ≤ logStar x - 1 at hle
    omega

lemma logStar_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : logStar x ≤ logStar y := by
  suffices h : ∀ n : ℕ, ∀ x y : ℝ, 0 < x → x ≤ y → logStar y = n → logStar x ≤ n from
    h (logStar y) x y hx hxy rfl
  intro n
  induction n with
  | zero =>
    intro x y _ hxy h0
    have hy : y ≤ 1 := logStar_eq_zero_iff.mp h0
    exact (logStar_eq_zero_iff.mpr (le_trans hxy hy)).le
  | succ n ih =>
    intro x y hx hxy hn
    by_cases hx1 : x ≤ 1
    · rw [logStar_eq_zero_iff.mpr hx1]; omega
    · have hy1 : 1 < y := lt_of_lt_of_le (not_le.mp hx1) hxy
      rw [logStar_eq_succ_log hy1] at hn
      have hlog_y : logStar (Real.log y) = n := by omega
      rw [logStar_eq_succ_log (not_le.mp hx1)]
      have hstep := ih (Real.log x) (Real.log y) (Real.log_pos (not_le.mp hx1))
        (Real.log_le_log hx hxy) hlog_y
      omega

lemma logStar_le_self {x : ℝ} (hx : 0 < x) : (logStar x : ℝ) ≤ x := by
  suffices h : ∀ n : ℕ, ∀ x : ℝ, 0 < x → logStar x = n → (n : ℝ) ≤ x from
    h (logStar x) x hx rfl
  intro n
  induction n with
  | zero => intro x hx _; simpa using hx.le
  | succ n ih =>
    intro x hx hn
    have hx1 : 1 < x := by
      by_contra hle; have := logStar_eq_zero_iff.mpr (not_lt.mp hle); omega
    rw [logStar_eq_succ_log hx1] at hn
    have hprev := ih (Real.log x) (Real.log_pos hx1) (by omega)
    have hlog := Real.log_le_sub_one_of_pos hx
    push_cast; linarith

lemma logStar_exp_le {I : ℝ} (hI : 0 < I) :
    (logStar (Real.exp I) : ℝ) ≤ 2 + max (Real.log I) 0 := by
  have he1 : 1 < Real.exp I := Real.one_lt_exp_iff.mpr hI
  rw [logStar_eq_succ_log he1, Real.log_exp]
  by_cases hI1 : I ≤ 1
  · rw [logStar_eq_zero_iff.mpr hI1]; push_cast; linarith [le_max_right (Real.log I) 0]
  · rw [logStar_eq_succ_log (not_le.mp hI1)]
    have hle := logStar_le_self (Real.log_pos (not_le.mp hI1))
    push_cast; linarith [le_max_left (Real.log I) 0]

lemma logStar_eight : logStar 8 = 2 := by
  rw [logStar_eq_succ_log (by norm_num : (1 : ℝ) < 8)]
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have hlog8_gt1 : 1 < Real.log 8 := by rw [hlog8]; linarith [Real.log_two_gt_d9]
  rw [logStar_eq_succ_log hlog8_gt1]
  have hlog8_lte : Real.log 8 < Real.exp 1 := by
    rw [hlog8]; linarith [Real.log_two_lt_d9, Real.exp_one_gt_d9]
  have hll : Real.log (Real.log 8) ≤ 1 := by
    have := Real.log_lt_log (by linarith) hlog8_lte
    rw [Real.log_exp] at this; exact this.le
  rw [logStar_eq_zero_iff.mpr hll]

/-- Helper: `denInt 2 = ∫_0^2 exp(-u²/2) du > 1`. -/
lemma denInt_two_gt_one : 1 < denInt 2 := by
  unfold denInt
  have hc : Continuous (fun u : ℝ => Real.exp (-u ^ 2 / 2)) := by fun_prop
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := (0 : ℝ)) (b := 1) (c := 2) (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 2)
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := (1 : ℝ)) (b := Real.sqrt 2) (c := 2) (hc.intervalIntegrable 1 (Real.sqrt 2)) (hc.intervalIntegrable (Real.sqrt 2) 2)
  rw [← hsp1, ← hsp2]
  have hi1 : 5 / 6 ≤ ∫ u in (0 : ℝ)..1, Real.exp (-u ^ 2 / 2) := by
    have hpoly : ∫ u in (0 : ℝ)..1, (1 - u ^ 2 / 2) = 5 / 6 := by
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable (μ := volume) _ _)
        (Continuous.intervalIntegrable (μ := volume) (by fun_prop : Continuous fun u : ℝ => u ^ 2 / 2) _ _),
        intervalIntegral.integral_div, integral_pow, intervalIntegral.integral_const]
      norm_num
    rw [← hpoly]
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop : Continuous fun u : ℝ => 1 - u ^ 2 / 2) _ _)
      (hc.intervalIntegrable _ _) fun u _ => ?_
    have := exp_neg_ge_one_sub (u ^ 2 / 2)
    rwa [show -(u ^ 2 / 2) = -u ^ 2 / 2 by ring] at this
  have hi2 : (Real.sqrt 2 - 1) * Real.exp (-1) ≤ ∫ u in (1 : ℝ)..(Real.sqrt 2), Real.exp (-u ^ 2 / 2) := by
    have hrt : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt zero_le_one zero_le_two]; norm_num
    have hc0 : ∫ _u in (1 : ℝ)..(Real.sqrt 2), Real.exp (-1) = (Real.sqrt 2 - 1) * Real.exp (-1) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hc0]
    exact intervalIntegral.integral_mono_on hrt (continuous_const.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _) fun u hu =>
        Real.exp_le_exp.mpr (by
          have hsq : u ^ 2 ≤ 2 := by nlinarith [hu.1, hu.2, Real.sq_sqrt zero_le_two]
          linarith)
  have hi3 : (2 - Real.sqrt 2) * Real.exp (-2) ≤ ∫ u in (Real.sqrt 2)..2, Real.exp (-u ^ 2 / 2) := by
    have hrt : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hc0 : ∫ _u in (Real.sqrt 2)..2, Real.exp (-2) = (2 - Real.sqrt 2) * Real.exp (-2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hc0]
    exact intervalIntegral.integral_mono_on hrt (continuous_const.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _) fun u hu =>
        Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2, Real.sqrt_nonneg 2])
  have hrt_lo : 1.41 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hrt_hi : Real.sqrt 2 < 1.42 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have he1_ge : 1 / 2.72 < Real.exp (-1) := by
    rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have he2_ge : 1 / 7.40 < Real.exp (-2) := by
    rw [Real.exp_neg, one_div]; refine inv_strictAnti₀ (Real.exp_pos 2) ?_
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    calc (Real.exp 1) ^ 2 < (2.72 : ℝ) ^ 2 := pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_pos 1).le (by norm_num)
      _ < 7.40 := by norm_num
  have h2_gt : 0.41 / 2.72 < (Real.sqrt 2 - 1) * Real.exp (-1) := by nlinarith
  have h3_gt : 0.58 / 7.40 < (2 - Real.sqrt 2) * Real.exp (-2) := by nlinarith
  linarith

/-- One-step logarithmic bounds `ln(W_j) - 3 < W_{j+1} < ln(W_j) + 1` for pre-crossover `1 ≤ j ≤ J - 1`. -/
lemma scaledRad_sq_step_bounds {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (h1t_gt : 3 / 4 < 1 - (noiseRatio σ ρ) ^ 2) {j : ℕ} (hj1 : 1 ≤ j)
    (hyj_gt2 : 2 < scaledRad σ ρ j) :
    Real.log ((scaledRad σ ρ j) ^ 2) - 3 < (scaledRad σ ρ (j + 1)) ^ 2 ∧
    (scaledRad σ ρ (j + 1)) ^ 2 < Real.log ((scaledRad σ ρ j) ^ 2) + 1 := by
  have ht0 : 0 < noiseRatio σ ρ := noiseRatio_pos hσ hρ
  have ht1 : noiseRatio σ ρ < 1 := noiseRatio_lt_one hσ hρ
  have hWj_gt4 : 4 < (scaledRad σ ρ j) ^ 2 := by nlinarith
  have hRj_lt1 : refNormRadius 1 σ ρ j < 1 := refNormRadius_one_lt_one hσ hρ hj1
  have ht2_lt : (noiseRatio σ ρ) ^ 2 < 1 / (scaledRad σ ρ j) ^ 2 := by
    rw [lt_div_iff₀ (by linarith)]
    have hmul : noiseRatio σ ρ * scaledRad σ ρ j = refNormRadius 1 σ ρ j := by
      unfold scaledRad; field_simp [ht0.ne']
    have hsq : (noiseRatio σ ρ) ^ 2 * (scaledRad σ ρ j) ^ 2 = (refNormRadius 1 σ ρ j) ^ 2 := by
      rw [← mul_pow, hmul]
    have hpos := refNormRadius_pos le_rfl hσ hρ hj1
    nlinarith
  have hWnext_eq : (scaledRad σ ρ (j + 1)) ^ 2 =
      (2 / (1 - (noiseRatio σ ρ) ^ 2)) *
        Real.log (numInt (noiseRatio σ ρ) (scaledRad σ ρ j) / denInt (scaledRad σ ρ j)) := by
    rw [scaledRad_succ hσ hρ hj1, scaledStep_sq ht0 ht1 (by linarith)]
  have hlog_y : Real.log (scaledRad σ ρ j) = Real.log ((scaledRad σ ρ j) ^ 2) / 2 := by
    rw [Real.log_pow]; ring
  have hN_lt : numInt (noiseRatio σ ρ) (scaledRad σ ρ j) < scaledRad σ ρ j := by
    unfold numInt
    have h1 : ∫ _u in (0 : ℝ)..(scaledRad σ ρ j), (1 : ℝ) = scaledRad σ ρ j := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    conv_rhs => rw [← h1]
    rw [← sub_pos, ← intervalIntegral.integral_sub ((continuous_const (y := (1 : ℝ))).intervalIntegrable (μ := volume) _ _)
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop : Continuous fun u : ℝ => Real.exp (-(noiseRatio σ ρ * u) ^ 2 / 2)) _ _)]
    let g : ℝ → ℝ := fun u => 1 - Real.exp (-(noiseRatio σ ρ * u) ^ 2 / 2)
    have hg_cont : Continuous g := by unfold g; fun_prop
    have hg_nn : ∀ u ∈ Icc (0 : ℝ) (scaledRad σ ρ j), 0 ≤ g u := fun u _ => by
      dsimp only [g]; linarith [Real.exp_le_one_iff.mpr (by nlinarith : -(noiseRatio σ ρ * u) ^ 2 / 2 ≤ 0)]
    have hg_mid : 0 < g 1 := by
      dsimp only [g]
      linarith [Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos ht0] : -(noiseRatio σ ρ * 1) ^ 2 / 2 < 0)]
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
    have hnhds : { u | g 1 / 2 < g u } ∈ 𝓝 (1 : ℝ) :=
      hg_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hg_mid))
    rcases Metric.mem_nhds_iff.mp
        (Filter.inter_mem hnhds ((isOpen_Ioo (a := (0 : ℝ)) (b := scaledRad σ ρ j)).mem_nhds ⟨by norm_num, by linarith⟩))
      with ⟨δ, hδ, hball⟩
    let a := 1 - δ / 2; let b := 1 + δ / 2
    have hsub : Icc a b ⊆ Ioo (0 : ℝ) (scaledRad σ ρ j) := fun u hu => by
      dsimp only [a, b] at hu
      have hdist : dist u 1 < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]
      exact (hball hdist).2
    have hlow : ∀ u ∈ Icc a b, g 1 / 2 ≤ g u := fun u hu => by
      dsimp only [a, b] at hu
      have hdist : dist u 1 < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]
      exact (hball hdist).1.le
    have hi1 := setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
      (hg_cont.integrableOn_Icc (μ := volume)) measurableSet_Icc hlow
    have hi2 := setIntegral_mono_set ((hg_cont.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => hg_nn u ⟨hu.1.le, hu.2.le⟩)
      (Eventually.of_forall hsub)
    have hval : ∫ _u in Icc a b, (g 1 / 2) = δ * (g 1 / 2) := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc,
        show b - a = δ by dsimp [a, b]; ring, ENNReal.toReal_ofReal hδ.le, smul_eq_mul]
    linarith [mul_pos hδ (half_pos hg_mid)]
  have hD_gt1 : 1 < denInt (scaledRad σ ρ j) := by
    have hmono : denInt 2 ≤ denInt (scaledRad σ ρ j) := by
      unfold denInt
      have hc : Continuous (fun u : ℝ => Real.exp (-u ^ 2 / 2)) := by fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := 2)
        (hc.intervalIntegrable 0 2) (hc.intervalIntegrable 2 (scaledRad σ ρ j))]
      have hnn : 0 ≤ ∫ u in (2 : ℝ)..(scaledRad σ ρ j), Real.exp (-u ^ 2 / 2) :=
        intervalIntegral.integral_nonneg hyj_gt2.le fun _ _ => (Real.exp_pos _).le
      linarith
    linarith [denInt_two_gt_one]
  have hup : (scaledRad σ ρ (j + 1)) ^ 2 < Real.log ((scaledRad σ ρ j) ^ 2) + 1 := by
    have hrat : numInt (noiseRatio σ ρ) (scaledRad σ ρ j) / denInt (scaledRad σ ρ j) < scaledRad σ ρ j :=
      (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
    have hlog_lt := Real.log_lt_log (div_pos (numInt_pos ht0 ht1 (by linarith)) (denInt_pos (by linarith))) hrat
    rw [hlog_y] at hlog_lt
    have h1 : (scaledRad σ ρ (j + 1)) ^ 2 < Real.log ((scaledRad σ ρ j) ^ 2) / (1 - (noiseRatio σ ρ) ^ 2) := by
      rw [hWnext_eq]
      have h2 : (2 / (1 - (noiseRatio σ ρ) ^ 2)) * (Real.log ((scaledRad σ ρ j) ^ 2) / 2) =
          Real.log ((scaledRad σ ρ j) ^ 2) / (1 - (noiseRatio σ ρ) ^ 2) := by ring
      nlinarith [div_pos zero_lt_two (by linarith : 0 < 1 - (noiseRatio σ ρ) ^ 2)]
    have hsplit : Real.log ((scaledRad σ ρ j) ^ 2) / (1 - (noiseRatio σ ρ) ^ 2) =
        Real.log ((scaledRad σ ρ j) ^ 2) +
          ((noiseRatio σ ρ) ^ 2 / (1 - (noiseRatio σ ρ) ^ 2)) * Real.log ((scaledRad σ ρ j) ^ 2) := by
      field_simp [(by linarith : 1 - (noiseRatio σ ρ) ^ 2 ≠ 0)]; ring
    have hlog_over_W : Real.log ((scaledRad σ ρ j) ^ 2) / (scaledRad σ ρ j) ^ 2 ≤ Real.exp (-1) := by
      have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < (scaledRad σ ρ j) ^ 2) (Real.exp_pos 1))
      rw [Real.log_div (by linarith) (Real.exp_pos 1).ne', Real.log_exp] at h
      rw [div_le_iff₀ (by linarith : 0 < (scaledRad σ ρ j) ^ 2), Real.exp_neg]
      have hrew : (Real.exp 1)⁻¹ * (scaledRad σ ρ j) ^ 2 = (scaledRad σ ρ j) ^ 2 / Real.exp 1 := by ring
      linarith
    have hlog_pos : 0 < Real.log ((scaledRad σ ρ j) ^ 2) := Real.log_pos (by linarith)
    have hfrac_lt : (noiseRatio σ ρ) ^ 2 / (1 - (noiseRatio σ ρ) ^ 2) * Real.log ((scaledRad σ ρ j) ^ 2) < 1 := by
      have h1' : (noiseRatio σ ρ) ^ 2 / (1 - (noiseRatio σ ρ) ^ 2) < (4 / 3) * (1 / (scaledRad σ ρ j) ^ 2) := by
        have hdiv1 : (noiseRatio σ ρ) ^ 2 / (1 - (noiseRatio σ ρ) ^ 2) < (1 / (scaledRad σ ρ j) ^ 2) / (3 / 4) := by
          calc (noiseRatio σ ρ) ^ 2 / (1 - (noiseRatio σ ρ) ^ 2)
              < (1 / (scaledRad σ ρ j) ^ 2) / (1 - (noiseRatio σ ρ) ^ 2) :=
                div_lt_div_of_pos_right ht2_lt (by linarith)
            _ < (1 / (scaledRad σ ρ j) ^ 2) / (3 / 4) :=
                div_lt_div_of_pos_left (div_pos one_pos (by linarith)) (by norm_num) h1t_gt
        linarith [show (1 / (scaledRad σ ρ j) ^ 2) / (3 / 4 : ℝ) = (4 / 3) * (1 / (scaledRad σ ρ j) ^ 2) by ring]
      have h2' : (4 / 3 : ℝ) * (1 / (scaledRad σ ρ j) ^ 2) * Real.log ((scaledRad σ ρ j) ^ 2) =
          (4 / 3) * (Real.log ((scaledRad σ ρ j) ^ 2) / (scaledRad σ ρ j) ^ 2) := by ring
      have h3' : (4 / 3 : ℝ) * Real.exp (-1) < 1 := by
        rw [Real.exp_neg]
        have : (4 / 3 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        rw [mul_inv_lt_iff₀ (Real.exp_pos 1)]; linarith
      nlinarith
    linarith
  have hlo : Real.log ((scaledRad σ ρ j) ^ 2) - 3 < (scaledRad σ ρ (j + 1)) ^ 2 := by
    have hN_ge : Real.exp (-(1 / 2 : ℝ)) * scaledRad σ ρ j ≤ numInt (noiseRatio σ ρ) (scaledRad σ ρ j) := by
      have hc : ∫ _u in (0 : ℝ)..(scaledRad σ ρ j), Real.exp (-(1 / 2 : ℝ)) =
          Real.exp (-(1 / 2 : ℝ)) * scaledRad σ ρ j := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
      rw [← hc]
      unfold numInt
      refine intervalIntegral.integral_mono_on (by linarith) (continuous_const.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu => ?_
      refine Real.exp_le_exp.mpr ?_
      have htu : noiseRatio σ ρ * u ≤ 1 := by
        have hmul : noiseRatio σ ρ * scaledRad σ ρ j = refNormRadius 1 σ ρ j := by
          unfold scaledRad; field_simp [ht0.ne']
        nlinarith [hu.1, hu.2]
      nlinarith [mul_nonneg ht0.le hu.1]
    have hD_lt : denInt (scaledRad σ ρ j) < Real.sqrt (Real.pi / 2) :=
      denInt_lt_sqrt_pi_div_two (by linarith)
    have hrat : (Real.exp (-(1 / 2 : ℝ)) * scaledRad σ ρ j) / Real.sqrt (Real.pi / 2) <
        numInt (noiseRatio σ ρ) (scaledRad σ ρ j) / denInt (scaledRad σ ρ j) := by
      calc (Real.exp (-(1 / 2 : ℝ)) * scaledRad σ ρ j) / Real.sqrt (Real.pi / 2)
          ≤ numInt (noiseRatio σ ρ) (scaledRad σ ρ j) / Real.sqrt (Real.pi / 2) :=
            div_le_div_of_nonneg_right hN_ge (Real.sqrt_nonneg _)
        _ < numInt (noiseRatio σ ρ) (scaledRad σ ρ j) / denInt (scaledRad σ ρ j) :=
            div_lt_div_of_pos_left (numInt_pos ht0 ht1 (by linarith)) (denInt_pos (by linarith)) hD_lt
    have hlog_gt := Real.log_lt_log (by positivity) hrat
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (Real.exp_pos _).ne' (by linarith),
      Real.log_exp, hlog_y] at hlog_gt
    have hconst_lt1 : (1 / 2 : ℝ) + Real.log (Real.sqrt (Real.pi / 2)) < 1 := by
      rw [Real.log_sqrt (by positivity)]
      have hpi2 : Real.pi / 2 < Real.exp 1 := by linarith [Real.pi_lt_d2, Real.exp_one_gt_d9]
      have hlog_pi2 := Real.log_lt_log (by positivity) hpi2
      rw [Real.log_exp] at hlog_pi2
      linarith
    have h1 : (Real.log ((scaledRad σ ρ j) ^ 2) / 2 - 1) * (2 / (1 - (noiseRatio σ ρ) ^ 2)) <
        (scaledRad σ ρ (j + 1)) ^ 2 := by
      rw [hWnext_eq]
      nlinarith [div_pos zero_lt_two (by linarith : 0 < 1 - (noiseRatio σ ρ) ^ 2)]
    have h2 : (Real.log ((scaledRad σ ρ j) ^ 2) / 2 - 1) * (2 / (1 - (noiseRatio σ ρ) ^ 2)) =
        Real.log ((scaledRad σ ρ j) ^ 2) / (1 - (noiseRatio σ ρ) ^ 2) - 2 / (1 - (noiseRatio σ ρ) ^ 2) := by ring
    have hlog_pos : 0 < Real.log ((scaledRad σ ρ j) ^ 2) := Real.log_pos (by linarith)
    have hge_log : Real.log ((scaledRad σ ρ j) ^ 2) ≤
        Real.log ((scaledRad σ ρ j) ^ 2) / (1 - (noiseRatio σ ρ) ^ 2) :=
      (le_div_iff₀ (by linarith : 0 < 1 - (noiseRatio σ ρ) ^ 2)).mpr (by nlinarith)
    have hsub_lt : 2 / (1 - (noiseRatio σ ρ) ^ 2) < 3 := by
      rw [div_lt_iff₀ (by linarith : 0 < 1 - (noiseRatio σ ρ) ^ 2)]; linarith
    linarith
  exact ⟨hlo, hup⟩

/-- **Theorem 3(1):** `log*(1/t) - 2 ≤ J(t) ≤ log*(1/t) + 1`. -/
theorem theorem_3_part1 {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    (logStar (1 / noiseRatio σ ρ) : ℤ) - 2 ≤ (crossoverIndex σ ρ : ℤ) ∧
    (crossoverIndex σ ρ : ℤ) ≤ (logStar (1 / noiseRatio σ ρ) : ℤ) + 1 := by
  set t := noiseRatio σ ρ
  set J := crossoverIndex σ ρ
  have ht0 : 0 < t := noiseRatio_pos hσ hρ
  have ht1 : t < 1 := noiseRatio_lt_one hσ hρ
  have hJ := crossoverIndex_mem hσ hρ
  have h1t_gt1 : 1 < 1 / t := (one_lt_div ht0).mpr ht1
  have hlogStar_ge1 : 1 ≤ logStar (1 / t) := by
    rw [logStar_eq_succ_log h1t_gt1]; omega
  by_cases hJ1 : J = 1
  · rw [hJ1]
    have hupper : ((1 : ℕ) : ℤ) ≤ (logStar (1 / t) : ℤ) + 1 := by omega
    have hW1_le4 : (scaledRad σ ρ 1) ^ 2 ≤ 4 := by
      have hy1 : scaledRad σ ρ 1 ≤ 2 := by
        have h2 : scaledRad σ ρ J ≤ 2 := hJ.2.1
        rw [hJ1] at h2; exact h2
      have hy1_nn : 0 ≤ scaledRad σ ρ 1 := (div_pos (refNormRadius_pos le_rfl hσ hρ le_rfl) ht0).le
      nlinarith
    have hlog_lt2 : Real.log (1 / t) < 2 := by
      have h1 := (scaledRad_one_sq hσ hρ).1
      have h1t : 0 < 1 - t ^ 2 := by nlinarith
      have h1t_lt : 1 - t ^ 2 < 1 := by nlinarith
      have hmul := (div_le_iff₀ h1t).mp (h1 ▸ hW1_le4)
      nlinarith
    have hlogStar_le2 : logStar (1 / t) ≤ 2 := by
      rw [logStar_eq_succ_log h1t_gt1]
      by_cases hl : Real.log (1 / t) ≤ 1
      · rw [logStar_eq_zero_iff.mpr hl]; omega
      · rw [logStar_eq_succ_log (not_le.mp hl)]
        have hlt_e : Real.log (1 / t) < Real.exp 1 := lt_trans hlog_lt2 (lt_trans (by norm_num) Real.exp_one_gt_d9)
        have hll : Real.log (Real.log (1 / t)) ≤ 1 := by
          have := Real.log_lt_log (by linarith) hlt_e
          rw [Real.log_exp] at this; exact this.le
        rw [logStar_eq_zero_iff.mpr hll]
    exact ⟨by omega, hupper⟩
  · -- Case J ≥ 2
    have hJ2 : 2 ≤ J := by omega
    have hW1_gt4 : 4 < (scaledRad σ ρ 1) ^ 2 := by
      have hy1 : 2 < scaledRad σ ρ 1 := hJ.2.2 1 le_rfl (by omega)
      nlinarith
    -- Deduce t < 1/e (hence 1 - t² > 3/4 and ln(1/t) > 1)
    have ht_lt_inv_e : t < Real.exp (-1) := by
      by_contra hnot
      have hge : Real.exp (-1) ≤ t := not_lt.mp hnot
      have hlog_le : Real.log (1 / t) ≤ 1 := by
        rw [Real.log_div one_ne_zero ht0.ne', Real.log_one, zero_sub]
        have := Real.log_le_log (Real.exp_pos (-1)) hge
        rw [Real.log_exp] at this; linarith
      have hW1_eq := (scaledRad_one_sq hσ hρ).1
      have hu_ge : Real.exp (-2) ≤ t ^ 2 := by
        have hsq := pow_le_pow_left₀ (Real.exp_pos (-1)).le hge 2
        rwa [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-1) = -2 by norm_num] at hsq
      have hf_ge : 0 ≤ 4 * (1 - t ^ 2) + Real.log (t ^ 2) := by
        set u := t ^ 2
        have hu1 : u < 1 := by nlinarith
        have he2 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
        have hconc : ConcaveOn ℝ (Ioi (0 : ℝ)) (fun s => 4 * (1 - s) + Real.log s) := by
          have h1 : ConcaveOn ℝ (Ioi (0 : ℝ)) (fun s : ℝ => 4 * (1 - s)) := by
            have hc := ((concaveOn_const (1 : ℝ) (convex_Ioi 0)).sub (convexOn_id (convex_Ioi 0))).smul (by norm_num : (0 : ℝ) ≤ 4)
            simpa [Pi.sub_apply, smul_eq_mul] using hc
          exact h1.add strictConcaveOn_log_Ioi.concaveOn
        set a := (1 - u) / (1 - Real.exp (-2))
        set b := (u - Real.exp (-2)) / (1 - Real.exp (-2))
        have ha : 0 ≤ a := div_nonneg (by linarith) (by linarith)
        have hb : 0 ≤ b := div_nonneg (by linarith) (by linarith)
        have hab : a + b = 1 := by dsimp [a, b]; field_simp [(by linarith : 1 - Real.exp (-2) ≠ 0)]; ring
        have hcomb : a * Real.exp (-2) + b * 1 = u := by
          dsimp [a, b]; field_simp [(by linarith : 1 - Real.exp (-2) ≠ 0)]; ring
        have hcv := hconc.2 (Real.exp_pos (-2)) zero_lt_one ha hb hab
        simp only [smul_eq_mul] at hcv
        rw [hcomb, Real.log_exp, Real.log_one, sub_self, mul_zero, add_zero, mul_zero, add_zero] at hcv
        have hf0 : 0 ≤ 4 * (1 - Real.exp (-2)) + (-2) := by
          have he2_lt : Real.exp (-2) < 1 / 4 := by
            rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
            have h4 : (4 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith [Real.exp_one_gt_d9]
            rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * 1 = 2 by norm_num] at h4
            norm_num; exact h4
          linarith
        exact le_trans (mul_nonneg ha hf0) hcv
      have hlog_t2 : Real.log (t ^ 2) = -2 * Real.log (1 / t) := by
        rw [Real.log_pow, Real.log_div one_ne_zero ht0.ne', Real.log_one, zero_sub]; ring
      rw [hlog_t2] at hf_ge
      have hW1_le : (scaledRad σ ρ 1) ^ 2 ≤ 4 := by
        rw [hW1_eq, div_le_iff₀ (by nlinarith : 0 < 1 - t ^ 2)]; linarith
      linarith
    have h1t_gt : 3 / 4 < 1 - t ^ 2 := by
      have he1 : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      nlinarith
    have hlog1t_gt1 : 1 < Real.log (1 / t) := by
      have h := Real.log_lt_log ht0 ht_lt_inv_e
      rw [Real.log_exp] at h
      rw [Real.log_div one_ne_zero ht0.ne', Real.log_one, zero_sub]; linarith
    let W : ℕ → ℝ := fun j => (scaledRad σ ρ j) ^ 2
    have hstep_bounds : ∀ j : ℕ, 1 ≤ j → j ≤ J - 1 →
        Real.log (W j) - 3 < W (j + 1) ∧ W (j + 1) < Real.log (W j) + 1 :=
      fun j hj1 hjJ => scaledRad_sq_step_bounds hσ hρ h1t_gt hj1 (hJ.2.2 j hj1 (by omega))
    -- Upper bound: J ≤ log*(1/t) + 1
    have hupper : (J : ℤ) ≤ (logStar (1 / t) : ℤ) + 1 := by
      have hW1_lt_inv_t : W 1 < 1 / t := by
        have hW1_eq := (scaledRad_one_sq hσ hρ).1
        have h1 : W 1 < (8 / 3 : ℝ) * Real.log (1 / t) := by
          dsimp [W]; rw [hW1_eq]
          have h2 : 2 / (1 - t ^ 2) < 8 / 3 := by rw [div_lt_iff₀ (by linarith)]; linarith
          have hrew : 2 * Real.log (1 / t) / (1 - t ^ 2) = (2 / (1 - t ^ 2)) * Real.log (1 / t) := by ring
          rw [hrew]; exact mul_lt_mul_of_pos_right h2 (by linarith)
        -- (8/3) ln x < x for all x > 0 (since ln(3x/8) ≤ 3x/8 - 1 and ln(8/3) < 1)
        have h2 : (8 / 3 : ℝ) * Real.log (1 / t) < 1 / t := by
          have hlog_le := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 / t) (by norm_num : (0 : ℝ) < 8 / 3))
          rw [Real.log_div (by positivity) (by norm_num)] at hlog_le
          have hlog83 : Real.log (8 / 3 : ℝ) < 1 := by
            have := Real.log_lt_log (by norm_num) (lt_trans (by norm_num : (8 / 3 : ℝ) < 2.7182818283) Real.exp_one_gt_d9)
            rwa [Real.log_exp] at this
          linarith
        linarith
      have hlogStar_W1 : J - 1 ≤ logStar (W 1) := by
        by_cases hJ2' : J = 2
        · rw [hJ2']
          have hW1_gt_e : Real.exp 1 < W 1 := lt_trans (lt_trans Real.exp_one_lt_d9 (by norm_num)) hW1_gt4
          rw [logStar_eq_succ_log (by linarith)]
          have hl1 : 1 < Real.log (W 1) := by
            have := Real.log_lt_log (Real.exp_pos 1) hW1_gt_e
            rwa [Real.log_exp] at this
          rw [logStar_eq_succ_log hl1]; omega
        · have hJ3 : 3 ≤ J := by omega
          have hstep_dec : ∀ j : ℕ, 1 ≤ j → j ≤ J - 2 →
              logStar (W (j + 1) - 2) + 1 ≤ logStar (W j - 2) := by
            intro j hj1 hj2
            have hyj : 2 < scaledRad σ ρ j := hJ.2.2 j hj1 (by omega)
            have hWj : 4 < W j := by dsimp [W]; nlinarith
            have hyn : 2 < scaledRad σ ρ (j + 1) := hJ.2.2 (j + 1) (by omega) (by omega)
            have hWn : 4 < W (j + 1) := by dsimp [W]; nlinarith
            have hlt1 : W (j + 1) - 2 < Real.log (W j - 2) := by
              have hb := (hstep_bounds j hj1 (by omega)).2
              have hdiv : W j / Real.exp 1 < W j - 2 := by
                rw [div_lt_iff₀ (Real.exp_pos 1)]
                nlinarith [Real.exp_one_gt_d9]
              have hlog_div := Real.log_lt_log (by positivity) hdiv
              rw [Real.log_div (by linarith) (Real.exp_pos 1).ne', Real.log_exp] at hlog_div
              linarith
            have h1 : logStar (W (j + 1) - 2) ≤ logStar (Real.log (W j - 2)) :=
              logStar_mono (by linarith) hlt1.le
            rw [logStar_eq_succ_log (by linarith : 1 < W j - 2)]
            omega
          have htele : ∀ k : ℕ, k ≤ J - 2 →
              k + logStar (W (k + 1) - 2) ≤ logStar (W 1 - 2) := by
            intro k hk
            induction k with
            | zero => simp
            | succ k ih =>
              have hprev := ih (by omega)
              have hst := hstep_dec (k + 1) (by omega) (by omega)
              omega
          have hlast := htele (J - 2) le_rfl
          rw [show J - 2 + 1 = J - 1 by omega] at hlast
          have hJm1_gt : 1 < W (J - 1) - 2 := by
            have := hJ.2.2 (J - 1) (by omega) (by omega)
            dsimp [W]; nlinarith
          have hJm1_ge1 : 1 ≤ logStar (W (J - 1) - 2) := by
            rw [logStar_eq_succ_log hJm1_gt]; omega
          have hm := logStar_mono (by linarith : 0 < W 1 - 2) (by linarith : W 1 - 2 ≤ W 1)
          omega
      have hm := logStar_mono (by linarith : 0 < W 1) hW1_lt_inv_t.le
      omega
    -- Lower bound: log*(1/t) - 2 ≤ J
    have hlower : (logStar (1 / t) : ℤ) - 2 ≤ (J : ℤ) := by
      have hstep_inc : ∀ j : ℕ, 1 ≤ j → j ≤ J - 1 →
          logStar (W j + 4) ≤ 1 + logStar (W (j + 1) + 4) := by
        intro j hj1 hjJ
        have hyj : 2 < scaledRad σ ρ j := hJ.2.2 j hj1 (by omega)
        have hWj : 4 < W j := by dsimp [W]; nlinarith
        have hb := (hstep_bounds j hj1 hjJ).1
        have hgt : Real.log (W j + 4) < W (j + 1) + 4 := by
          have heW : W j + 4 < Real.exp 1 * W j := by nlinarith [Real.exp_one_gt_d9]
          have hlog_lt := Real.log_lt_log (by linarith) heW
          rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp] at hlog_lt
          linarith
        rw [logStar_eq_succ_log (by linarith : 1 < W j + 4)]
        have hm := logStar_mono (Real.log_pos (by linarith)) hgt.le
        omega
      have htele : ∀ k : ℕ, k ≤ J - 1 →
          logStar (W 1 + 4) ≤ k + logStar (W (k + 1) + 4) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          have hprev := ih (by omega)
          have hst := hstep_inc (k + 1) (by omega) (by omega)
          omega
      have hlast := htele (J - 1) le_rfl
      rw [Nat.sub_add_cancel (by omega : 1 ≤ J)] at hlast
      have hWJ_le4 : W J ≤ 4 := by
        dsimp [W]
        have hpos : 0 ≤ scaledRad σ ρ J := div_nonneg (refNormRadius_pos le_rfl hσ hρ hJ.1).le ht0.le
        nlinarith [hJ.2.1]
      have hWJ_logStar : logStar (W J + 4) ≤ 2 := by
        have h := logStar_mono (by positivity : 0 < W J + 4) (by linarith : W J + 4 ≤ 8)
        rwa [logStar_eight] at h
      have hlog1t_lt : Real.log (1 / t) < W 1 + 4 := by
        have h1 := (scaledRad_one_sq hσ hρ).1
        have h1t : 0 < 1 - t ^ 2 := by nlinarith
        have h1t_lt : 1 - t ^ 2 < 1 := by nlinarith
        have hW1_gt : 2 * Real.log (1 / t) < W 1 := by
          dsimp [W]; rw [h1, lt_div_iff₀ h1t]; nlinarith
        linarith
      rw [logStar_eq_succ_log h1t_gt1]
      have hm := logStar_mono (by linarith : 0 < Real.log (1 / t)) hlog1t_lt.le
      omega
    exact ⟨hlower, hupper⟩

/-! ### Lemma 3.2: Exact Accepted-Layer `(X, U)` Coupling and Universal Level Bounds -/

lemma coupleMeasure_isProb (d : ℕ) (μ : Fin d → ℝ) {ρ : ℝ} (_hρ : 0 < ρ) :
    IsProbabilityMeasure (coupleMeasure d μ ρ) := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  unfold coupleMeasure; infer_instance

lemma tildeK_eq_one_iff {d : ℕ} (_hd : 1 ≤ d) {σ ρ : ℝ} (_hσ : 0 < σ) (_hρ : 0 < ρ)
    (μ : Fin d → ℝ) (p : (Fin d → ℝ) × ℝ) :
    tildeK d σ ρ μ p = ((1 : ℕ) : ℕ∞) ↔
      p.2 * densityRatio σ ρ μ p.1 ≤ agrsLevel d σ ρ μ 1 := by
  constructor
  · intro h
    by_contra hnot
    have hge : ((2 : ℕ) : ℕ∞) ≤ tildeK d σ ρ μ p := by
      refine le_sInf fun k ⟨m, hm, hcond⟩ => ?_
      rw [hm]
      cases m with
      | zero => exact absurd hcond hnot
      | succ m => exact_mod_cast Nat.succ_le_succ (Nat.succ_pos m)
    rw [h] at hge
    have : (2 : ℕ) ≤ 1 := by exact_mod_cast hge
    omega
  · intro hle
    apply le_antisymm
    · exact csInf_le (OrderBot.bddBelow _) ⟨0, rfl, hle⟩
    · refine le_sInf fun k ⟨m, hm, _⟩ => ?_
      rw [hm]; exact_mod_cast Nat.succ_pos m

lemma tildeK_eq_succ_succ_iff {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) (m : ℕ) (p : (Fin d → ℝ) × ℝ) :
    tildeK d σ ρ μ p = ((m + 2 : ℕ) : ℕ∞) ↔
      agrsLevel d σ ρ μ (m + 1) < p.2 * densityRatio σ ρ μ p.1 ∧
      p.2 * densityRatio σ ρ μ p.1 ≤ agrsLevel d σ ρ μ (m + 2) := by
  constructor
  · intro h
    have hmem_le : p.2 * densityRatio σ ρ μ p.1 ≤ agrsLevel d σ ρ μ (m + 2) := by
      by_contra hnot
      have hge : ((m + 3 : ℕ) : ℕ∞) ≤ tildeK d σ ρ μ p := by
        refine le_sInf fun k ⟨j, hj, hcond⟩ => ?_
        rw [hj]; by_contra hlt
        have hjle : j ≤ m + 1 := by
          have : ¬(m + 3 ≤ j + 1) := fun hle => hlt (by exact_mod_cast hle)
          omega
        have hLle : agrsLevel d σ ρ μ (j + 1) ≤ agrsLevel d σ ρ μ (m + 2) := by
          rcases lt_or_eq_of_le hjle with hjlt | rfl
          · exact (agrsLevel_strictMono hd hσ hρ μ (Nat.succ_lt_succ hjlt)).le
          · exact le_rfl
        exact hnot (le_trans hcond hLle)
      rw [h] at hge
      have : m + 3 ≤ m + 2 := by exact_mod_cast hge
      omega
    have hgt : agrsLevel d σ ρ μ (m + 1) < p.2 * densityRatio σ ρ μ p.1 := by
      by_contra hnot
      have hle : tildeK d σ ρ μ p ≤ ((m + 1 : ℕ) : ℕ∞) :=
        csInf_le (OrderBot.bddBelow _) ⟨m, rfl, not_lt.mp hnot⟩
      rw [h] at hle
      have : m + 2 ≤ m + 1 := by exact_mod_cast hle
      omega
    exact ⟨hgt, hmem_le⟩
  · rintro ⟨hgt, hle⟩
    apply le_antisymm
    · exact csInf_le (OrderBot.bddBelow _) ⟨m + 1, rfl, hle⟩
    · refine le_sInf fun k ⟨j, hj, hcond⟩ => ?_
      rw [hj]; by_contra hlt
      have hjlt : j < m + 1 := by
        have : ¬(m + 2 ≤ j + 1) := fun hle' => hlt (by exact_mod_cast hle')
        omega
      have hLle : agrsLevel d σ ρ μ (j + 1) ≤ agrsLevel d σ ρ μ (m + 1) := by
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hjlt) with h1 | h1
        · exact (agrsLevel_strictMono hd hσ hρ μ h1).le
        · rw [show j + 1 = m + 1 by omega]
      linarith

lemma tildeK_eq_succ_iff {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) (j : ℕ) {p : (Fin d → ℝ) × ℝ} (hp : 0 < p.2) :
    tildeK d σ ρ μ p = ((j + 1 : ℕ) : ℕ∞) ↔
      agrsLevel d σ ρ μ j < p.2 * densityRatio σ ρ μ p.1 ∧
      p.2 * densityRatio σ ρ μ p.1 ≤ agrsLevel d σ ρ μ (j + 1) := by
  cases j with
  | zero =>
    rw [tildeK_eq_one_iff hd hσ hρ μ p]
    have h0 : agrsLevel d σ ρ μ 0 = 0 := rfl
    have hpos : 0 < p.2 * densityRatio σ ρ μ p.1 := mul_pos hp (densityRatio_pos hσ hρ μ p.1)
    simp [h0, hpos]
  | succ m =>
    exact tildeK_eq_succ_succ_iff hd hσ hρ μ m p

lemma measurableSet_tildeK_eq {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) (j : ℕ) :
    MeasurableSet { p : (Fin d → ℝ) × ℝ | tildeK d σ ρ μ p = ((j + 1 : ℕ) : ℕ∞) } := by
  have hm_prod : Measurable (fun p : (Fin d → ℝ) × ℝ => p.2 * densityRatio σ ρ μ p.1) :=
    measurable_snd.mul ((densityRatio_measurable σ ρ μ).comp measurable_fst)
  cases j with
  | zero =>
    have heq : { p : (Fin d → ℝ) × ℝ | tildeK d σ ρ μ p = ((1 : ℕ) : ℕ∞) } =
        { p | p.2 * densityRatio σ ρ μ p.1 ≤ agrsLevel d σ ρ μ 1 } := by
      ext p; exact tildeK_eq_one_iff hd hσ hρ μ p
    rw [heq]; exact measurableSet_le hm_prod measurable_const
  | succ m =>
    have heq : { p : (Fin d → ℝ) × ℝ | tildeK d σ ρ μ p = ((m + 2 : ℕ) : ℕ∞) } =
        { p | agrsLevel d σ ρ μ (m + 1) < p.2 * densityRatio σ ρ μ p.1 ∧
              p.2 * densityRatio σ ρ μ p.1 ≤ agrsLevel d σ ρ μ (m + 2) } := by
      ext p; exact tildeK_eq_succ_succ_iff hd hσ hρ μ m p
    rw [heq]
    exact (measurableSet_lt measurable_const hm_prod).inter (measurableSet_le hm_prod measurable_const)

lemma measurableSet_stopTime_eq {d : ℕ} {σ ρ : ℝ} (μ : Fin d → ℝ)
    (B : ℕ → Set (Fin d → ℝ)) (j : ℕ) :
    MeasurableSet { ω | stopTime d σ ρ μ B ω = ((j + 1 : ℕ) : ℕ∞) } := by
  have heq : { ω | stopTime d σ ρ μ B ω = ((j + 1 : ℕ) : ℕ∞) } =
      ((Finset.range (j + 1) : Finset ℕ) : Set ℕ).pi fun i =>
        if i = j then { p : (Fin d → ℝ) × ℝ | p.2 ≤ acceptProb d σ ρ μ B (i + 1) p.1 }
        else { p : (Fin d → ℝ) × ℝ | acceptProb d σ ρ μ B (i + 1) p.1 < p.2 } := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    constructor
    · intro hstop i hi
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        by_contra hnot
        have hge : ((i + 2 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ B ω := by
          refine le_sInf fun k ⟨m, hm, hacc⟩ => ?_
          rw [hm]; by_contra hlt
          have hmle : m ≤ i := by
            have : ¬(i + 2 ≤ m + 1) := fun hle => hlt (by exact_mod_cast hle)
            omega
          rcases lt_or_eq_of_le hmle with hmlt | rfl
          · have hle : stopTime d σ ρ μ B ω ≤ ((m + 1 : ℕ) : ℕ∞) :=
              csInf_le (OrderBot.bddBelow _) ⟨m, rfl, hacc⟩
            rw [hstop] at hle
            have : i + 1 ≤ m + 1 := by exact_mod_cast hle
            omega
          · exact hnot hacc
        rw [hstop] at hge
        have : i + 2 ≤ i + 1 := by exact_mod_cast hge
        omega
      · simp only [hij, ↓reduceIte]
        by_contra hnot
        have hle : stopTime d σ ρ μ B ω ≤ ((i + 1 : ℕ) : ℕ∞) :=
          csInf_le (OrderBot.bddBelow _) ⟨i, rfl, not_lt.mp hnot⟩
        rw [hstop] at hle
        have : j + 1 ≤ i + 1 := by exact_mod_cast hle
        omega
    · intro h
      have hj := by simpa using h j (Nat.lt_succ_self j)
      apply le_antisymm
      · exact csInf_le (OrderBot.bddBelow _) ⟨j, rfl, hj⟩
      · refine le_sInf fun k ⟨m, hm, hacc⟩ => ?_
        rw [hm]; by_contra hlt
        have hmlt : m < j := by
          have : ¬(j + 1 ≤ m + 1) := fun hle => hlt (by exact_mod_cast hle)
          omega
        have hrej : acceptProb d σ ρ μ B (m + 1) (ω m).1 < (ω m).2 := by
          simpa [hmlt.ne] using h m (Nat.lt_succ_of_lt hmlt)
        exact not_lt_of_ge hacc hrej
  rw [heq]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun i _ => by
    split_ifs
    · exact measurableSet_le measurable_snd ((measurable_acceptProb σ ρ μ B i).comp measurable_fst)
    · exact measurableSet_lt ((measurable_acceptProb σ ρ μ B i).comp measurable_fst) measurable_snd

/-- Lemma 3.2(1a): Exact joint layer-and-output agreement of `(K̃, X)` under `coupleMeasure`
with `(K, X_K)` under `agrsLaw` on every layer `j + 1` and Borel set `A`. -/
theorem coupleMeasure_tildeK_eq_joint {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) {B : ℕ → Set (Fin d → ℝ)} (hB : IsCoveringEqualMass d σ ρ μ B)
    (j : ℕ) (A : Set (Fin d → ℝ)) (hA : MeasurableSet A) :
    coupleMeasure d μ ρ { p | tildeK d σ ρ μ p = ((j + 1 : ℕ) : ℕ∞) ∧ p.1 ∈ A } =
      agrsLaw d σ ρ B { ω | stopTime d σ ρ μ B ω = ((j + 1 : ℕ) : ℕ∞) ∧
        outputX d σ ρ μ B ω ∈ A } := by
  have : IsProbabilityMeasure (coupleMeasure d μ ρ) := coupleMeasure_isProb d μ hρ
  have : IsProbabilityMeasure (agrsLaw d σ ρ B) := agrsLaw_isProb hd hσ hρ μ hB
  have hlayer := agrsLaw_exact_layer hd hσ hρ μ hB
  rw [hlayer.2 j A hA]
  have hmeas_set : MeasurableSet
      { p : (Fin d → ℝ) × ℝ | tildeK d σ ρ μ p = ((j + 1 : ℕ) : ℕ∞) ∧ p.1 ∈ A } :=
    (measurableSet_tildeK_eq hd hσ hρ μ j).inter (hA.preimage measurable_fst)
  unfold coupleMeasure
  rw [Measure.prod_apply hmeas_set]
  have hslice_base : ∀ x : Fin d → ℝ,
      (volume.restrict (Icc (0 : ℝ) 1)) (Prod.mk x ⁻¹' { p | tildeK d σ ρ μ p = ((j + 1 : ℕ) : ℕ∞) }) =
        ENNReal.ofReal (alphaDensity d σ ρ μ j x / densityRatio σ ρ μ x) := by
    intro x
    have hr : 0 < densityRatio σ ρ μ x := densityRatio_pos hσ hρ μ x
    have hL_nn : 0 ≤ agrsLevel d σ ρ μ j := agrsLevel_nonneg hd hσ hρ μ j
    have hL_lt : agrsLevel d σ ρ μ j < agrsLevel d σ ρ μ (j + 1) :=
      agrsLevel_strictMono hd hσ hρ μ (Nat.lt_succ_self j)
    have hae_set : (Prod.mk x ⁻¹' { p | tildeK d σ ρ μ p = ((j + 1 : ℕ) : ℕ∞) } ∩ Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume]
        Ioc (min 1 (agrsLevel d σ ρ μ j / densityRatio σ ρ μ x))
            (min 1 (agrsLevel d σ ρ μ (j + 1) / densityRatio σ ρ μ x)) := by
      filter_upwards [volume.ae_ne (0 : ℝ)] with u hu0
      simp only [eq_iff_iff, mem_inter_iff, mem_preimage, Set.mem_ofPred_eq, mem_Icc, mem_Ioc]
      by_cases hu : 0 < u
      · rw [tildeK_eq_succ_iff hd hσ hρ μ j hu]
        constructor
        · rintro ⟨⟨h1, h2⟩, ⟨_, hu1⟩⟩
          have h1' : agrsLevel d σ ρ μ j / densityRatio σ ρ μ x < u := (div_lt_iff₀ hr).mpr h1
          have h2' : u ≤ agrsLevel d σ ρ μ (j + 1) / densityRatio σ ρ μ x := (le_div_iff₀ hr).mpr h2
          exact ⟨lt_of_le_of_lt (min_le_right _ _) h1', le_min hu1 h2'⟩
        · rintro ⟨h1, h2⟩
          have h1' : agrsLevel d σ ρ μ j / densityRatio σ ρ μ x < u := by
            rcases lt_or_ge (agrsLevel d σ ρ μ j / densityRatio σ ρ μ x) 1 with hlt | hge
            · rwa [min_eq_right hlt.le] at h1
            · rw [min_eq_left hge] at h1
              have hu1 : u ≤ 1 := le_trans h2 (min_le_left _ _)
              linarith
          have h2' : u ≤ agrsLevel d σ ρ μ (j + 1) / densityRatio σ ρ μ x := le_trans h2 (min_le_right _ _)
          have hu1 : u ≤ 1 := le_trans h2 (min_le_left _ _)
          exact ⟨⟨(div_lt_iff₀ hr).mp h1', (le_div_iff₀ hr).mp h2'⟩, ⟨hu.le, hu1⟩⟩
      · have hneg : u < 0 := lt_of_le_of_ne (not_lt.mp hu) hu0
        constructor
        · rintro ⟨_, h0, _⟩; linarith
        · rintro ⟨h1, _⟩
          have hnn : 0 ≤ min 1 (agrsLevel d σ ρ μ j / densityRatio σ ρ μ x) :=
            le_min zero_le_one (div_nonneg hL_nn hr.le)
          linarith
    rw [Measure.restrict_apply ((measurableSet_tildeK_eq hd hσ hρ μ j).preimage measurable_prodMk_left),
      measure_congr hae_set, Real.volume_Ioc]
    congr 1
    have hL_diff : agrsLevel d σ ρ μ (j + 1) - agrsLevel d σ ρ μ j =
        agrsSurvival d σ ρ μ (j + 1) / refMass d σ ρ j := by
      change (agrsLevel d σ ρ μ j + agrsSurvival d σ ρ μ (j + 1) / refMass d σ ρ j) - _ = _; ring
    unfold alphaDensity
    by_cases h1 : agrsLevel d σ ρ μ j ≤ densityRatio σ ρ μ x
    · simp only [h1, ↓reduceIte]
      rw [min_eq_right ((div_le_one hr).mpr h1)]
      by_cases h2 : agrsLevel d σ ρ μ (j + 1) ≤ densityRatio σ ρ μ x
      · rw [min_eq_right ((div_le_one hr).mpr h2),
          min_eq_right (by linarith : agrsSurvival d σ ρ μ (j + 1) / refMass d σ ρ j ≤ densityRatio σ ρ μ x - agrsLevel d σ ρ μ j)]
        rw [← hL_diff]; ring
      · have h2' : densityRatio σ ρ μ x < agrsLevel d σ ρ μ (j + 1) := not_le.mp h2
        rw [min_eq_left ((one_le_div hr).mpr h2'.le),
          min_eq_left (by linarith : densityRatio σ ρ μ x - agrsLevel d σ ρ μ j ≤ agrsSurvival d σ ρ μ (j + 1) / refMass d σ ρ j)]
        field_simp [hr.ne']
    · have h1' : densityRatio σ ρ μ x < agrsLevel d σ ρ μ j := not_le.mp h1
      simp only [h1, ↓reduceIte]
      rw [min_eq_left ((one_le_div hr).mpr h1'.le),
        min_eq_left ((one_le_div hr).mpr (le_trans h1'.le hL_lt.le)), sub_self, zero_div]
  have hslice_ind : ∀ x : Fin d → ℝ,
      (volume.restrict (Icc (0 : ℝ) 1))
        (Prod.mk x ⁻¹' { p | tildeK d σ ρ μ p = ((j + 1 : ℕ) : ℕ∞) ∧ p.1 ∈ A }) =
      A.indicator (fun x => ENNReal.ofReal (alphaDensity d σ ρ μ j x / densityRatio σ ρ μ x)) x := by
    intro x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, ← hslice_base x]
      congr 1; ext u; simp [hx]
    · rw [Set.indicator_of_notMem hx]
      have hemp : Prod.mk x ⁻¹' { p | tildeK d σ ρ μ p = ((j + 1 : ℕ) : ℕ∞) ∧ p.1 ∈ A } = ∅ := by
        ext u; simp [hx]
      rw [hemp, measure_empty]
  simp_rw [hslice_ind]
  have hmeas_g : Measurable fun x => ENNReal.ofReal (alphaDensity d σ ρ μ j x / densityRatio σ ρ μ x) :=
    ((Measurable.ite (isClosed_le continuous_const (densityRatio_continuous σ ρ μ)).measurableSet
      (((densityRatio_measurable σ ρ μ).sub measurable_const).min
        measurable_const) measurable_const).div (densityRatio_measurable σ ρ μ)).ennreal_ofReal
  rw [targetMeasure_eq_withDensity_proposalMeasure d hσ hρ μ,
    lintegral_withDensity_eq_lintegral_mul (proposalMeasure d σ ρ)
      (densityRatio_measurable σ ρ μ).ennreal_ofReal (hmeas_g.indicator hA),
    ← lintegral_indicator hA]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ A
  · simp only [Pi.mul_apply, Set.indicator_of_mem hx]
    have hr := densityRatio_pos hσ hρ μ x
    rw [← ENNReal.ofReal_mul hr.le, mul_div_cancel₀ _ hr.ne']
  · simp [Set.indicator_of_notMem hx]

/-- Lemma 3.2(1): Exact layer-by-layer agreement of `coupleMeasure` with `agrsLaw`. -/
theorem coupleMeasure_tildeK_eq {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) {B : ℕ → Set (Fin d → ℝ)} (hB : IsCoveringEqualMass d σ ρ μ B) :
    (∀ j : ℕ, coupleMeasure d μ ρ { p | tildeK d σ ρ μ p = ((j + 1 : ℕ) : ℕ∞) } =
      agrsLaw d σ ρ B { ω | stopTime d σ ρ μ B ω = ((j + 1 : ℕ) : ℕ∞) }) ∧
    (∀ j : ℕ, (coupleMeasure d μ ρ { p | tildeK d σ ρ μ p = ((j + 1 : ℕ) : ℕ∞) }).toReal =
      pmfK d σ ρ μ B (j + 1)) ∧
    coupleMeasure d μ ρ { p | tildeK d σ ρ μ p < ⊤ } = 1 ∧
    (∀ᵐ p ∂(coupleMeasure d μ ρ), p.2 ∈ Ioo (0 : ℝ) 1 ∧ tildeK d σ ρ μ p < ⊤) := by
  have : IsProbabilityMeasure (coupleMeasure d μ ρ) := coupleMeasure_isProb d μ hρ
  have : IsProbabilityMeasure (agrsLaw d σ ρ B) := agrsLaw_isProb hd hσ hρ μ hB
  have hmatch : ∀ j : ℕ, coupleMeasure d μ ρ { p | tildeK d σ ρ μ p = ((j + 1 : ℕ) : ℕ∞) } =
      agrsLaw d σ ρ B { ω | stopTime d σ ρ μ B ω = ((j + 1 : ℕ) : ℕ∞) } := by
    intro j
    simpa using coupleMeasure_tildeK_eq_joint hd hσ hρ μ hB j Set.univ MeasurableSet.univ
  have hfin : coupleMeasure d μ ρ { p | tildeK d σ ρ μ p < ⊤ } = 1 := by
    have hdisj : Pairwise (Function.onFun Disjoint fun j : ℕ => { p : (Fin d → ℝ) × ℝ | tildeK d σ ρ μ p = ((j + 1 : ℕ) : ℕ∞) }) := by
      intro i j hij
      refine Set.disjoint_left.mpr fun p hi hj => ?_
      simp only [Set.mem_ofPred_eq] at hi hj
      rw [hi] at hj
      have : i + 1 = j + 1 := by exact_mod_cast hj
      omega
    have hunion : { p : (Fin d → ℝ) × ℝ | tildeK d σ ρ μ p < ⊤ } =
        ⋃ j : ℕ, { p | tildeK d σ ρ μ p = ((j + 1 : ℕ) : ℕ∞) } := by
      ext p; simp only [Set.mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hlt
        obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
        cases k with
        | zero =>
          exfalso
          have hge1 : ((1 : ℕ) : ℕ∞) ≤ tildeK d σ ρ μ p :=
            le_sInf fun m ⟨j, hm, _⟩ => by rw [hm]; exact_mod_cast Nat.succ_pos j
          rw [← hk] at hge1; norm_cast at hge1
        | succ j => exact ⟨j, hk.symm⟩
      · rintro ⟨j, hj⟩; rw [hj]; exact WithTop.coe_lt_top _
    have hlaw_union : { ω | stopTime d σ ρ μ B ω < ⊤ } =
        ⋃ j : ℕ, { ω | stopTime d σ ρ μ B ω = ((j + 1 : ℕ) : ℕ∞) } := by
      ext ω; simp only [Set.mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hlt
        obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
        cases k with
        | zero =>
          exfalso
          have hge1 : ((1 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ B ω :=
            le_sInf fun m ⟨j, hm, _⟩ => by rw [hm]; exact_mod_cast Nat.succ_pos j
          rw [← hk] at hge1; norm_cast at hge1
        | succ j => exact ⟨j, hk.symm⟩
      · rintro ⟨j, hj⟩; rw [hj]; exact WithTop.coe_lt_top _
    have hdisj_law : Pairwise (Function.onFun Disjoint fun j : ℕ => { ω | stopTime d σ ρ μ B ω = ((j + 1 : ℕ) : ℕ∞) }) := by
      intro i j hij
      refine Set.disjoint_left.mpr fun ω hi hj => ?_
      simp only [Set.mem_ofPred_eq] at hi hj
      rw [hi] at hj
      have : i + 1 = j + 1 := by exact_mod_cast hj
      omega
    rw [hunion, measure_iUnion hdisj (measurableSet_tildeK_eq hd hσ hρ μ)]
    simp_rw [hmatch]
    rw [← measure_iUnion hdisj_law (measurableSet_stopTime_eq μ B), ← hlaw_union]
    exact (theorem_1_part5 hd hσ hρ μ hB).1
  have hae : ∀ᵐ p ∂(coupleMeasure d μ ρ), p.2 ∈ Ioo (0 : ℝ) 1 ∧ tildeK d σ ρ μ p < ⊤ := by
    have hae_u : ∀ᵐ p ∂(coupleMeasure d μ ρ), p.2 ∈ Ioo (0 : ℝ) 1 := by
      rw [ae_iff]
      have hset : { p : (Fin d → ℝ) × ℝ | ¬p.2 ∈ Ioo (0 : ℝ) 1 } = Set.univ ×ˢ (Ioo (0 : ℝ) 1)ᶜ := by
        ext p; simp
      rw [hset, coupleMeasure, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo.compl]
      have hinter : (Ioo (0 : ℝ) 1)ᶜ ∩ Icc (0 : ℝ) 1 = {0, 1} := by
        ext u; simp only [mem_inter_iff, mem_compl_iff, mem_Ioo, mem_Icc, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨hnot, h0, h1⟩
          rcases eq_or_lt_of_le h0 with rfl | h0'
          · exact Or.inl rfl
          · exact Or.inr (le_antisymm h1 (not_lt.mp fun h1' => hnot ⟨h0', h1'⟩))
        · rintro (rfl | rfl) <;> norm_num
      rw [hinter, show ({0, 1} : Set ℝ) = {0} ∪ {1} by ext; simp [or_comm], measure_union_null (by simp) (by simp), mul_zero]
    have hae_fin : ∀ᵐ p ∂(coupleMeasure d μ ρ), tildeK d σ ρ μ p < ⊤ := by
      rw [ae_iff]
      have hmeas : MeasurableSet { p : (Fin d → ℝ) × ℝ | tildeK d σ ρ μ p < ⊤ } := by
        have hunion : { p : (Fin d → ℝ) × ℝ | tildeK d σ ρ μ p < ⊤ } =
            ⋃ j : ℕ, { p | tildeK d σ ρ μ p = ((j + 1 : ℕ) : ℕ∞) } := by
          ext p; simp only [Set.mem_ofPred_eq, mem_iUnion]
          constructor
          · intro hlt
            obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
            cases k with
            | zero =>
              exfalso
              have hge1 : ((1 : ℕ) : ℕ∞) ≤ tildeK d σ ρ μ p :=
                le_sInf fun m ⟨j, hm, _⟩ => by rw [hm]; exact_mod_cast Nat.succ_pos j
              rw [← hk] at hge1; norm_cast at hge1
            | succ j => exact ⟨j, hk.symm⟩
          · rintro ⟨j, hj⟩; rw [hj]; exact WithTop.coe_lt_top _
        rw [hunion]; exact MeasurableSet.iUnion (measurableSet_tildeK_eq hd hσ hρ μ)
      have hcomp : { p : (Fin d → ℝ) × ℝ | ¬tildeK d σ ρ μ p < ⊤ } = ({ p | tildeK d σ ρ μ p < ⊤ })ᶜ := rfl
      rw [hcomp, prob_compl_eq_one_sub hmeas, hfin, tsub_self]
    exact hae_u.and hae_fin
  exact ⟨hmatch, fun j => by rw [hmatch j]; rfl, hfin, hae⟩

/-- General transfer of `lintegral` between `stopTime` and `tildeK`, through one series over `pmfK`.
The version for the Bochner `integral` is `integral_comp_stopTime_eq_couple`. -/
lemma lintegral_comp_stopTime_eq_couple {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) {B : ℕ → Set (Fin d → ℝ)} (hB : IsCoveringEqualMass d σ ρ μ B)
    (f : ℕ → ℝ≥0∞) :
    (∫⁻ ω, f (stopTime d σ ρ μ B ω).toNat ∂(agrsLaw d σ ρ B) =
      ∑' j : ℕ, f (j + 1) * ENNReal.ofReal (pmfK d σ ρ μ B (j + 1))) ∧
    (∫⁻ p, f (tildeK d σ ρ μ p).toNat ∂(coupleMeasure d μ ρ) =
      ∑' j : ℕ, f (j + 1) * ENNReal.ofReal (pmfK d σ ρ μ B (j + 1))) := by
  have : IsProbabilityMeasure (agrsLaw d σ ρ B) := agrsLaw_isProb hd hσ hρ μ hB
  have : IsProbabilityMeasure (coupleMeasure d μ ρ) := coupleMeasure_isProb d μ hρ
  have hcp := coupleMeasure_tildeK_eq hd hσ hρ μ hB
  have h1 : ∫⁻ ω, f (stopTime d σ ρ μ B ω).toNat ∂(agrsLaw d σ ρ B) =
      ∑' j : ℕ, f (j + 1) * ENNReal.ofReal (pmfK d σ ρ μ B (j + 1)) := by
    have hpart : ∀ᵐ ω ∂(agrsLaw d σ ρ B),
        f (stopTime d σ ρ μ B ω).toNat =
          ∑' j : ℕ, ({ ω' | stopTime d σ ρ μ B ω' = ((j + 1 : ℕ) : ℕ∞) }).indicator (fun _ => f (j + 1)) ω := by
      have hae_fin : ∀ᵐ ω ∂(agrsLaw d σ ρ B), stopTime d σ ρ μ B ω < ⊤ := by
        rw [ae_iff]
        have hunion : { ω | stopTime d σ ρ μ B ω < ⊤ } =
            ⋃ j : ℕ, { ω | stopTime d σ ρ μ B ω = ((j + 1 : ℕ) : ℕ∞) } := by
          ext ω; simp only [Set.mem_ofPred_eq, mem_iUnion]
          constructor
          · intro hlt
            obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
            cases k with
            | zero =>
              exfalso
              have hge1 : ((1 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ B ω :=
                le_sInf fun m ⟨j, hm, _⟩ => by rw [hm]; exact_mod_cast Nat.succ_pos j
              rw [← hk] at hge1; norm_cast at hge1
            | succ j => exact ⟨j, hk.symm⟩
          · rintro ⟨j, hj⟩; rw [hj]; exact WithTop.coe_lt_top _
        have hmeas : MeasurableSet { ω | stopTime d σ ρ μ B ω < ⊤ } := by
          rw [hunion]; exact MeasurableSet.iUnion (measurableSet_stopTime_eq μ B)
        have hcomp : { ω | ¬stopTime d σ ρ μ B ω < ⊤ } = ({ ω | stopTime d σ ρ μ B ω < ⊤ })ᶜ := rfl
        rw [hcomp, prob_compl_eq_one_sub hmeas, (theorem_1_part5 hd hσ hρ μ hB).1, tsub_self]
      filter_upwards [hae_fin] with ω hlt
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
      cases k with
      | zero =>
        exfalso
        have hge1 : ((1 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ B ω :=
          le_sInf fun m ⟨j, hm, _⟩ => by rw [hm]; exact_mod_cast Nat.succ_pos j
        rw [← hk] at hge1; norm_cast at hge1
      | succ j0 =>
        have hk' : stopTime d σ ρ μ B ω = ((j0 + 1 : ℕ) : ℕ∞) := hk.symm
        rw [tsum_eq_single j0]
        · rw [hk', ENat.toNat_natCast,
            Set.indicator_of_mem (show ω ∈ { ω' | stopTime d σ ρ μ B ω' = ((j0 + 1 : ℕ) : ℕ∞) } from hk')]
        · intro j hj
          have hne : ω ∉ { ω' | stopTime d σ ρ μ B ω' = ((j + 1 : ℕ) : ℕ∞) } := by
            simp only [Set.mem_ofPred_eq, hk']
            intro heq
            have hnat : j0 + 1 = j + 1 := Nat.cast_inj.mp heq
            omega
          exact Set.indicator_of_notMem hne _
    rw [lintegral_congr_ae hpart, lintegral_tsum fun j =>
      (measurable_const.indicator (measurableSet_stopTime_eq μ B j)).aemeasurable]
    refine tsum_congr fun j => ?_
    rw [lintegral_indicator (measurableSet_stopTime_eq μ B j), setLIntegral_const,
      show agrsLaw d σ ρ B { ω | stopTime d σ ρ μ B ω = ((j + 1 : ℕ) : ℕ∞) } =
        ENNReal.ofReal (pmfK d σ ρ μ B (j + 1)) from (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm]
  have h2 : ∫⁻ p, f (tildeK d σ ρ μ p).toNat ∂(coupleMeasure d μ ρ) =
      ∑' j : ℕ, f (j + 1) * ENNReal.ofReal (pmfK d σ ρ μ B (j + 1)) := by
    have hpart : ∀ᵐ p ∂(coupleMeasure d μ ρ),
        f (tildeK d σ ρ μ p).toNat =
          ∑' j : ℕ, ({ p' | tildeK d σ ρ μ p' = ((j + 1 : ℕ) : ℕ∞) }).indicator (fun _ => f (j + 1)) p := by
      filter_upwards [hcp.2.2.2] with p ⟨_, hlt⟩
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
      cases k with
      | zero =>
        exfalso
        have hge1 : ((1 : ℕ) : ℕ∞) ≤ tildeK d σ ρ μ p :=
          le_sInf fun m ⟨j, hm, _⟩ => by rw [hm]; exact_mod_cast Nat.succ_pos j
        rw [← hk] at hge1; norm_cast at hge1
      | succ j0 =>
        have hk' : tildeK d σ ρ μ p = ((j0 + 1 : ℕ) : ℕ∞) := hk.symm
        rw [tsum_eq_single j0]
        · rw [hk', ENat.toNat_natCast,
            Set.indicator_of_mem (show p ∈ { p' | tildeK d σ ρ μ p' = ((j0 + 1 : ℕ) : ℕ∞) } from hk')]
        · intro j hj
          have hne : p ∉ { p' | tildeK d σ ρ μ p' = ((j + 1 : ℕ) : ℕ∞) } := by
            simp only [Set.mem_ofPred_eq, hk']
            intro heq
            have hnat : j0 + 1 = j + 1 := Nat.cast_inj.mp heq
            omega
          exact Set.indicator_of_notMem hne _
    rw [lintegral_congr_ae hpart, lintegral_tsum fun j =>
      (measurable_const.indicator (measurableSet_tildeK_eq hd hσ hρ μ j)).aemeasurable]
    refine tsum_congr fun j => ?_
    rw [lintegral_indicator (measurableSet_tildeK_eq hd hσ hρ μ j), setLIntegral_const, hcp.1 j,
      show agrsLaw d σ ρ B { ω | stopTime d σ ρ μ B ω = ((j + 1 : ℕ) : ℕ∞) } =
        ENNReal.ofReal (pmfK d σ ρ μ B (j + 1)) from (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm]
  exact ⟨h1, h2⟩

lemma measurable_comp_stopTime {d : ℕ} {σ ρ : ℝ} (μ : Fin d → ℝ) (B : ℕ → Set (Fin d → ℝ))
    (f : ℕ → ℝ) : Measurable (fun ω => f (stopTime d σ ρ μ B ω).toNat) := by
  have hK : Measurable (fun ω => (stopTime d σ ρ μ B ω).toNat) := by
    intro s _
    rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
    refine MeasurableSet.biUnion s.to_countable fun n _ => ?_
    cases n with
    | zero =>
      have heq : (fun ω => (stopTime d σ ρ μ B ω).toNat) ⁻¹' {0} =
          (⋃ j : ℕ, { ω | stopTime d σ ρ μ B ω = ((j + 1 : ℕ) : ℕ∞) })ᶜ := by
        ext ω; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · rintro h0 ⟨j, hj⟩; rw [hj] at h0; simp at h0
        · intro h
          cases hk : stopTime d σ ρ μ B ω with
          | top => rfl
          | coe k =>
            cases k with
            | zero => rfl
            | succ j => exact absurd ⟨j, hk⟩ h
      rw [heq]; exact (MeasurableSet.iUnion (measurableSet_stopTime_eq μ B)).compl
    | succ j =>
      have heq : (fun ω => (stopTime d σ ρ μ B ω).toNat) ⁻¹' {j + 1} =
          { ω | stopTime d σ ρ μ B ω = ((j + 1 : ℕ) : ℕ∞) } := by
        ext ω; simp only [mem_preimage, mem_singleton_iff, Set.mem_ofPred_eq]
        cases hk : stopTime d σ ρ μ B ω with
        | top => simp only [ENat.toNat_top, Nat.zero_ne_add_one, false_iff]; exact WithTop.top_ne_coe
        | coe k =>
          rw [ENat.toNat_natCast, Nat.cast_inj]
      rw [heq]; exact measurableSet_stopTime_eq μ B j
  exact (measurable_of_countable f).comp hK

lemma measurable_comp_tildeK {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) (f : ℕ → ℝ) : Measurable (fun p => f (tildeK d σ ρ μ p).toNat) := by
  have hK : Measurable (fun p => (tildeK d σ ρ μ p).toNat) := by
    intro s _
    rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
    refine MeasurableSet.biUnion s.to_countable fun n _ => ?_
    cases n with
    | zero =>
      have heq : (fun p => (tildeK d σ ρ μ p).toNat) ⁻¹' {0} =
          (⋃ j : ℕ, { p | tildeK d σ ρ μ p = ((j + 1 : ℕ) : ℕ∞) })ᶜ := by
        ext p; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · rintro h0 ⟨j, hj⟩; rw [hj] at h0; simp at h0
        · intro h
          cases hk : tildeK d σ ρ μ p with
          | top => rfl
          | coe k =>
            cases k with
            | zero => rfl
            | succ j => exact absurd ⟨j, hk⟩ h
      rw [heq]; exact (MeasurableSet.iUnion (measurableSet_tildeK_eq hd hσ hρ μ)).compl
    | succ j =>
      have heq : (fun p => (tildeK d σ ρ μ p).toNat) ⁻¹' {j + 1} =
          { p | tildeK d σ ρ μ p = ((j + 1 : ℕ) : ℕ∞) } := by
        ext p; simp only [mem_preimage, mem_singleton_iff, Set.mem_ofPred_eq]
        cases hk : tildeK d σ ρ μ p with
        | top => simp only [ENat.toNat_top, Nat.zero_ne_add_one, false_iff]; exact WithTop.top_ne_coe
        | coe k =>
          rw [ENat.toNat_natCast, Nat.cast_inj]
      rw [heq]; exact measurableSet_tildeK_eq hd hσ hρ μ j
  exact (measurable_of_countable f).comp hK

lemma integral_comp_stopTime_eq_couple {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) {B : ℕ → Set (Fin d → ℝ)} (hB : IsCoveringEqualMass d σ ρ μ B)
    (f : ℕ → ℝ) (hf_nn : ∀ k : ℕ, 0 ≤ f k) :
    (Integrable (fun ω => f (stopTime d σ ρ μ B ω).toNat) (agrsLaw d σ ρ B) ↔
      Integrable (fun p => f (tildeK d σ ρ μ p).toNat) (coupleMeasure d μ ρ)) ∧
    (∫ ω, f (stopTime d σ ρ μ B ω).toNat ∂(agrsLaw d σ ρ B) =
      ∫ p, f (tildeK d σ ρ μ p).toNat ∂(coupleMeasure d μ ρ)) ∧
    (Integrable (fun ω => f (stopTime d σ ρ μ B ω).toNat) (agrsLaw d σ ρ B) →
      Summable (fun j : ℕ => f (j + 1) * pmfK d σ ρ μ B (j + 1)) ∧
      ∫ ω, f (stopTime d σ ρ μ B ω).toNat ∂(agrsLaw d σ ρ B) =
        ∑' j : ℕ, f (j + 1) * pmfK d σ ρ μ B (j + 1)) := by
  have hlin := lintegral_comp_stopTime_eq_couple hd hσ hρ μ hB (fun k => ENNReal.ofReal (f k))
  have hen : ∀ k : ℕ, ‖f k‖ₑ = ENNReal.ofReal (f k) := fun k => Real.enorm_eq_ofReal (hf_nn k)
  have hint_iff : Integrable (fun ω => f (stopTime d σ ρ μ B ω).toNat) (agrsLaw d σ ρ B) ↔
      Integrable (fun p => f (tildeK d σ ρ μ p).toNat) (coupleMeasure d μ ρ) := by
    simp only [Integrable, HasFiniteIntegral, hen,
      (measurable_comp_stopTime μ B f).aestronglyMeasurable,
      (measurable_comp_tildeK hd hσ hρ μ f).aestronglyMeasurable, true_and, hlin.1, hlin.2]
  have heq : ∫ ω, f (stopTime d σ ρ μ B ω).toNat ∂(agrsLaw d σ ρ B) =
      ∫ p, f (tildeK d σ ρ μ p).toNat ∂(coupleMeasure d μ ρ) := by
    by_cases hi : Integrable (fun ω => f (stopTime d σ ρ μ B ω).toNat) (agrsLaw d σ ρ B)
    · have hi' := hint_iff.mp hi
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => hf_nn _) hi.aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => hf_nn _) hi'.aestronglyMeasurable,
        hlin.1, hlin.2]
    · have hi' : ¬Integrable (fun p => f (tildeK d σ ρ μ p).toNat) (coupleMeasure d μ ρ) :=
        fun h => hi (hint_iff.mpr h)
      rw [integral_undef hi, integral_undef hi']
  refine ⟨hint_iff, heq, fun hi => ?_⟩
  have hlt_top : (∑' j : ℕ, ENNReal.ofReal (f (j + 1) * pmfK d σ ρ μ B (j + 1))) < ∞ := by
    have hrew : (fun j : ℕ => ENNReal.ofReal (f (j + 1) * pmfK d σ ρ μ B (j + 1))) =
        fun j => ENNReal.ofReal (f (j + 1)) * ENNReal.ofReal (pmfK d σ ρ μ B (j + 1)) := by
      ext j; exact ENNReal.ofReal_mul (hf_nn (j + 1))
    rw [hrew, ← hlin.1]
    have hfin := hi.2
    simp only [HasFiniteIntegral, hen] at hfin
    exact hfin
  have hs : Summable (fun j : ℕ => f (j + 1) * pmfK d σ ρ μ B (j + 1)) :=
    ENNReal.summable_toReal hlt_top.ne |>.congr fun j =>
      ENNReal.toReal_ofReal (mul_nonneg (hf_nn (j + 1)) (pmfK_pos hd hσ hρ μ hB j).le)
  have htsum : ∫ ω, f (stopTime d σ ρ μ B ω).toNat ∂(agrsLaw d σ ρ B) =
      ∑' j : ℕ, f (j + 1) * pmfK d σ ρ μ B (j + 1) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => hf_nn _) hi.aestronglyMeasurable,
      hlin.1]
    have hrew : (fun j : ℕ => ENNReal.ofReal (f (j + 1)) * ENNReal.ofReal (pmfK d σ ρ μ B (j + 1))) =
        fun j => ENNReal.ofReal (f (j + 1) * pmfK d σ ρ μ B (j + 1)) := by
      ext j; exact (ENNReal.ofReal_mul (hf_nn (j + 1))).symm
    rw [hrew, ← ENNReal.ofReal_tsum_of_nonneg
      (fun j => mul_nonneg (hf_nn (j + 1)) (pmfK_pos hd hσ hρ μ hB j).le) hs,
      ENNReal.toReal_ofReal (tsum_nonneg fun j => mul_nonneg (hf_nn (j + 1)) (pmfK_pos hd hσ hρ μ hB j).le)]
  exact ⟨hs, htsum⟩

/-- Lemma 3.2(2) (Eq. 3.4): Universal 1D level bound `L_{j+1}^μ < (33/10) / w_j`. -/
lemma agrsLevel_one_lt_inv_refMass {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin 1 → ℝ) (j : ℕ) :
    agrsLevel 1 σ ρ μ (j + 1) < (33 / 10 : ℝ) / refMass 1 σ ρ j := by
  have hwj : 0 < refMass 1 σ ρ j := (refSeq_strict_mono le_rfl hσ hρ j).2.2.2.1
  rw [lt_div_iff₀ hwj]
  cases j with
  | zero =>
    rw [agrsLevel_one_eq_one hσ hρ μ, refMass_zero 1 hσ hρ]; norm_num
  | succ m =>
    -- Use L_{m+2}^μ ≤ ∑_{i=0}^{m+1} 1 / w_i and w_{m+1} / w_i ≤ √e * 3^{-(m+1-i)/2}
    have hL_le : agrsLevel 1 σ ρ μ (m + 2) ≤ ∑ i ∈ Finset.range (m + 2), 1 / refMass 1 σ ρ i := by
      have aux : ∀ n : ℕ, agrsLevel 1 σ ρ μ n ≤ ∑ i ∈ Finset.range n, 1 / refMass 1 σ ρ i := by
        intro n
        induction n with
        | zero => simp [agrsLevel]
        | succ n ih =>
          change agrsLevel 1 σ ρ μ n + agrsSurvival 1 σ ρ μ (n + 1) / refMass 1 σ ρ n ≤ _
          rw [Finset.sum_range_succ]
          have hS := agrsSurvival_le_one le_rfl hσ hρ μ n
          have hw := (refSeq_strict_mono le_rfl hσ hρ n).2.2.2.1
          linarith [div_le_div_of_nonneg_right hS hw.le]
      exact aux (m + 2)
    have hvol_pref : ∀ k : ℕ, 1 ≤ k →
        Real.exp (-(1 / 2 : ℝ)) * Real.sqrt (2 / Real.pi) * refNormRadius 1 σ ρ k ≤ refMass 1 σ ρ k ∧
        refMass 1 σ ρ k < Real.sqrt (2 / Real.pi) * refNormRadius 1 σ ρ k := by
      intro k hk
      have h1 := refMass_ge_exp_volume le_rfl hσ hρ hk
      have h2 := refMass_lt_volume le_rfl hσ hρ hk
      have hpref : (refNormRadius 1 σ ρ k) ^ 1 /
          (2 ^ (((1 : ℕ) : ℝ) / 2) * Real.Gamma (((1 : ℕ) : ℝ) / 2 + 1)) =
          Real.sqrt (2 / Real.pi) * refNormRadius 1 σ ρ k := by
        have h1' : ((1 : ℕ) : ℝ) / 2 = 1 / 2 := by norm_num
        rw [h1', pow_one, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
          ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_two]
        have h2' := Real.mul_self_sqrt zero_le_two
        field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
        rw [Real.sq_sqrt zero_le_two]
      rw [hpref] at h1 h2
      have hR1 : refNormRadius 1 σ ρ k < 1 := refNormRadius_one_lt_one hσ hρ hk
      have hexp : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-(refNormRadius 1 σ ρ k) ^ 2 / 2) :=
        Real.exp_le_exp.mpr (by nlinarith [refNormRadius_pos le_rfl hσ hρ hk])
      have hpos : 0 < Real.sqrt (2 / Real.pi) * refNormRadius 1 σ ρ k :=
        mul_pos (Real.sqrt_pos.mpr (by positivity)) (refNormRadius_pos le_rfl hσ hρ hk)
      exact ⟨le_trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hexp hpos.le) h1, h2⟩
    have hratio : ∀ i : ℕ, i ≤ m →
        refMass 1 σ ρ (m + 1) / refMass 1 σ ρ i <
          Real.exp (1 / 2 : ℝ) * (1 / Real.sqrt 3) ^ (m + 1 - i) := by
      intro i hi
      cases i with
      | zero =>
        rw [refMass_zero 1 hσ hρ, div_one, Nat.sub_zero]
        have hup := (hvol_pref (m + 1) (by omega)).2
        have hgeom := refNormRadius_sq_le_geom le_rfl hσ hρ m
        have hR1 : (refNormRadius 1 σ ρ 1) ^ 2 < 1 := by simpa using (refNormRadius_one_sq le_rfl hσ hρ).2
        have hR_le : refNormRadius 1 σ ρ (m + 1) < (1 / Real.sqrt 3) ^ m := by
          have hsq : (refNormRadius 1 σ ρ (m + 1)) ^ 2 < ((1 / Real.sqrt 3) ^ m) ^ 2 := by
            have h13 : ((1 : ℕ) : ℝ) / ((1 : ℕ) + 2 : ℝ) = 1 / 3 := by norm_num
            rw [h13] at hgeom
            have hrhs : ((1 / Real.sqrt 3) ^ m) ^ 2 = (1 / 3 : ℝ) ^ m := by
              rw [← pow_mul, mul_comm, pow_mul, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
            rw [hrhs]
            exact lt_of_le_of_lt hgeom (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 3) m])
          have hpos := refNormRadius_pos le_rfl hσ hρ (by omega : 1 ≤ m + 1)
          nlinarith [pow_pos (div_pos one_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))) m]
        have hconst : Real.sqrt (2 / Real.pi) * Real.sqrt 3 < Real.exp (1 / 2 : ℝ) := by
          have hpi : 3 < Real.pi := by linarith [Real.pi_gt_d2]
          have he : 2 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          have hsq1 : (Real.sqrt (2 / Real.pi) * Real.sqrt 3) ^ 2 = 6 / Real.pi := by
            rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]; ring
          have hsq2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
            rw [sq, ← Real.exp_add]; norm_num
          have hlt : 6 / Real.pi < 2 := by rw [div_lt_iff₀ Real.pi_pos]; linarith
          nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.sqrt_nonneg (2 / Real.pi), Real.sqrt_nonneg 3]
        have hpow_rw : (1 / Real.sqrt 3) ^ (m + 1) = (1 / Real.sqrt 3) ^ m / Real.sqrt 3 := by
          rw [pow_succ]; ring
        rw [hpow_rw]
        calc refMass 1 σ ρ (m + 1)
            < Real.sqrt (2 / Real.pi) * refNormRadius 1 σ ρ (m + 1) := hup
          _ < Real.sqrt (2 / Real.pi) * (1 / Real.sqrt 3) ^ m :=
              mul_lt_mul_of_pos_left hR_le (Real.sqrt_pos.mpr (by positivity))
          _ = (Real.sqrt (2 / Real.pi) * Real.sqrt 3) * ((1 / Real.sqrt 3) ^ m / Real.sqrt 3) := by
              field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
          _ < Real.exp (1 / 2 : ℝ) * ((1 / Real.sqrt 3) ^ m / Real.sqrt 3) :=
              mul_lt_mul_of_pos_right hconst (by positivity)
      | succ i' =>
        have hi1 : 1 ≤ i' + 1 := by omega
        have hup := (hvol_pref (m + 1) (by omega)).2
        have hlo := (hvol_pref (i' + 1) hi1).1
        have hR_le : refNormRadius 1 σ ρ (m + 1) ≤
            refNormRadius 1 σ ρ (i' + 1) * (1 / Real.sqrt 3) ^ (m + 1 - (i' + 1)) := by
          have ht0 := noiseRatio_pos hσ hρ
          have h1 := scaledRad_add_le hσ hρ hi1 (m + 1 - (i' + 1))
          rw [Nat.add_sub_of_le (by omega : i' + 1 ≤ m + 1)] at h1
          have hpow_eq : (3 : ℝ) ^ (-((m + 1 - (i' + 1) : ℕ) : ℝ) / 2) =
              (1 / Real.sqrt 3) ^ (m + 1 - (i' + 1)) := by
            rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
              show ((m + 1 - (i' + 1) : ℕ) : ℝ) / 2 = (1 / 2 : ℝ) * ((m + 1 - (i' + 1) : ℕ) : ℝ) by ring,
              Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.sqrt_eq_rpow, Real.rpow_natCast,
              ← inv_pow, ← one_div]
          rw [hpow_eq] at h1
          unfold scaledRad at h1
          have := mul_le_mul_of_nonneg_left h1 ht0.le
          have hrew1 : noiseRatio σ ρ * (refNormRadius 1 σ ρ (m + 1) / noiseRatio σ ρ) =
              refNormRadius 1 σ ρ (m + 1) := mul_div_cancel₀ _ ht0.ne'
          have hrew2 : noiseRatio σ ρ *
              (refNormRadius 1 σ ρ (i' + 1) / noiseRatio σ ρ * (1 / Real.sqrt 3) ^ (m + 1 - (i' + 1))) =
              refNormRadius 1 σ ρ (i' + 1) * (1 / Real.sqrt 3) ^ (m + 1 - (i' + 1)) := by
            field_simp [ht0.ne']
          linarith
        have hw_pos : 0 < refMass 1 σ ρ (i' + 1) := (refSeq_strict_mono le_rfl hσ hρ (i' + 1)).2.2.2.1
        have hden_pos : 0 < Real.exp (-(1 / 2 : ℝ)) * Real.sqrt (2 / Real.pi) * refNormRadius 1 σ ρ (i' + 1) :=
          mul_pos (mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity)))
            (refNormRadius_pos le_rfl hσ hρ hi1)
        calc refMass 1 σ ρ (m + 1) / refMass 1 σ ρ (i' + 1)
            < (Real.sqrt (2 / Real.pi) * refNormRadius 1 σ ρ (m + 1)) / refMass 1 σ ρ (i' + 1) :=
              div_lt_div_of_pos_right hup hw_pos
          _ ≤ (Real.sqrt (2 / Real.pi) * refNormRadius 1 σ ρ (m + 1)) /
                (Real.exp (-(1 / 2 : ℝ)) * Real.sqrt (2 / Real.pi) * refNormRadius 1 σ ρ (i' + 1)) :=
              div_le_div_of_nonneg_left
                (mul_nonneg (Real.sqrt_nonneg _) (refNormRadius_pos le_rfl hσ hρ (by omega)).le) hden_pos hlo
          _ ≤ (Real.sqrt (2 / Real.pi) * (refNormRadius 1 σ ρ (i' + 1) * (1 / Real.sqrt 3) ^ (m + 1 - (i' + 1)))) /
                (Real.exp (-(1 / 2 : ℝ)) * Real.sqrt (2 / Real.pi) * refNormRadius 1 σ ρ (i' + 1)) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR_le (Real.sqrt_nonneg _)) hden_pos.le
          _ = Real.exp (1 / 2 : ℝ) * (1 / Real.sqrt 3) ^ (m + 1 - (i' + 1)) := by
              rw [Real.exp_neg]
              field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 / Real.pi)).ne',
                (refNormRadius_pos le_rfl hσ hρ hi1).ne', (Real.exp_pos (1 / 2 : ℝ)).ne']
    have hprod_le : agrsLevel 1 σ ρ μ (m + 2) * refMass 1 σ ρ (m + 1) ≤
        1 + ∑ i ∈ Finset.range (m + 1), refMass 1 σ ρ (m + 1) / refMass 1 σ ρ i := by
      calc agrsLevel 1 σ ρ μ (m + 2) * refMass 1 σ ρ (m + 1)
          ≤ (∑ i ∈ Finset.range (m + 2), 1 / refMass 1 σ ρ i) * refMass 1 σ ρ (m + 1) :=
            mul_le_mul_of_nonneg_right hL_le hwj.le
        _ = ∑ i ∈ Finset.range (m + 2), refMass 1 σ ρ (m + 1) / refMass 1 σ ρ i := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i ∈ Finset.range (m + 1), refMass 1 σ ρ (m + 1) / refMass 1 σ ρ i) +
              refMass 1 σ ρ (m + 1) / refMass 1 σ ρ (m + 1) := Finset.sum_range_succ _ _
        _ = 1 + ∑ i ∈ Finset.range (m + 1), refMass 1 σ ρ (m + 1) / refMass 1 σ ρ i := by
            rw [div_self hwj.ne', add_comm]
    have hsum_lt : ∑ i ∈ Finset.range (m + 1), refMass 1 σ ρ (m + 1) / refMass 1 σ ρ i <
        Real.exp (1 / 2 : ℝ) / (Real.sqrt 3 - 1) := by
      have h1 : ∑ i ∈ Finset.range (m + 1), refMass 1 σ ρ (m + 1) / refMass 1 σ ρ i <
          ∑ i ∈ Finset.range (m + 1), Real.exp (1 / 2 : ℝ) * (1 / Real.sqrt 3) ^ (m + 1 - i) :=
        Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ fun i hi =>
          hratio i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      have h2 : ∑ i ∈ Finset.range (m + 1), Real.exp (1 / 2 : ℝ) * (1 / Real.sqrt 3) ^ (m + 1 - i) =
          Real.exp (1 / 2 : ℝ) * ((1 / Real.sqrt 3) * ∑ k ∈ Finset.range (m + 1), (1 / Real.sqrt 3) ^ k) := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.mul_sum]
        have hrev := Finset.sum_range_reflect (fun k => (1 / Real.sqrt 3) ^ (k + 1)) (m + 1)
        rw [show ∑ k ∈ Finset.range (m + 1), (1 / Real.sqrt 3) * (1 / Real.sqrt 3) ^ k =
            ∑ k ∈ Finset.range (m + 1), (1 / Real.sqrt 3) ^ (k + 1) from
            Finset.sum_congr rfl fun k _ => (pow_succ' _ k).symm, ← hrev]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show m + 1 - 1 - i + 1 = m + 1 - i by omega]
      have h3 : (1 / Real.sqrt 3) * ∑ k ∈ Finset.range (m + 1), (1 / Real.sqrt 3) ^ k ≤
          1 / (Real.sqrt 3 - 1) := by
        have hrt3 : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt zero_le_one]; norm_num
        have hne : (1 / Real.sqrt 3 : ℝ) ≠ 1 := (div_lt_one (by linarith)).mpr hrt3 |>.ne
        rw [geom_sum_eq hne]
        have hnn : 0 ≤ (1 / Real.sqrt 3) ^ (m + 1) := by positivity
        have h1sub : 0 < 1 - 1 / Real.sqrt 3 := by linarith [(div_lt_one (by linarith : 0 < Real.sqrt 3)).mpr hrt3]
        have hrew_frac : ((1 / Real.sqrt 3) ^ (m + 1) - 1) / (1 / Real.sqrt 3 - 1) =
            (1 - (1 / Real.sqrt 3) ^ (m + 1)) / (1 - 1 / Real.sqrt 3) := by
          rw [← neg_div_neg_eq]; congr 1 <;> ring
        rw [hrew_frac]
        have hle : (1 - (1 / Real.sqrt 3) ^ (m + 1)) / (1 - 1 / Real.sqrt 3) ≤
            1 / (1 - 1 / Real.sqrt 3) := div_le_div_of_nonneg_right (by linarith) h1sub.le
        have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 1 / Real.sqrt 3)
        have hsimp : (1 / Real.sqrt 3) * (1 / (1 - 1 / Real.sqrt 3)) = 1 / (Real.sqrt 3 - 1) := by
          have hrt3_ne : Real.sqrt 3 ≠ 0 := by linarith
          have hsub_ne : Real.sqrt 3 - 1 ≠ 0 := by linarith
          field_simp [hrt3_ne, hsub_ne, h1sub.ne']
        linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (1 / 2 : ℝ)).le
      rw [h2] at h1
      linarith [show Real.exp (1 / 2 : ℝ) * (1 / (Real.sqrt 3 - 1)) = Real.exp (1 / 2 : ℝ) / (Real.sqrt 3 - 1) by ring]
    have hconst : 1 + Real.exp (1 / 2 : ℝ) / (Real.sqrt 3 - 1) < 33 / 10 := by
      have he_half : Real.exp (1 / 2 : ℝ) < 1.65 := by
        have he : Real.exp 1 < 2.7225 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hrt3 : 1.732 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hdiv : Real.exp (1 / 2 : ℝ) / (Real.sqrt 3 - 1) < 1.65 / 0.732 := by
        calc Real.exp (1 / 2 : ℝ) / (Real.sqrt 3 - 1)
            < 1.65 / (Real.sqrt 3 - 1) := div_lt_div_of_pos_right he_half (by linarith)
          _ < 1.65 / 0.732 := div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
      linarith
    linarith

/-- Lemma 3.2(3) (Eq. 3.5): Uniform scaled level bounds before and after crossover `J(t)`. -/
lemma noiseRatio_mul_agrsLevel_le {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (μ : Fin 1 → ℝ) :
    (∀ k : ℕ, 1 ≤ k → k ≤ crossoverIndex σ ρ →
      noiseRatio σ ρ * agrsLevel 1 σ ρ μ k ≤
        6 * (3 : ℝ) ^ (-((crossoverIndex σ ρ - k : ℕ) : ℝ) / 2)) ∧
    (∀ k : ℕ, 1 ≤ k →
      noiseRatio σ ρ * agrsLevel 1 σ ρ μ k ≤
        13 * (3 : ℝ) ^ (((k - crossoverIndex σ ρ : ℕ) : ℝ) / 2)) := by
  set t := noiseRatio σ ρ
  set J := crossoverIndex σ ρ
  have ht0 : 0 < t := noiseRatio_pos hσ hρ
  have hJ := crossoverIndex_mem hσ hρ
  have hyJ := scaledRad_crossover_gt hσ hρ
  have hbefore : ∀ k : ℕ, 1 ≤ k → k ≤ J →
      t * agrsLevel 1 σ ρ μ k ≤ 6 * (3 : ℝ) ^ (-((J - k : ℕ) : ℝ) / 2) := by
    intro k hk1 hkJ
    by_cases hk : k = 1
    · rw [hk, agrsLevel_one_eq_one hσ hρ μ, mul_one]
      have hRJ_gt : t / Real.sqrt 2 < refNormRadius 1 σ ρ J := by
        have hmul : t * scaledRad σ ρ J = refNormRadius 1 σ ρ J := by
          unfold scaledRad; dsimp only [t]; exact mul_div_cancel₀ _ (noiseRatio_pos hσ hρ).ne'
        have := mul_lt_mul_of_pos_left hyJ ht0
        linarith [show t * (1 / Real.sqrt 2) = t / Real.sqrt 2 by ring]
      have hRJ_le : refNormRadius 1 σ ρ J ≤ (3 : ℝ) ^ (-((J - 1 : ℕ) : ℝ) / 2) := by
        have hgeom := refNormRadius_sq_le_geom le_rfl hσ hρ (J - 1)
        rw [Nat.sub_add_cancel hJ.1] at hgeom
        have hR1 : (refNormRadius 1 σ ρ 1) ^ 2 < 1 := by simpa using (refNormRadius_one_sq le_rfl hσ hρ).2
        have h13 : ((1 : ℕ) : ℝ) / ((1 : ℕ) + 2 : ℝ) = 1 / 3 := by norm_num
        rw [h13] at hgeom
        have hsq : (refNormRadius 1 σ ρ J) ^ 2 ≤ ((3 : ℝ) ^ (-((J - 1 : ℕ) : ℝ) / 2)) ^ 2 := by
          rw [← Real.rpow_natCast ((3 : ℝ) ^ _) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
            show (-((J - 1 : ℕ) : ℝ) / 2) * (2 : ℕ) = -((J - 1 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast, ← inv_pow, ← one_div]
          calc (refNormRadius 1 σ ρ J) ^ 2
              ≤ (refNormRadius 1 σ ρ 1) ^ 2 * (1 / 3 : ℝ) ^ (J - 1) := hgeom
            _ ≤ 1 * (1 / 3 : ℝ) ^ (J - 1) := mul_le_mul_of_nonneg_right hR1.le (by positivity)
            _ = (1 / 3 : ℝ) ^ (J - 1) := one_mul _
        nlinarith [refNormRadius_pos le_rfl hσ hρ hJ.1, (by positivity : 0 < (3 : ℝ) ^ (-((J - 1 : ℕ) : ℝ) / 2))]
      have hrt2 : Real.sqrt 2 < 6 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have ht_lt : t < Real.sqrt 2 * (3 : ℝ) ^ (-((J - 1 : ℕ) : ℝ) / 2) := by
        have h := lt_of_lt_of_le hRJ_gt hRJ_le
        rwa [div_lt_iff₀ (Real.sqrt_pos.mpr zero_lt_two), mul_comm] at h
      nlinarith [show (0 : ℝ) < (3 : ℝ) ^ (-((J - 1 : ℕ) : ℝ) / 2) by positivity]
    · have hk2 : 2 ≤ k := by omega
      have hkm1 : 1 ≤ k - 1 := by omega
      have hL := agrsLevel_one_lt_inv_refMass hσ hρ μ (k - 1)
      rw [Nat.sub_add_cancel hk1] at hL
      -- Lower bound w_{k-1} ≥ √(2/(π e)) R_{k-1} ≥ √(2/(π e)) R_J 3^{(J-k+1)/2} > (1/√(π e)) t 3^{(J-k+1)/2}
      have hRJ_le : refNormRadius 1 σ ρ J ≤
          refNormRadius 1 σ ρ (k - 1) * (3 : ℝ) ^ (-((J - (k - 1) : ℕ) : ℝ) / 2) := by
        have h1 := scaledRad_add_le hσ hρ hkm1 (J - (k - 1))
        rw [Nat.add_sub_of_le (by omega : k - 1 ≤ J)] at h1
        unfold scaledRad at h1
        have := mul_le_mul_of_nonneg_left h1 ht0.le
        have hrew1 : t * (refNormRadius 1 σ ρ J / t) = refNormRadius 1 σ ρ J := mul_div_cancel₀ _ ht0.ne'
        have hrew2 : t * (refNormRadius 1 σ ρ (k - 1) / t * (3 : ℝ) ^ (-((J - (k - 1) : ℕ) : ℝ) / 2)) =
            refNormRadius 1 σ ρ (k - 1) * (3 : ℝ) ^ (-((J - (k - 1) : ℕ) : ℝ) / 2) := by field_simp [ht0.ne']
        linarith
      have hRkm1_gt : (t / Real.sqrt 2) * (3 : ℝ) ^ (((J - (k - 1) : ℕ) : ℝ) / 2) <
          refNormRadius 1 σ ρ (k - 1) := by
        have hRJ_gt : t / Real.sqrt 2 < refNormRadius 1 σ ρ J := by
          have hmul : t * scaledRad σ ρ J = refNormRadius 1 σ ρ J := by
            unfold scaledRad; dsimp only [t]; exact mul_div_cancel₀ _ (noiseRatio_pos hσ hρ).ne'
          have := mul_lt_mul_of_pos_left hyJ ht0
          linarith [show t * (1 / Real.sqrt 2) = t / Real.sqrt 2 by ring]
        have hlt := lt_of_lt_of_le hRJ_gt hRJ_le
        have hmul := mul_lt_mul_of_pos_right hlt (by positivity : 0 < (3 : ℝ) ^ (((J - (k - 1) : ℕ) : ℝ) / 2))
        have hcancel : (3 : ℝ) ^ (-((J - (k - 1) : ℕ) : ℝ) / 2) * (3 : ℝ) ^ (((J - (k - 1) : ℕ) : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
            show -((J - (k - 1) : ℕ) : ℝ) / 2 + ((J - (k - 1) : ℕ) : ℝ) / 2 = 0 by ring, Real.rpow_zero]
        rwa [mul_assoc, hcancel, mul_one] at hmul
      have hw_gt : Real.exp (-(1 / 2 : ℝ)) * Real.sqrt (1 / Real.pi) * t *
          (3 : ℝ) ^ (((J - (k - 1) : ℕ) : ℝ) / 2) < refMass 1 σ ρ (k - 1) := by
        have hge := refMass_ge_exp_volume le_rfl hσ hρ hkm1
        have hpref : (refNormRadius 1 σ ρ (k - 1)) ^ 1 /
            (2 ^ (((1 : ℕ) : ℝ) / 2) * Real.Gamma (((1 : ℕ) : ℝ) / 2 + 1)) =
            Real.sqrt (2 / Real.pi) * refNormRadius 1 σ ρ (k - 1) := by
          have h1' : ((1 : ℕ) : ℝ) / 2 = 1 / 2 := by norm_num
          rw [h1', pow_one, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
            ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_two]
          have h2' := Real.mul_self_sqrt zero_le_two
          field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
          rw [Real.sq_sqrt zero_le_two]
        rw [hpref] at hge
        have hR1 : refNormRadius 1 σ ρ (k - 1) < 1 := refNormRadius_one_lt_one hσ hρ hkm1
        have hexp : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-(refNormRadius 1 σ ρ (k - 1)) ^ 2 / 2) :=
          Real.exp_le_exp.mpr (by nlinarith [refNormRadius_pos le_rfl hσ hρ hkm1])
        have hrt_eq : Real.sqrt (2 / Real.pi) * (t / Real.sqrt 2) = Real.sqrt (1 / Real.pi) * t := by
          rw [Real.sqrt_div zero_le_two, Real.sqrt_div zero_le_one, Real.sqrt_one]
          field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
        have hpos_R : 0 < Real.sqrt (2 / Real.pi) * refNormRadius 1 σ ρ (k - 1) :=
          mul_pos (Real.sqrt_pos.mpr (by positivity)) (refNormRadius_pos le_rfl hσ hρ hkm1)
        calc Real.exp (-(1 / 2 : ℝ)) * Real.sqrt (1 / Real.pi) * t * (3 : ℝ) ^ (((J - (k - 1) : ℕ) : ℝ) / 2)
            = Real.exp (-(1 / 2 : ℝ)) * (Real.sqrt (2 / Real.pi) *
                ((t / Real.sqrt 2) * (3 : ℝ) ^ (((J - (k - 1) : ℕ) : ℝ) / 2))) := by
              rw [← mul_assoc (Real.sqrt (2 / Real.pi)), hrt_eq]; ring
          _ < Real.exp (-(1 / 2 : ℝ)) * (Real.sqrt (2 / Real.pi) * refNormRadius 1 σ ρ (k - 1)) :=
              mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hRkm1_gt (Real.sqrt_pos.mpr (by positivity)))
                (Real.exp_pos _)
          _ ≤ Real.exp (-(refNormRadius 1 σ ρ (k - 1)) ^ 2 / 2) *
                (Real.sqrt (2 / Real.pi) * refNormRadius 1 σ ρ (k - 1)) :=
              mul_le_mul_of_nonneg_right hexp hpos_R.le
          _ ≤ refMass 1 σ ρ (k - 1) := hge
      have hidx : ((J - (k - 1) : ℕ) : ℝ) / 2 = ((J - k : ℕ) : ℝ) / 2 + 1 / 2 := by
        have hnat : J - (k - 1) = (J - k) + 1 := by omega
        rw [hnat]; push_cast; ring
      have h3split : (3 : ℝ) ^ (((J - (k - 1) : ℕ) : ℝ) / 2) =
          (3 : ℝ) ^ (((J - k : ℕ) : ℝ) / 2) * Real.sqrt 3 := by
        rw [hidx, Real.rpow_add (by norm_num : (0 : ℝ) < 3), ← Real.sqrt_eq_rpow]
      have hconst : (33 / 10 : ℝ) / (Real.exp (-(1 / 2 : ℝ)) * Real.sqrt (1 / Real.pi) * Real.sqrt 3) < 6 := by
        rw [div_lt_iff₀ (by positivity)]
        have hpi : Real.pi < 3.15 := Real.pi_lt_d2
        have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hsq : (6 * (Real.exp (-(1 / 2 : ℝ)) * Real.sqrt (1 / Real.pi) * Real.sqrt 3)) ^ 2 =
            108 / (Real.pi * Real.exp 1) := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num),
            ← Real.exp_nat_mul]
          norm_num; rw [Real.exp_neg]; ring
        have hlt : (33 / 10 : ℝ) ^ 2 < 108 / (Real.pi * Real.exp 1) := by
          rw [lt_div_iff₀ (by positivity)]
          have : Real.pi * Real.exp 1 < 3.15 * 2.72 := mul_lt_mul'' hpi he Real.pi_pos.le (Real.exp_pos 1).le
          linarith
        nlinarith [show 0 < 6 * (Real.exp (-(1 / 2 : ℝ)) * Real.sqrt (1 / Real.pi) * Real.sqrt 3) by positivity]
      have hbound1 : t * agrsLevel 1 σ ρ μ k < t * ((33 / 10 : ℝ) / refMass 1 σ ρ (k - 1)) :=
        mul_lt_mul_of_pos_left hL ht0
      have hbound2 : t * ((33 / 10 : ℝ) / refMass 1 σ ρ (k - 1)) <
          ((33 / 10 : ℝ) / (Real.exp (-(1 / 2 : ℝ)) * Real.sqrt (1 / Real.pi) * Real.sqrt 3)) *
            (3 : ℝ) ^ (-((J - k : ℕ) : ℝ) / 2) := by
        have hinv := div_lt_div_of_pos_left (by positivity : 0 < t * (33 / 10 : ℝ)) (by positivity) hw_gt
        rw [h3split] at hinv
        have hsimp : t * (33 / 10 : ℝ) /
            (Real.exp (-(1 / 2 : ℝ)) * Real.sqrt (1 / Real.pi) * t *
              ((3 : ℝ) ^ (((J - k : ℕ) : ℝ) / 2) * Real.sqrt 3)) =
            ((33 / 10 : ℝ) / (Real.exp (-(1 / 2 : ℝ)) * Real.sqrt (1 / Real.pi) * Real.sqrt 3)) *
              (3 : ℝ) ^ (-((J - k : ℕ) : ℝ) / 2) := by
          rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
          field_simp [ht0.ne', (Real.exp_pos (-(1 / 2 : ℝ))).ne',
            (Real.sqrt_pos.mpr (by positivity : 0 < 1 / Real.pi)).ne',
            (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne',
            (by positivity : (0 : ℝ) < (3 : ℝ) ^ (((J - k : ℕ) : ℝ) / 2)).ne']
        linarith [show t * ((33 / 10 : ℝ) / refMass 1 σ ρ (k - 1)) = t * (33 / 10 : ℝ) / refMass 1 σ ρ (k - 1) by ring]
      exact (lt_trans (lt_trans hbound1 hbound2)
        (mul_lt_mul_of_pos_right hconst (by positivity))).le
  refine ⟨hbefore, fun k hk1 => ?_⟩
  by_cases hkJ : k ≤ J
  · have h1 := hbefore k hk1 hkJ
    have hpow0 : k - J = 0 := Nat.sub_eq_zero_of_le hkJ
    rw [hpow0]; simp only [Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
    have hle1 : (3 : ℝ) ^ (-((J - k : ℕ) : ℝ) / 2) ≤ 1 := by
      rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (by positivity))
    linarith
  · have hk_gt : J < k := not_le.mp hkJ
    set n : ℕ := k - (J + 1)
    have hk_eq : k = J + n + 1 := by omega
    have hL := agrsLevel_one_lt_inv_refMass hσ hρ μ (J + n)
    have hw := (refMass_crossover_bounds hσ hρ n).1
    have h1 : t * agrsLevel 1 σ ρ μ k < t * ((33 / 10 : ℝ) / refMass 1 σ ρ (J + n)) := by
      rw [hk_eq]; exact mul_lt_mul_of_pos_left hL ht0
    have h2 : t * ((33 / 10 : ℝ) / refMass 1 σ ρ (J + n)) <
        (22 : ℝ) * (3 : ℝ) ^ ((n : ℝ) / 2) := by
      have hinv := div_lt_div_of_pos_left (by positivity : 0 < t * (33 / 10 : ℝ)) (by positivity) hw
      have hsimp : t * (33 / 10 : ℝ) / ((3 / 20 : ℝ) * t * (3 : ℝ) ^ (-(n : ℝ) / 2)) =
          (22 : ℝ) * (3 : ℝ) ^ ((n : ℝ) / 2) := by
        rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
        field_simp [ht0.ne', (by positivity : (0 : ℝ) < (3 : ℝ) ^ ((n : ℝ) / 2)).ne']; ring
      linarith [show t * ((33 / 10 : ℝ) / refMass 1 σ ρ (J + n)) = t * (33 / 10 : ℝ) / refMass 1 σ ρ (J + n) by ring]
    have hidx : ((k - J : ℕ) : ℝ) / 2 = (n : ℝ) / 2 + 1 / 2 := by
      have : k - J = n + 1 := by omega
      rw [this]; push_cast; ring
    have h3split : (3 : ℝ) ^ (((k - J : ℕ) : ℝ) / 2) = (3 : ℝ) ^ ((n : ℝ) / 2) * Real.sqrt 3 := by
      rw [hidx, Real.rpow_add (by norm_num : (0 : ℝ) < 3), ← Real.sqrt_eq_rpow]
    have hconst : (22 : ℝ) < 13 * Real.sqrt 3 := by
      have hsq : (22 : ℝ) ^ 2 < (13 * Real.sqrt 3) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    rw [h3split]
    exact le_of_lt (calc t * agrsLevel 1 σ ρ μ k
        < 22 * (3 : ℝ) ^ ((n : ℝ) / 2) := lt_trans h1 h2
      _ ≤ (13 * Real.sqrt 3) * (3 : ℝ) ^ ((n : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hconst.le (by positivity)
      _ = 13 * ((3 : ℝ) ^ ((n : ℝ) / 2) * Real.sqrt 3) := by ring)

/-! ### Auxiliary Integrals and Rational Log Certificates for Lemma 3.3 -/

lemma integral_neg_log_Icc_zero_one :
    IntegrableOn (fun u : ℝ => -Real.log u) (Icc (0 : ℝ) 1) ∧
    ∫ u in Icc (0 : ℝ) 1, (-Real.log u) = 1 := by
  have hm : Measurable (fun u : ℝ => -Real.log u) := Real.measurable_log.neg
  have hlin : ∫⁻ u in Icc (0 : ℝ) 1, ENNReal.ofReal (-Real.log u) = 1 := by
    let g : ℕ → ℝ → ℝ≥0∞ := fun n u =>
      (Ioc (1 / ((n + 1 : ℕ) : ℝ)) 1).indicator (fun t => ENNReal.ofReal (-Real.log t)) u
    have hg_mono : Monotone g := fun m n hmn u => by
      dsimp only [g]
      by_cases hm_mem : u ∈ Ioc (1 / ((m + 1 : ℕ) : ℝ)) 1
      · have hn_mem : u ∈ Ioc (1 / ((n + 1 : ℕ) : ℝ)) 1 := by
          have hinv : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)
          exact ⟨lt_of_le_of_lt hinv hm_mem.1, hm_mem.2⟩
        rw [indicator_of_mem hm_mem, indicator_of_mem hn_mem]
      · rw [indicator_of_notMem hm_mem]; exact bot_le
    have hsup : ∀ᵐ u ∂(volume.restrict (Icc (0 : ℝ) 1)),
        ENNReal.ofReal (-Real.log u) = ⨆ n : ℕ, g n u := by
      have hae : ∀ᵐ u ∂(volume.restrict (Icc (0 : ℝ) 1)), u ∈ Ioc (0 : ℝ) 1 := by
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [volume.ae_ne (0 : ℝ)] with u hu0 hu
        exact ⟨lt_of_le_of_ne hu.1 hu0.symm, hu.2⟩
      filter_upwards [hae] with u hu
      apply le_antisymm
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hu.1
        have hmem : u ∈ Ioc (1 / ((n + 1 : ℕ) : ℝ)) 1 := by
          refine ⟨?_, hu.2⟩
          simpa only [Nat.cast_add, Nat.cast_one] using hn
        exact le_iSup_of_le n (by simp only [g, indicator_of_mem hmem]; exact le_rfl)
      · refine iSup_le fun n => ?_
        dsimp only [g]
        by_cases h : u ∈ Ioc (1 / ((n + 1 : ℕ) : ℝ)) 1
        · rw [indicator_of_mem h]
        · rw [indicator_of_notMem h]; exact bot_le
    rw [lintegral_congr_ae hsup, lintegral_iSup (fun n => (hm.ennreal_ofReal).indicator measurableSet_Ioc) hg_mono]
    have hval : ∀ n : ℕ, ∫⁻ u in Icc (0 : ℝ) 1, g n u =
        ENNReal.ofReal (1 - 1 / ((n + 1 : ℕ) : ℝ) + (1 / ((n + 1 : ℕ) : ℝ)) * Real.log (1 / ((n + 1 : ℕ) : ℝ))) := by
      intro n
      set a : ℝ := 1 / ((n + 1 : ℕ) : ℝ)
      have ha0 : 0 < a := by dsimp [a]; positivity
      have ha1 : a ≤ 1 := by dsimp [a]; exact div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos n) (by positivity)
      have hsub : Ioc a 1 ⊆ Icc (0 : ℝ) 1 := fun u hu => ⟨le_trans ha0.le hu.1.le, hu.2⟩
      have hres : ∫⁻ u in Icc (0 : ℝ) 1, g n u = ∫⁻ u in Ioc a 1, ENNReal.ofReal (-Real.log u) := by
        dsimp only [g]
        rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_self_of_subset_left hsub]
      rw [hres]
      have hcont : ContinuousOn (fun u : ℝ => -Real.log u) (Icc a 1) :=
        (Real.continuousOn_log.mono fun u hu => (lt_of_lt_of_le ha0 hu.1).ne').neg
      have hint_Ioc : IntegrableOn (fun u : ℝ => -Real.log u) (Ioc a 1) :=
        (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioc
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu =>
          neg_nonneg.mpr (Real.log_nonpos (le_trans ha0.le hu.1.le) hu.2)),
        ← intervalIntegral.integral_of_le ha1]
      have hderiv : ∀ u ∈ uIcc a 1, HasDerivAt (fun t => t - t * Real.log t) (-Real.log u) u := by
        intro u hu
        rw [uIcc_of_le ha1] at hu
        have hu0 : 0 < u := lt_of_lt_of_le ha0 hu.1
        have h1 := (hasDerivAt_id' u).sub ((hasDerivAt_id' u).mul (Real.hasDerivAt_log hu0.ne'))
        convert h1 using 1; field_simp [hu0.ne']; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc ha1)]
      simp only [Real.log_one, mul_zero, sub_zero]; congr 1; ring
    rw [iSup_congr hval]
    have hmono_seq : Monotone (fun n : ℕ => ENNReal.ofReal
        (1 - 1 / ((n + 1 : ℕ) : ℝ) + (1 / ((n + 1 : ℕ) : ℝ)) * Real.log (1 / ((n + 1 : ℕ) : ℝ)))) := by
      intro m n hmn
      dsimp only
      rw [← hval m, ← hval n]
      exact lintegral_mono (hg_mono hmn)
    have htend_real : Tendsto (fun n : ℕ =>
        1 - 1 / ((n + 1 : ℕ) : ℝ) + (1 / ((n + 1 : ℕ) : ℝ)) * Real.log (1 / ((n + 1 : ℕ) : ℝ)))
        atTop (nhds 1) := by
      have ha : Tendsto (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have hlog_x : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
        simpa [Real.rpow_neg_one, div_eq_mul_inv] using
          Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hmul_log : Tendsto (fun n : ℕ => (1 / ((n + 1 : ℕ) : ℝ)) * Real.log (1 / ((n + 1 : ℕ) : ℝ)))
          atTop (nhds 0) := by
        have h := (hlog_x.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).neg
        rw [neg_zero] at h
        refine h.congr fun n => ?_
        dsimp only [Function.comp_apply]
        rw [one_div, Real.log_inv]; ring
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub ha).add hmul_log
      rw [sub_zero, add_zero] at h
      exact h
    have htend_enn : Tendsto (fun n : ℕ => ENNReal.ofReal
        (1 - 1 / ((n + 1 : ℕ) : ℝ) + (1 / ((n + 1 : ℕ) : ℝ)) * Real.log (1 / ((n + 1 : ℕ) : ℝ))))
        atTop (nhds 1) := by
      have h := (ENNReal.continuous_ofReal.tendsto 1).comp htend_real
      rw [ENNReal.ofReal_one] at h
      exact h
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_seq) htend_enn
  have hint : IntegrableOn (fun u : ℝ => -Real.log u) (Icc (0 : ℝ) 1) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    have hae : ∀ᵐ u ∂(volume.restrict (Icc (0 : ℝ) 1)), ‖-Real.log u‖ₑ = ENNReal.ofReal (-Real.log u) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      exact Real.enorm_eq_ofReal (neg_nonneg.mpr (Real.log_nonpos hu.1 hu.2))
    simp only [HasFiniteIntegral, lintegral_congr_ae hae, hlin]
    exact ENNReal.one_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Icc fun u hu => neg_nonneg.mpr (Real.log_nonpos hu.1 hu.2))
    hint.aestronglyMeasurable, hlin, ENNReal.toReal_one]

lemma exp_neg_ge_cubic {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun s => Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6))
        ((1 - t + t ^ 2 / 2) - Real.exp (-t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
      have h : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      rwa [mul_neg_one] at h
    have h2 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2 - s ^ 3 / 6) (-1 + t - t ^ 2 / 2) t := by
      have ha := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
      have hb := ha.add (((hasDerivAt_pow 2 t).div_const 2))
      have hc := hb.sub (((hasDerivAt_pow 3 t).div_const 6))
      convert hc using 1; ring
    convert h1.sub h2 using 1; ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..x, ((1 - t + t ^ 2 / 2) - Real.exp (-t)) :=
    intervalIntegral.integral_nonneg hx fun t ht => by
      linarith [exp_neg_le_quadratic ht.1]
  simp only [neg_zero, Real.exp_zero, sub_zero, zero_pow two_ne_zero, zero_div, add_zero,
    zero_pow (by norm_num : 3 ≠ 0), sub_self] at hint
  linarith

lemma log_three_gt : (1.098 : ℝ) < Real.log 3 := by
  have h3 : (3 : ℝ) = 2 * (3 / 2) := by norm_num
  rw [h3, Real.log_mul two_ne_zero (by norm_num)]
  have hlog2 := Real.log_two_gt_d9
  have hcub := exp_neg_ge_cubic (x := 0.2025) (by norm_num)
  have he_gt : (0.8166 : ℝ) < Real.exp (-0.2025) := by linarith [show (1 : ℝ) - 0.2025 + 0.2025 ^ 2 / 2 - 0.2025 ^ 3 / 6 > 0.8166 by norm_num]
  have hsq : (2 / 3 : ℝ) < Real.exp (-0.405) := by
    have h1 : (0.8166 : ℝ) ^ 2 < (Real.exp (-0.2025)) ^ 2 := by nlinarith
    have h2 : (Real.exp (-0.2025)) ^ 2 = Real.exp (-0.405) := by
      rw [sq, ← Real.exp_add]; norm_num
    linarith [show (2 / 3 : ℝ) < (0.8166 : ℝ) ^ 2 by norm_num]
  have hlog32 : (0.405 : ℝ) < Real.log (3 / 2) := by
    rw [Real.exp_neg] at hsq
    have hinv : Real.exp 0.405 < 3 / 2 := by
      have := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2 / 3) hsq
      rwa [inv_inv, show (2 / 3 : ℝ)⁻¹ = 3 / 2 by norm_num] at this
    have := Real.log_lt_log (Real.exp_pos _) hinv
    rwa [Real.log_exp] at this
  linarith

lemma log_eight_fifths_lt : Real.log (8 / 5 : ℝ) < 0.471 := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (0.471 : ℝ)) (by norm_num) 5
  have hnum : (8 / 5 : ℝ) < ∑ i ∈ Finset.range 5, (0.471 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  have := Real.log_lt_log (by norm_num) (lt_of_lt_of_le hnum hsum)
  rwa [Real.log_exp] at this

lemma log_thirteen_lt : Real.log 13 < 2.57 := by
  have h13 : (13 : ℝ) = 2 ^ 3 * (13 / 8) := by norm_num
  rw [h13, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  have hsum := Real.sum_le_exp_of_nonneg (x := (0.49 : ℝ)) (by norm_num) 4
  have hnum : (13 / 8 : ℝ) < ∑ i ∈ Finset.range 4, (0.49 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  have hlog138 : Real.log (13 / 8 : ℝ) < 0.49 := by
    have := Real.log_lt_log (by norm_num) (lt_of_lt_of_le hnum hsum)
    rwa [Real.log_exp] at this
  have hlog2 := Real.log_two_lt_d9
  norm_num; linarith

lemma log_noiseRatio_mul_densityRatio_one {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ x : Fin 1 → ℝ) :
    Real.log (noiseRatio σ ρ * densityRatio σ ρ μ x) =
      (x 0) ^ 2 / (2 * (σ ^ 2 + ρ ^ 2)) - (x 0 - μ 0) ^ 2 / (2 * ρ ^ 2) := by
  have ht0 := noiseRatio_pos hσ hρ
  have h1s : 0 < 1 + snrRatio σ ρ := by unfold snrRatio; positivity
  unfold densityRatio densityPeak normSq modeCenter
  rw [Real.log_mul ht0.ne' (mul_pos (mul_pos (Real.rpow_pos_of_pos h1s _) (Real.exp_pos _)) (Real.exp_pos _)).ne',
    Real.log_mul (mul_pos (Real.rpow_pos_of_pos h1s _) (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
    Real.log_mul (Real.rpow_pos_of_pos h1s _).ne' (Real.exp_pos _).ne', Real.log_rpow h1s,
    Real.log_exp, Real.log_exp, one_add_snrRatio_eq_inv_noiseRatio_sq hσ hρ,
    Real.log_pow, Real.log_inv]
  simp only [Fin.sum_univ_one, Pi.sub_apply, Nat.cast_one, Nat.cast_ofNat]
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  have hρ2 : ρ ^ 2 ≠ 0 := (sq_pos_of_pos hρ).ne'
  have hv : σ ^ 2 + ρ ^ 2 ≠ 0 := by positivity
  field_simp [hσ2, hρ2, hv]
  ring

/-! ### Lemma 3.3: Fixed-Mean Two-Sided Concentration of `K` Around `J(t)` (Eq. 3.6) -/

/-- **Lemma 3.3 (Eq. 3.6):** Two-sided concentration of `K` around `J(t)` at each fixed mean `μ`. -/
theorem lemma_3_3_concentration {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin 1 → ℝ) {B : ℕ → Set (Fin 1 → ℝ)} (hB : IsCoveringEqualMass 1 σ ρ μ B) :
    (∫ ω, max ((crossoverIndex σ ρ : ℝ) - ((stopTime 1 σ ρ μ B ω).toNat : ℝ)) 0
        ∂(agrsLaw 1 σ ρ B) < 6) ∧
    (normSq μ / ((σ ^ 2 + ρ ^ 2) * Real.log 3) - (3 + 2 * Real.log 13) / Real.log 3 <
      ∫ ω, max (((stopTime 1 σ ρ μ B ω).toNat : ℝ) - (crossoverIndex σ ρ : ℝ)) 0
        ∂(agrsLaw 1 σ ρ B)) ∧
    ((Real.log 3 / 2) *
      ∫ ω, max (((stopTime 1 σ ρ μ B ω).toNat : ℝ) - (crossoverIndex σ ρ : ℝ)) 0
        ∂(agrsLaw 1 σ ρ B) <
      normSq μ / (2 * (σ ^ 2 + ρ ^ 2)) + Real.log 3 + 3 / 2 + Real.log (8 / 5)) ∧
    (∫ ω, max (((stopTime 1 σ ρ μ B ω).toNat : ℝ) - (crossoverIndex σ ρ : ℝ)) 0
        ∂(agrsLaw 1 σ ρ B) <
      normSq μ / ((σ ^ 2 + ρ ^ 2) * Real.log 3) + 56 / 10) := by
  set t := noiseRatio σ ρ
  set J := crossoverIndex σ ρ
  have ht0 : 0 < t := noiseRatio_pos hσ hρ
  have ht1 : t < 1 := noiseRatio_lt_one hσ hρ
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have : IsProbabilityMeasure (coupleMeasure 1 μ ρ) := coupleMeasure_isProb 1 μ hρ
  have : IsProbabilityMeasure (agrsLaw 1 σ ρ B) := agrsLaw_isProb le_rfl hσ hρ μ hB
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  have hcp := coupleMeasure_tildeK_eq le_rfl hσ hρ μ hB
  have hlev := noiseRatio_mul_agrsLevel_le hσ hρ μ
  have hneg_log_u := integral_neg_log_Icc_zero_one
  -- Coordinate moments under targetMeasure 1 μ ρ
  have hmp0 : MeasurePreserving (fun x : Fin 1 → ℝ => x 0) (targetMeasure 1 μ ρ)
      (gaussianReal (μ 0) (targetVar ρ)) := by
    rw [targetMeasure_eq_pi]; exact measurePreserving_eval _ 0
  have hsq_sub_int : Integrable (fun x : Fin 1 → ℝ => (x 0 - μ 0) ^ 2 / (2 * ρ ^ 2)) (targetMeasure 1 μ ρ) ∧
      ∫ x, (x 0 - μ 0) ^ 2 / (2 * ρ ^ 2) ∂(targetMeasure 1 μ ρ) = 1 / 2 := by
    have hbase : Integrable (fun s : ℝ => (s - μ 0) ^ 2) (gaussianReal (μ 0) (targetVar ρ)) := by
      have hid := (memLp_id_gaussianReal (μ := μ 0) (v := targetVar ρ) 2).integrable one_le_two
      have hsq := (memLp_id_gaussianReal (μ := μ 0) (v := targetVar ρ) 2).integrable_sq
      have heq : (fun s : ℝ => (s - μ 0) ^ 2) = fun s => s ^ 2 + ((-2 * μ 0) * s + (μ 0) ^ 2) := by
        ext s; ring
      rw [heq]; exact hsq.add ((hid.const_mul _).add (integrable_const _))
    have hint : Integrable (fun x : Fin 1 → ℝ => (x 0 - μ 0) ^ 2 / (2 * ρ ^ 2)) (targetMeasure 1 μ ρ) :=
      (hmp0.integrable_comp_of_integrable hbase).div_const _
    refine ⟨hint, ?_⟩
    have hval : ∫ x : Fin 1 → ℝ, (x 0 - μ 0) ^ 2 ∂(targetMeasure 1 μ ρ) =
        ∫ s : ℝ, (s - μ 0) ^ 2 ∂(gaussianReal (μ 0) (targetVar ρ)) := by
      rw [← hmp0.map_eq, integral_map (measurable_pi_apply 0).aemeasurable (by fun_prop)]
    rw [integral_div, hval, integral_sq_sub_gaussianReal (μ 0) (μ 0) (targetVar ρ),
      show ((targetVar ρ : ℝ≥0) : ℝ) = ρ ^ 2 from rfl]
    simp only [sub_self, zero_pow two_ne_zero, add_zero]
    field_simp [(sq_pos_of_pos hρ).ne']
  have hsq_x_int : Integrable (fun x : Fin 1 → ℝ => (x 0) ^ 2 / (2 * (σ ^ 2 + ρ ^ 2))) (targetMeasure 1 μ ρ) ∧
      ∫ x, (x 0) ^ 2 / (2 * (σ ^ 2 + ρ ^ 2)) ∂(targetMeasure 1 μ ρ) =
        (normSq μ + ρ ^ 2) / (2 * (σ ^ 2 + ρ ^ 2)) := by
    have hbase : Integrable (fun s : ℝ => s ^ 2) (gaussianReal (μ 0) (targetVar ρ)) :=
      (memLp_id_gaussianReal (μ := μ 0) (v := targetVar ρ) 2).integrable_sq
    refine ⟨(hmp0.integrable_comp_of_integrable hbase).div_const _, ?_⟩
    have hval : ∫ x : Fin 1 → ℝ, (x 0) ^ 2 ∂(targetMeasure 1 μ ρ) =
        ∫ s : ℝ, (s - 0) ^ 2 ∂(gaussianReal (μ 0) (targetVar ρ)) := by
      rw [← hmp0.map_eq, integral_map (measurable_pi_apply 0).aemeasurable (by fun_prop)]
      simp only [sub_zero]
    rw [integral_div, hval, integral_sq_sub_gaussianReal (μ 0) 0 (targetVar ρ),
      show ((targetVar ρ : ℝ≥0) : ℝ) = ρ ^ 2 from rfl,
      show normSq μ = (μ 0) ^ 2 by simp [normSq]]
    ring
  have hlog_u_prod : Integrable (fun p : (Fin 1 → ℝ) × ℝ => -Real.log p.2) (coupleMeasure 1 μ ρ) ∧
      ∫ p : (Fin 1 → ℝ) × ℝ, (-Real.log p.2) ∂(coupleMeasure 1 μ ρ) = 1 := by
    have hint : Integrable (fun p : (Fin 1 → ℝ) × ℝ => -Real.log p.2) (coupleMeasure 1 μ ρ) := by
      unfold coupleMeasure
      exact hneg_log_u.1.comp_snd (targetMeasure 1 μ ρ)
    refine ⟨hint, ?_⟩
    unfold coupleMeasure
    rw [integral_prod _ hint]
    simp [hneg_log_u.2]
  have hsq_sub_prod : Integrable (fun p : (Fin 1 → ℝ) × ℝ => (p.1 0 - μ 0) ^ 2 / (2 * ρ ^ 2)) (coupleMeasure 1 μ ρ) ∧
      ∫ p : (Fin 1 → ℝ) × ℝ, (p.1 0 - μ 0) ^ 2 / (2 * ρ ^ 2) ∂(coupleMeasure 1 μ ρ) = 1 / 2 := by
    have hint : Integrable (fun p : (Fin 1 → ℝ) × ℝ => (p.1 0 - μ 0) ^ 2 / (2 * ρ ^ 2)) (coupleMeasure 1 μ ρ) := by
      unfold coupleMeasure
      exact hsq_sub_int.1.comp_fst (volume.restrict (Icc (0 : ℝ) 1))
    refine ⟨hint, ?_⟩
    unfold coupleMeasure
    rw [integral_prod _ hint]
    simp [hsq_sub_int.2]
  have hsq_x_prod : Integrable (fun p : (Fin 1 → ℝ) × ℝ => (p.1 0) ^ 2 / (2 * (σ ^ 2 + ρ ^ 2))) (coupleMeasure 1 μ ρ) ∧
      ∫ p : (Fin 1 → ℝ) × ℝ, (p.1 0) ^ 2 / (2 * (σ ^ 2 + ρ ^ 2)) ∂(coupleMeasure 1 μ ρ) =
        (normSq μ + ρ ^ 2) / (2 * (σ ^ 2 + ρ ^ 2)) := by
    have hint : Integrable (fun p : (Fin 1 → ℝ) × ℝ => (p.1 0) ^ 2 / (2 * (σ ^ 2 + ρ ^ 2))) (coupleMeasure 1 μ ρ) := by
      unfold coupleMeasure
      exact hsq_x_int.1.comp_fst (volume.restrict (Icc (0 : ℝ) 1))
    refine ⟨hint, ?_⟩
    unfold coupleMeasure
    rw [integral_prod _ hint]
    simp [hsq_x_int.2]
  -- Part 1: Early stopping E[(J - K)_+ | μ] < 6
  have h1_early : ∫ ω, max ((J : ℝ) - ((stopTime 1 σ ρ μ B ω).toNat : ℝ)) 0 ∂(agrsLaw 1 σ ρ B) < 6 := by
    let f₁ : ℕ → ℝ := fun k => max ((J : ℝ) - (k : ℝ)) 0
    have htr := integral_comp_stopTime_eq_couple le_rfl hσ hρ μ hB f₁ (fun _ => le_max_right _ _)
    rw [htr.2.1]
    have hpt : ∀ᵐ p ∂(coupleMeasure 1 μ ρ),
        (Real.log 3 / 2) * f₁ (tildeK 1 σ ρ μ p).toNat ≤
          Real.log 6 + (-Real.log p.2) + (p.1 0 - μ 0) ^ 2 / (2 * ρ ^ 2) := by
      filter_upwards [hcp.2.2.2] with p ⟨hu, hlt⟩
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
      cases k with
      | zero =>
        exfalso
        have hge1 : ((1 : ℕ) : ℕ∞) ≤ tildeK 1 σ ρ μ p :=
          le_sInf fun m ⟨j, hm, _⟩ => by rw [hm]; exact_mod_cast Nat.succ_pos j
        rw [← hk] at hge1; norm_cast at hge1
      | succ j =>
        have hk' : tildeK 1 σ ρ μ p = ((j + 1 : ℕ) : ℕ∞) := hk.symm
        rw [hk', ENat.toNat_natCast]
        by_cases hjJ : j + 1 < J
        · have hle_L := (tildeK_eq_succ_iff le_rfl hσ hρ μ j hu.1).mp hk' |>.2
          have hL_bd := hlev.1 (j + 1) (by omega) hjJ.le
          have hprod_le : p.2 * (t * densityRatio σ ρ μ p.1) ≤ 6 * (3 : ℝ) ^ (-((J - (j + 1) : ℕ) : ℝ) / 2) := by
            have := mul_le_mul_of_nonneg_left hle_L ht0.le
            linarith [show p.2 * (t * densityRatio σ ρ μ p.1) = t * (p.2 * densityRatio σ ρ μ p.1) by ring]
          have hlog_le := Real.log_le_log (mul_pos hu.1 (mul_pos ht0 (densityRatio_pos hσ hρ μ p.1))) hprod_le
          rw [Real.log_mul hu.1.ne' (mul_pos ht0 (densityRatio_pos hσ hρ μ p.1)).ne',
            Real.log_mul (by norm_num : (6 : ℝ) ≠ 0) (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _).ne',
            Real.log_rpow (by norm_num : (0 : ℝ) < 3),
            show Real.log (t * densityRatio σ ρ μ p.1) =
              (p.1 0) ^ 2 / (2 * (σ ^ 2 + ρ ^ 2)) - (p.1 0 - μ 0) ^ 2 / (2 * ρ ^ 2) from
              log_noiseRatio_mul_densityRatio_one hσ hρ μ p.1] at hlog_le
          have hcast : ((J - (j + 1) : ℕ) : ℝ) = (J : ℝ) - ((j + 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub hjJ.le]
          have hf1 : f₁ (j + 1) = (J : ℝ) - ((j + 1 : ℕ) : ℝ) :=
            max_eq_left (by
              have hle : ((j + 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast hjJ.le
              linarith)
          rw [hf1]
          have hx_nn : 0 ≤ (p.1 0) ^ 2 / (2 * (σ ^ 2 + ρ ^ 2)) := by positivity
          rw [hcast] at hlog_le
          linarith
        · have hf0 : f₁ (j + 1) = 0 := max_eq_right (by
            have : (J : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast not_lt.mp hjJ
            linarith)
          rw [hf0, mul_zero]
          have h1 : 0 < Real.log 6 := Real.log_pos (by norm_num)
          have h2 : 0 ≤ -Real.log p.2 := neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2.le)
          have h3 : 0 ≤ (p.1 0 - μ 0) ^ 2 / (2 * ρ ^ 2) := by positivity
          linarith
    have hrhs12 : Integrable (fun p : (Fin 1 → ℝ) × ℝ => Real.log 6 + (-Real.log p.2)) (coupleMeasure 1 μ ρ) :=
      (integrable_const _).add hlog_u_prod.1
    have hrhs_int : Integrable (fun p : (Fin 1 → ℝ) × ℝ =>
        Real.log 6 + (-Real.log p.2) + (p.1 0 - μ 0) ^ 2 / (2 * ρ ^ 2)) (coupleMeasure 1 μ ρ) :=
      hrhs12.add hsq_sub_prod.1
    have hlhs_int : Integrable (fun p : (Fin 1 → ℝ) × ℝ =>
        (Real.log 3 / 2) * f₁ (tildeK 1 σ ρ μ p).toNat) (coupleMeasure 1 μ ρ) := by
      refine hrhs_int.mono' ((measurable_comp_tildeK le_rfl hσ hρ μ f₁).const_mul _).aestronglyMeasurable ?_
      filter_upwards [hpt] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (half_pos hlog3).le (le_max_right _ _))]
      exact hp
    have hint_le := integral_mono_ae hlhs_int hrhs_int hpt
    rw [integral_const_mul, integral_add hrhs12 hsq_sub_prod.1,
      integral_add (integrable_const _) hlog_u_prod.1, integral_const, probReal_univ, one_smul,
      hlog_u_prod.2, hsq_sub_prod.2] at hint_le
    -- Check (Real.log 6 + 3/2) < 3 * Real.log 3 ↔ exp 3 < 81 / 4
    have hconst : Real.log 6 + 1 + 1 / 2 < (Real.log 3 / 2) * 6 := by
      have he3 : Real.exp 3 < 81 / 4 := by
        rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        calc (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 := pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_pos 1).le (by norm_num)
          _ < 81 / 4 := by norm_num
      have hlog_lt := Real.log_lt_log (Real.exp_pos 3) he3
      rw [Real.log_exp, Real.log_div (by norm_num) (by norm_num),
        show (81 : ℝ) = 3 ^ 4 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.log_pow, Real.log_pow] at hlog_lt
      have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
        rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul two_ne_zero (by norm_num)]
      norm_num at hlog_lt
      linarith
    have hmul_lt : (Real.log 3 / 2) * ∫ p, f₁ (tildeK 1 σ ρ μ p).toNat ∂(coupleMeasure 1 μ ρ) <
        (Real.log 3 / 2) * 6 := lt_of_le_of_lt hint_le hconst
    exact lt_of_mul_lt_mul_left hmul_lt (half_pos hlog3).le
  -- Part 3 (proved before Part 2 so we have integrability of (K - J)_+ immediately!)
  let f₂ : ℕ → ℝ := fun k => max ((k : ℝ) - (J : ℝ)) 0
  have htr₂ := integral_comp_stopTime_eq_couple le_rfl hσ hρ μ hB f₂ (fun _ => le_max_right _ _)
  have h3_upper : Integrable (fun p => f₂ (tildeK 1 σ ρ μ p).toNat) (coupleMeasure 1 μ ρ) ∧
      (Real.log 3 / 2) * ∫ p, f₂ (tildeK 1 σ ρ μ p).toNat ∂(coupleMeasure 1 μ ρ) <
        normSq μ / (2 * (σ ^ 2 + ρ ^ 2)) + Real.log 3 + 3 / 2 + Real.log (8 / 5) := by
    -- Pointwise bound on (K - J - 2)_+
    let g_surv : ℕ → ℝ := fun k => -Real.log (agrsSurvival 1 σ ρ μ k)
    have hsurv_nn : ∀ k : ℕ, 0 ≤ g_surv k := fun k => by
      cases k with
      | zero => simp [g_surv, agrsSurvival, survivalAt]
      | succ j => exact neg_nonneg.mpr (Real.log_nonpos (agrsSurvival_pos le_rfl hσ hρ μ j).le (agrsSurvival_le_one le_rfl hσ hρ μ j))
    have hsurv_tr := integral_comp_stopTime_eq_couple le_rfl hσ hρ μ hB g_surv hsurv_nn
    have hsurv_int_le1 : Integrable (fun p => g_surv (tildeK 1 σ ρ μ p).toNat) (coupleMeasure 1 μ ρ) ∧
        ∫ p, g_surv (tildeK 1 σ ρ μ p).toNat ∂(coupleMeasure 1 μ ρ) ≤ 1 := by
      have hsumm : Summable (fun j : ℕ => g_surv (j + 1) * pmfK 1 σ ρ μ B (j + 1)) := by
        refine summable_of_sum_range_le (c := 1)
          (fun j => mul_nonneg (hsurv_nn (j + 1)) (pmfK_pos le_rfl hσ hρ μ hB j).le)
          (fun N => ?_)
        simpa [g_surv, mul_comm] using neg_sum_pmf_mul_log_survival_le_one le_rfl hσ hρ μ hB N
      have hlin_s := lintegral_comp_stopTime_eq_couple le_rfl hσ hρ μ hB (fun k => ENNReal.ofReal (g_surv k))
      have hlin_le1 : ∫⁻ p, ENNReal.ofReal (g_surv (tildeK 1 σ ρ μ p).toNat) ∂(coupleMeasure 1 μ ρ) ≤ 1 := by
        rw [hlin_s.2]
        have hrew : (fun j : ℕ => ENNReal.ofReal (g_surv (j + 1)) * ENNReal.ofReal (pmfK 1 σ ρ μ B (j + 1))) =
            fun j => ENNReal.ofReal (g_surv (j + 1) * pmfK 1 σ ρ μ B (j + 1)) := by
          ext j; exact (ENNReal.ofReal_mul (hsurv_nn (j + 1))).symm
        rw [hrew, ← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (hsurv_nn (j + 1)) (pmfK_pos le_rfl hσ hρ μ hB j).le) hsumm]
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal (hsumm.tsum_le_of_sum_range_le fun N => ?_)
        simpa [g_surv, mul_comm] using neg_sum_pmf_mul_log_survival_le_one le_rfl hσ hρ μ hB N
      have hint : Integrable (fun p => g_surv (tildeK 1 σ ρ μ p).toNat) (coupleMeasure 1 μ ρ) := by
        refine ⟨(measurable_comp_tildeK le_rfl hσ hρ μ g_surv).aestronglyMeasurable, ?_⟩
        have hen : ∀ p, ‖g_surv (tildeK 1 σ ρ μ p).toNat‖ₑ = ENNReal.ofReal (g_surv (tildeK 1 σ ρ μ p).toNat) :=
          fun p => Real.enorm_eq_ofReal (hsurv_nn _)
        simp only [HasFiniteIntegral, hen]
        exact lt_of_le_of_lt hlin_le1 ENNReal.one_lt_top
      refine ⟨hint, ?_⟩
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => hsurv_nn _) hint.aestronglyMeasurable]
      exact (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hlin_le1))
    -- Pointwise bound: (log 3 / 2) * (K̃ - J)_+ ≤ (log 3) + (x 0)²/(2(σ²+ρ²)) + (-log S_{K̃}) + log(8/5)
    have hpt3 : ∀ᵐ p ∂(coupleMeasure 1 μ ρ),
        (Real.log 3 / 2) * f₂ (tildeK 1 σ ρ μ p).toNat ≤
          Real.log 3 + (p.1 0) ^ 2 / (2 * (σ ^ 2 + ρ ^ 2)) +
            g_surv (tildeK 1 σ ρ μ p).toNat + Real.log (8 / 5) := by
      filter_upwards [hcp.2.2.2] with p ⟨hu, hlt⟩
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
      cases k with
      | zero =>
        exfalso
        have hge1 : ((1 : ℕ) : ℕ∞) ≤ tildeK 1 σ ρ μ p :=
          le_sInf fun m ⟨j, hm, _⟩ => by rw [hm]; exact_mod_cast Nat.succ_pos j
        rw [← hk] at hge1; norm_cast at hge1
      | succ j =>
        have hk' : tildeK 1 σ ρ μ p = ((j + 1 : ℕ) : ℕ∞) := hk.symm
        rw [hk', ENat.toNat_natCast]
        by_cases hkJ2 : J + 2 ≤ j + 1
        · set n : ℕ := j + 1 - (J + 2)
          have hj_eq : j = J + n + 1 := by omega
          have hgt_L := (tildeK_eq_succ_iff le_rfl hσ hρ μ j hu.1).mp hk' |>.1
          have hr_gt_L : agrsLevel 1 σ ρ μ j < densityRatio σ ρ μ p.1 := by
            have := mul_lt_of_lt_one_left (densityRatio_pos hσ hρ μ p.1) hu.2
            linarith
          have hL_ge : agrsSurvival 1 σ ρ μ (j + 1) / refMass 1 σ ρ (J + n) ≤ agrsLevel 1 σ ρ μ j := by
            rw [hj_eq]
            have hstep : agrsLevel 1 σ ρ μ (J + n + 1) =
                agrsLevel 1 σ ρ μ (J + n) + agrsSurvival 1 σ ρ μ (J + n + 1) / refMass 1 σ ρ (J + n) := rfl
            have hS_dec : agrsSurvival 1 σ ρ μ (J + n + 2) ≤ agrsSurvival 1 σ ρ μ (J + n + 1) := by
              have hp := pmfK_pos le_rfl hσ hρ μ hB (J + n)
              have heq := pmfK_eq_sub_survival le_rfl hσ hρ μ hB (J + n)
              linarith
            have hw_pos : 0 < refMass 1 σ ρ (J + n) := (refSeq_strict_mono le_rfl hσ hρ (J + n)).2.2.2.1
            have hL0 := agrsLevel_nonneg le_rfl hσ hρ μ (J + n)
            have hdiv := div_le_div_of_nonneg_right hS_dec hw_pos.le
            linarith
          have hw_up := (refMass_crossover_bounds hσ hρ n).2
          have hS_pos : 0 < agrsSurvival 1 σ ρ μ (j + 1) := agrsSurvival_pos le_rfl hσ hρ μ j
          have htr_gt : (5 / 8 : ℝ) * agrsSurvival 1 σ ρ μ (j + 1) * (3 : ℝ) ^ ((n : ℝ) / 2) <
              t * densityRatio σ ρ μ p.1 := by
            have h1 : t * (agrsSurvival 1 σ ρ μ (j + 1) / refMass 1 σ ρ (J + n)) <
                t * densityRatio σ ρ μ p.1 := mul_lt_mul_of_pos_left (lt_of_le_of_lt hL_ge hr_gt_L) ht0
            have h2 := div_lt_div_of_pos_left (mul_pos ht0 hS_pos)
              (refSeq_strict_mono le_rfl hσ hρ (J + n)).2.2.2.1 hw_up
            have hsimp : t * agrsSurvival 1 σ ρ μ (j + 1) / ((8 / 5 : ℝ) * t * (3 : ℝ) ^ (-(n : ℝ) / 2)) =
                (5 / 8 : ℝ) * agrsSurvival 1 σ ρ μ (j + 1) * (3 : ℝ) ^ ((n : ℝ) / 2) := by
              rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
              field_simp [ht0.ne', (by positivity : (0 : ℝ) < (3 : ℝ) ^ ((n : ℝ) / 2)).ne']
            linarith [show t * (agrsSurvival 1 σ ρ μ (j + 1) / refMass 1 σ ρ (J + n)) =
              t * agrsSurvival 1 σ ρ μ (j + 1) / refMass 1 σ ρ (J + n) by ring]
          have hlog_lt := Real.log_lt_log (by positivity) htr_gt
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hS_pos.ne',
            Real.log_rpow (by norm_num : (0 : ℝ) < 3),
            log_noiseRatio_mul_densityRatio_one hσ hρ μ p.1] at hlog_lt
          have hlog58 : Real.log (5 / 8 : ℝ) = -Real.log (8 / 5 : ℝ) := by
            rw [← Real.log_inv]; congr 1; norm_num
          rw [hlog58] at hlog_lt
          have hsub_nn : 0 ≤ (p.1 0 - μ 0) ^ 2 / (2 * ρ ^ 2) := by positivity
          have hf2 : f₂ (j + 1) = (n : ℝ) + 2 := by
            have hle : (J : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : J ≤ j + 1)
            rw [show f₂ (j + 1) = ((j + 1 : ℕ) : ℝ) - (J : ℝ) from max_eq_left (by linarith)]
            have hnat : j + 1 = J + n + 2 := by omega
            rw [hnat]; push_cast; ring
          rw [hf2]
          dsimp only [g_surv]
          linarith
        · have hf2_le2 : f₂ (j + 1) ≤ 2 := by
            dsimp only [f₂]
            have hle : ((j + 1 : ℕ) : ℝ) ≤ (J : ℝ) + 1 := by
              have h1 : ((j + 1 : ℕ) : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ J + 1)
              simpa only [Nat.cast_add, Nat.cast_one] using h1
            exact max_le (by linarith) (by norm_num)
          have h1 : (Real.log 3 / 2) * f₂ (j + 1) ≤ Real.log 3 := by nlinarith
          have h2 : 0 ≤ (p.1 0) ^ 2 / (2 * (σ ^ 2 + ρ ^ 2)) := by positivity
          have h3 : 0 ≤ g_surv (j + 1) := hsurv_nn (j + 1)
          have h4 : 0 ≤ Real.log (8 / 5) := Real.log_nonneg (by norm_num)
          linarith
    have hrhs1 : Integrable (fun p : (Fin 1 → ℝ) × ℝ =>
        Real.log 3 + (p.1 0) ^ 2 / (2 * (σ ^ 2 + ρ ^ 2))) (coupleMeasure 1 μ ρ) :=
      (integrable_const _).add hsq_x_prod.1
    have hrhs2 : Integrable (fun p : (Fin 1 → ℝ) × ℝ =>
        Real.log 3 + (p.1 0) ^ 2 / (2 * (σ ^ 2 + ρ ^ 2)) + g_surv (tildeK 1 σ ρ μ p).toNat)
        (coupleMeasure 1 μ ρ) :=
      hrhs1.add hsurv_int_le1.1
    have hrhs_int : Integrable (fun p : (Fin 1 → ℝ) × ℝ =>
        Real.log 3 + (p.1 0) ^ 2 / (2 * (σ ^ 2 + ρ ^ 2)) +
          g_surv (tildeK 1 σ ρ μ p).toNat + Real.log (8 / 5)) (coupleMeasure 1 μ ρ) :=
      hrhs2.add (integrable_const _)
    have hlhs_int : Integrable (fun p => (Real.log 3 / 2) * f₂ (tildeK 1 σ ρ μ p).toNat) (coupleMeasure 1 μ ρ) := by
      refine hrhs_int.mono' ((measurable_comp_tildeK le_rfl hσ hρ μ f₂).const_mul _).aestronglyMeasurable ?_
      filter_upwards [hpt3] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (half_pos hlog3).le (le_max_right _ _))]
      exact hp
    have hf2_int : Integrable (fun p => f₂ (tildeK 1 σ ρ μ p).toNat) (coupleMeasure 1 μ ρ) := by
      have := hlhs_int.const_mul (2 / Real.log 3)
      refine this.congr (ae_of_all _ fun p => ?_)
      field_simp [hlog3.ne']
    have hint_le := integral_mono_ae hlhs_int hrhs_int hpt3
    rw [integral_const_mul, integral_add hrhs2 (integrable_const _),
      integral_add hrhs1 hsurv_int_le1.1, integral_add (integrable_const _) hsq_x_prod.1,
      integral_const, integral_const, probReal_univ, one_smul, one_smul, hsq_x_prod.2] at hint_le
    have ht2_lt : ρ ^ 2 / (2 * (σ ^ 2 + ρ ^ 2)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; nlinarith
    have hsplit : (normSq μ + ρ ^ 2) / (2 * (σ ^ 2 + ρ ^ 2)) =
        normSq μ / (2 * (σ ^ 2 + ρ ^ 2)) + ρ ^ 2 / (2 * (σ ^ 2 + ρ ^ 2)) := by ring
    exact ⟨hf2_int, by linarith [hsurv_int_le1.2]⟩
  -- Part 2: Lower bound on E[(K - J)_+ | μ]
  have h2_lower : normSq μ / ((σ ^ 2 + ρ ^ 2) * Real.log 3) - (3 + 2 * Real.log 13) / Real.log 3 <
      ∫ ω, max (((stopTime 1 σ ρ μ B ω).toNat : ℝ) - (J : ℝ)) 0 ∂(agrsLaw 1 σ ρ B) := by
    rw [htr₂.2.1]
    have hpt2 : ∀ᵐ p ∂(coupleMeasure 1 μ ρ),
        ((p.1 0) ^ 2 / (2 * (σ ^ 2 + ρ ^ 2)) - (p.1 0 - μ 0) ^ 2 / (2 * ρ ^ 2)) -
          (-Real.log p.2) - Real.log 13 ≤
          (Real.log 3 / 2) * f₂ (tildeK 1 σ ρ μ p).toNat := by
      filter_upwards [hcp.2.2.2] with p ⟨hu, hlt⟩
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
      cases k with
      | zero =>
        exfalso
        have hge1 : ((1 : ℕ) : ℕ∞) ≤ tildeK 1 σ ρ μ p :=
          le_sInf fun m ⟨j, hm, _⟩ => by rw [hm]; exact_mod_cast Nat.succ_pos j
        rw [← hk] at hge1; norm_cast at hge1
      | succ j =>
        have hk' : tildeK 1 σ ρ μ p = ((j + 1 : ℕ) : ℕ∞) := hk.symm
        rw [hk', ENat.toNat_natCast]
        have hle_L := (tildeK_eq_succ_iff le_rfl hσ hρ μ j hu.1).mp hk' |>.2
        have hL_bd := hlev.2 (j + 1) (by omega)
        have hprod_le : p.2 * (t * densityRatio σ ρ μ p.1) ≤ 13 * (3 : ℝ) ^ (((j + 1 - J : ℕ) : ℝ) / 2) := by
          have := mul_le_mul_of_nonneg_left hle_L ht0.le
          linarith [show p.2 * (t * densityRatio σ ρ μ p.1) = t * (p.2 * densityRatio σ ρ μ p.1) by ring]
        have hlog_le := Real.log_le_log (mul_pos hu.1 (mul_pos ht0 (densityRatio_pos hσ hρ μ p.1))) hprod_le
        rw [Real.log_mul hu.1.ne' (mul_pos ht0 (densityRatio_pos hσ hρ μ p.1)).ne',
          Real.log_mul (by norm_num : (13 : ℝ) ≠ 0) (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _).ne',
          Real.log_rpow (by norm_num : (0 : ℝ) < 3),
          show Real.log (t * densityRatio σ ρ μ p.1) =
            (p.1 0) ^ 2 / (2 * (σ ^ 2 + ρ ^ 2)) - (p.1 0 - μ 0) ^ 2 / (2 * ρ ^ 2) from
            log_noiseRatio_mul_densityRatio_one hσ hρ μ p.1] at hlog_le
        have hcast : ((j + 1 - J : ℕ) : ℝ) = f₂ (j + 1) := by
          dsimp only [f₂]
          by_cases hle : J ≤ j + 1
          · rw [Nat.cast_sub hle, max_eq_left (by
              have hle' : (J : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hle
              linarith)]
          · rw [Nat.sub_eq_zero_of_le (not_le.mp hle).le, Nat.cast_zero,
              max_eq_right (by
                have hle' : ((j + 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast (not_le.mp hle).le
                linarith)]
        rw [hcast] at hlog_le
        linarith
    have hlhs1 : Integrable (fun p : (Fin 1 → ℝ) × ℝ =>
        (p.1 0) ^ 2 / (2 * (σ ^ 2 + ρ ^ 2)) - (p.1 0 - μ 0) ^ 2 / (2 * ρ ^ 2)) (coupleMeasure 1 μ ρ) :=
      hsq_x_prod.1.sub hsq_sub_prod.1
    have hlhs2 : Integrable (fun p : (Fin 1 → ℝ) × ℝ =>
        ((p.1 0) ^ 2 / (2 * (σ ^ 2 + ρ ^ 2)) - (p.1 0 - μ 0) ^ 2 / (2 * ρ ^ 2)) - (-Real.log p.2))
        (coupleMeasure 1 μ ρ) :=
      hlhs1.sub hlog_u_prod.1
    have hlhs_int : Integrable (fun p : (Fin 1 → ℝ) × ℝ =>
        ((p.1 0) ^ 2 / (2 * (σ ^ 2 + ρ ^ 2)) - (p.1 0 - μ 0) ^ 2 / (2 * ρ ^ 2)) -
          (-Real.log p.2) - Real.log 13) (coupleMeasure 1 μ ρ) :=
      hlhs2.sub (integrable_const _)
    have hint_le := integral_mono_ae hlhs_int (h3_upper.1.const_mul _) hpt2
    rw [integral_const_mul, integral_sub hlhs2 (integrable_const _),
      integral_sub hlhs1 hlog_u_prod.1, integral_sub hsq_x_prod.1 hsq_sub_prod.1,
      integral_const, probReal_univ, one_smul, hsq_x_prod.2, hsq_sub_prod.2, hlog_u_prod.2] at hint_le
    have hpos_r2 : 0 < ρ ^ 2 / (2 * (σ ^ 2 + ρ ^ 2)) := by positivity
    have hsplit : (normSq μ + ρ ^ 2) / (2 * (σ ^ 2 + ρ ^ 2)) =
        normSq μ / (2 * (σ ^ 2 + ρ ^ 2)) + ρ ^ 2 / (2 * (σ ^ 2 + ρ ^ 2)) := by ring
    have hstrict : normSq μ / (2 * (σ ^ 2 + ρ ^ 2)) - 3 / 2 - Real.log 13 <
        (Real.log 3 / 2) * ∫ p, f₂ (tildeK 1 σ ρ μ p).toNat ∂(coupleMeasure 1 μ ρ) := by linarith
    have hmul := mul_lt_mul_of_pos_left hstrict (div_pos zero_lt_two hlog3)
    have hrew1 : (2 / Real.log 3) * (normSq μ / (2 * (σ ^ 2 + ρ ^ 2)) - 3 / 2 - Real.log 13) =
        normSq μ / ((σ ^ 2 + ρ ^ 2) * Real.log 3) - (3 + 2 * Real.log 13) / Real.log 3 := by
      field_simp [hlog3.ne', (by positivity : σ ^ 2 + ρ ^ 2 ≠ 0)]; ring
    have hrew2 : (2 / Real.log 3) * ((Real.log 3 / 2) * ∫ p, f₂ (tildeK 1 σ ρ μ p).toNat ∂(coupleMeasure 1 μ ρ)) =
        ∫ p, f₂ (tildeK 1 σ ρ μ p).toNat ∂(coupleMeasure 1 μ ρ) := by
      field_simp [hlog3.ne']
    linarith
  -- Deduce numerical upper bound < m²/ln 3 + 5.6
  have h3_num : ∫ ω, max (((stopTime 1 σ ρ μ B ω).toNat : ℝ) - (J : ℝ)) 0 ∂(agrsLaw 1 σ ρ B) <
      normSq μ / ((σ ^ 2 + ρ ^ 2) * Real.log 3) + 56 / 10 := by
    rw [htr₂.2.1]
    have hmul := mul_lt_mul_of_pos_left h3_upper.2 (div_pos zero_lt_two hlog3)
    have hrew1 : (2 / Real.log 3) * ((Real.log 3 / 2) * ∫ p, f₂ (tildeK 1 σ ρ μ p).toNat ∂(coupleMeasure 1 μ ρ)) =
        ∫ p, f₂ (tildeK 1 σ ρ μ p).toNat ∂(coupleMeasure 1 μ ρ) := by
      field_simp [hlog3.ne']
    have hrew2 : (2 / Real.log 3) * (normSq μ / (2 * (σ ^ 2 + ρ ^ 2)) + Real.log 3 + 3 / 2 + Real.log (8 / 5)) =
        normSq μ / ((σ ^ 2 + ρ ^ 2) * Real.log 3) + (2 + (3 + 2 * Real.log (8 / 5)) / Real.log 3) := by
      field_simp [hlog3.ne', (by positivity : σ ^ 2 + ρ ^ 2 ≠ 0)]; ring
    have hconst : 2 + (3 + 2 * Real.log (8 / 5)) / Real.log 3 < 56 / 10 := by
      have h1 := log_eight_fifths_lt
      have h2 := log_three_gt
      have hdiv : (3 + 2 * Real.log (8 / 5)) / Real.log 3 < (3 + 2 * 0.471) / 1.098 := by
        calc (3 + 2 * Real.log (8 / 5)) / Real.log 3
            < (3 + 2 * 0.471) / Real.log 3 := div_lt_div_of_pos_right (by linarith) hlog3
          _ < (3 + 2 * 0.471) / 1.098 := div_lt_div_of_pos_left (by norm_num) (by norm_num) h2
      linarith
    linarith
  exact ⟨h1_early, h2_lower, by rw [htr₂.2.1]; exact h3_upper.2, h3_num⟩

/-! ### Theorem 3(2)–(4): Pointwise Law, Prior Average, Ratio Classification, and Small-KL Barrier -/

/-- **Theorem 3(2):** Uniform pointwise iterated-logarithm runtime law in 1D. -/
theorem theorem_3_part2 {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin 1 → ℝ) {B : ℕ → Set (Fin 1 → ℝ)} (hB : IsCoveringEqualMass 1 σ ρ μ B) :
    MeasureTheory.Integrable
      (fun ω => ((stopTime 1 σ ρ μ B ω).toNat : ℝ)) (agrsLaw 1 σ ρ B) ∧
    (logStar (1 / noiseRatio σ ρ) : ℝ) + normSq μ / ((σ ^ 2 + ρ ^ 2) * Real.log 3) - 16 <
      expectedRuntime 1 σ ρ μ B ∧
    expectedRuntime 1 σ ρ μ B <
      (logStar (1 / noiseRatio σ ρ) : ℝ) + normSq μ / ((σ ^ 2 + ρ ^ 2) * Real.log 3) + 7 := by
  have : IsProbabilityMeasure (agrsLaw 1 σ ρ B) := agrsLaw_isProb le_rfl hσ hρ μ hB
  have h1 := theorem_3_part1 hσ hρ
  have h3 := lemma_3_3_concentration hσ hρ μ hB
  set J := crossoverIndex σ ρ
  -- Write E[K | μ] = J + E[(K - J)_+] - E[(J - K)_+]
  have hK_int : Integrable (fun ω => ((stopTime 1 σ ρ μ B ω).toNat : ℝ)) (agrsLaw 1 σ ρ B) := by
    have hrt := expectedRuntime_eq_tsum_survival le_rfl hσ hρ μ hB
    have hlin := lintegral_comp_stopTime_eq_couple le_rfl hσ hρ μ hB (fun k => ENNReal.ofReal (k : ℝ))
    refine ⟨(measurable_comp_stopTime μ B fun k => (k : ℝ)).aestronglyMeasurable, ?_⟩
    have hen : ∀ ω, ‖((stopTime 1 σ ρ μ B ω).toNat : ℝ)‖ₑ =
        ENNReal.ofReal ((stopTime 1 σ ρ μ B ω).toNat : ℝ) :=
      fun ω => Real.enorm_eq_ofReal (Nat.cast_nonneg _)
    simp only [HasFiniteIntegral, hen, hlin.1]
    have hpmf_summ : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * pmfK 1 σ ρ μ B (j + 1)) := by
      refine summable_of_sum_range_le (c := ∑' j : ℕ, agrsSurvival 1 σ ρ μ (j + 1))
        (fun j => mul_nonneg (Nat.cast_nonneg _) (pmfK_pos le_rfl hσ hρ μ hB j).le)
        (fun N => ?_)
      have htele : ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) * pmfK 1 σ ρ μ B (j + 1) ≤
          ∑ j ∈ Finset.range N, agrsSurvival 1 σ ρ μ (j + 1) := by
        have aux : ∀ n : ℕ, ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) * pmfK 1 σ ρ μ B (j + 1) =
            (∑ j ∈ Finset.range n, agrsSurvival 1 σ ρ μ (j + 1)) -
              (n : ℝ) * agrsSurvival 1 σ ρ μ (n + 1) := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, pmfK_eq_sub_survival le_rfl hσ hρ μ hB n]
            push_cast; ring
        rw [aux N]
        have hnn : 0 ≤ (N : ℝ) * agrsSurvival 1 σ ρ μ (N + 1) :=
          mul_nonneg (Nat.cast_nonneg N) (agrsSurvival_pos le_rfl hσ hρ μ N).le
        linarith
      exact le_trans htele (hrt.1.sum_le_tsum (Finset.range N) fun j _ => (agrsSurvival_pos le_rfl hσ hρ μ j).le)
    have hrew : (fun j : ℕ => ENNReal.ofReal ((j + 1 : ℕ) : ℝ) * ENNReal.ofReal (pmfK 1 σ ρ μ B (j + 1))) =
        fun j => ENNReal.ofReal (((j + 1 : ℕ) : ℝ) * pmfK 1 σ ρ μ B (j + 1)) := by
      ext j; exact (ENNReal.ofReal_mul (Nat.cast_nonneg _)).symm
    rw [hrew, ← ENNReal.ofReal_tsum_of_nonneg
      (fun j => mul_nonneg (Nat.cast_nonneg _) (pmfK_pos le_rfl hσ hρ μ hB j).le) hpmf_summ]
    exact ENNReal.ofReal_lt_top
  have hpos_int : Integrable (fun ω => max (((stopTime 1 σ ρ μ B ω).toNat : ℝ) - (J : ℝ)) 0)
      (agrsLaw 1 σ ρ B) := (hK_int.sub (integrable_const _)).pos_part
  have hneg_int : Integrable (fun ω => max ((J : ℝ) - ((stopTime 1 σ ρ μ B ω).toNat : ℝ)) 0)
      (agrsLaw 1 σ ρ B) := ((integrable_const _).sub hK_int).pos_part
  have hdecomp : expectedRuntime 1 σ ρ μ B = (J : ℝ) +
      (∫ ω, max (((stopTime 1 σ ρ μ B ω).toNat : ℝ) - (J : ℝ)) 0 ∂(agrsLaw 1 σ ρ B)) -
      (∫ ω, max ((J : ℝ) - ((stopTime 1 σ ρ μ B ω).toNat : ℝ)) 0 ∂(agrsLaw 1 σ ρ B)) := by
    unfold expectedRuntime
    have hpt : (fun ω => ((stopTime 1 σ ρ μ B ω).toNat : ℝ)) = fun ω =>
        (J : ℝ) + max (((stopTime 1 σ ρ μ B ω).toNat : ℝ) - (J : ℝ)) 0 -
          max ((J : ℝ) - ((stopTime 1 σ ρ μ B ω).toNat : ℝ)) 0 := by
      ext ω
      by_cases hle : (J : ℝ) ≤ ((stopTime 1 σ ρ μ B ω).toNat : ℝ)
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    conv_lhs => rw [hpt]
    have hJp_int : Integrable (fun ω => (J : ℝ) + max (((stopTime 1 σ ρ μ B ω).toNat : ℝ) - (J : ℝ)) 0)
        (agrsLaw 1 σ ρ B) := (integrable_const _).add hpos_int
    rw [integral_sub hJp_int hneg_int,
      integral_add (integrable_const _) hpos_int, integral_const, probReal_univ, one_smul]
  have hJ_lo : (logStar (1 / noiseRatio σ ρ) : ℝ) - 2 ≤ (J : ℝ) := by exact_mod_cast h1.1
  have hJ_hi : (J : ℝ) ≤ (logStar (1 / noiseRatio σ ρ) : ℝ) + 1 := by exact_mod_cast h1.2
  have hneg_nn : 0 ≤ ∫ ω, max ((J : ℝ) - ((stopTime 1 σ ρ μ B ω).toNat : ℝ)) 0 ∂(agrsLaw 1 σ ρ B) :=
    integral_nonneg fun _ => le_max_right _ _
  have hconst_lo : (3 + 2 * Real.log 13) / Real.log 3 < 8 := by
    have h13 := log_thirteen_lt
    have h3' := log_three_gt
    rw [div_lt_iff₀ (Real.log_pos (by norm_num))]
    linarith
  exact ⟨hK_int, by linarith [h3.1, h3.2.1], by linarith [h3.2.2.2]⟩

/-- **Theorem 3(3):** Gaussian-prior average-case `log*(e^I)` runtime law in 1D. -/
theorem theorem_3_part3 {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (B : (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ))
    (hB : ∀ μ, IsCoveringEqualMass 1 σ ρ μ (B μ)) :
    MeasureTheory.Integrable
      (fun μ => expectedRuntime 1 σ ρ μ (B μ)) (priorMeasure 1 σ) ∧
    (logStar (Real.exp (mutualInfo 1 σ ρ)) : ℝ) - 16 <
      ∫ μ, expectedRuntime 1 σ ρ μ (B μ) ∂(priorMeasure 1 σ) ∧
    ∫ μ, expectedRuntime 1 σ ρ μ (B μ) ∂(priorMeasure 1 σ) <
      (logStar (Real.exp (mutualInfo 1 σ ρ)) : ℝ) + 8 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [exp_mutualInfo_one hσ hρ]
  -- Measurability of μ ↦ expectedRuntime 1 σ ρ μ (B μ) = ∑' j, agrsSurvival 1 σ ρ μ (j + 1)
  have hmeas_rt : Measurable (fun μ : Fin 1 → ℝ => expectedRuntime 1 σ ρ μ (B μ)) := by
    have heq : (fun μ : Fin 1 → ℝ => expectedRuntime 1 σ ρ μ (B μ)) =
        fun μ => ∑' j : ℕ, agrsSurvival 1 σ ρ μ (j + 1) := by
      ext μ; exact (expectedRuntime_eq_tsum_survival le_rfl hσ hρ μ (hB μ)).2
    rw [heq]
    refine measurable_of_tendsto_metrizable
      (f := fun N μ => ∑ j ∈ Finset.range N, agrsSurvival 1 σ ρ μ (j + 1))
      (fun N => Finset.measurable_sum _ fun j _ =>
        ((continuous_agrsLevel_and_survival le_rfl hσ hρ j).2).measurable)
      (tendsto_pi_nhds.mpr fun μ =>
        (expectedRuntime_eq_tsum_survival le_rfl hσ hρ μ (hB μ)).1.hasSum.tendsto_sum_nat)
  -- Prior expectation of normSq μ is σ²
  have hnorm_int : Integrable (fun μ : Fin 1 → ℝ => normSq μ) (priorMeasure 1 σ) ∧
      ∫ μ, normSq μ ∂(priorMeasure 1 σ) = σ ^ 2 :=
    ⟨integrable_normSq_priorMeasure 1 σ, by simpa using integral_normSq_priorMeasure 1 σ⟩
  have hhi_int : Integrable (fun μ : Fin 1 → ℝ =>
      (logStar (1 / noiseRatio σ ρ) : ℝ) + normSq μ / ((σ ^ 2 + ρ ^ 2) * Real.log 3) + 7)
      (priorMeasure 1 σ) :=
    ((integrable_const _).add (hnorm_int.1.div_const _)).add (integrable_const _)
  have hlo_int : Integrable (fun μ : Fin 1 → ℝ =>
      (logStar (1 / noiseRatio σ ρ) : ℝ) + normSq μ / ((σ ^ 2 + ρ ^ 2) * Real.log 3) - 16)
      (priorMeasure 1 σ) :=
    ((integrable_const _).add (hnorm_int.1.div_const _)).sub (integrable_const _)
  have hrt_int : Integrable (fun μ : Fin 1 → ℝ => expectedRuntime 1 σ ρ μ (B μ)) (priorMeasure 1 σ) := by
    refine hhi_int.mono' hmeas_rt.aestronglyMeasurable (ae_of_all _ fun μ => ?_)
    have hnn : 0 ≤ expectedRuntime 1 σ ρ μ (B μ) := by
      rw [(expectedRuntime_eq_tsum_survival le_rfl hσ hρ μ (hB μ)).2]
      exact tsum_nonneg fun j => (agrsSurvival_pos le_rfl hσ hρ μ j).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact (theorem_3_part2 hσ hρ μ (hB μ)).2.2.le
  -- Strict integral comparisons via integral_pos_iff_support_of_nonneg_ae
  have hstrict_int : ∀ f g : (Fin 1 → ℝ) → ℝ, Integrable f (priorMeasure 1 σ) →
      Integrable g (priorMeasure 1 σ) → (∀ μ, f μ < g μ) →
      ∫ μ, f μ ∂(priorMeasure 1 σ) < ∫ μ, g μ ∂(priorMeasure 1 σ) := by
    intro f g hf hg hlt
    have hpos : 0 < ∫ μ, (g μ - f μ) ∂(priorMeasure 1 σ) := by
      rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun μ => (sub_pos.mpr (hlt μ)).le) (hg.sub hf)]
      have hsup : Function.support (fun μ => g μ - f μ) = Set.univ := by
        ext μ; simp [Function.mem_support, (sub_pos.mpr (hlt μ)).ne']
      rw [hsup, measure_univ]; exact zero_lt_one
    rw [integral_sub hg hf] at hpos; linarith
  have hlo_lt := hstrict_int _ _ hlo_int hrt_int fun μ => (theorem_3_part2 hσ hρ μ (hB μ)).2.1
  have hhi_lt := hstrict_int _ _ hrt_int hhi_int fun μ => (theorem_3_part2 hσ hρ μ (hB μ)).2.2
  have hmid_int : Integrable (fun μ : Fin 1 → ℝ =>
      (logStar (1 / noiseRatio σ ρ) : ℝ) + normSq μ / ((σ ^ 2 + ρ ^ 2) * Real.log 3))
      (priorMeasure 1 σ) :=
    (integrable_const _).add (hnorm_int.1.div_const _)
  have hlo_eval : ∫ μ, ((logStar (1 / noiseRatio σ ρ) : ℝ) + normSq μ / ((σ ^ 2 + ρ ^ 2) * Real.log 3) - 16)
      ∂(priorMeasure 1 σ) =
      (logStar (1 / noiseRatio σ ρ) : ℝ) + σ ^ 2 / ((σ ^ 2 + ρ ^ 2) * Real.log 3) - 16 := by
    rw [integral_sub hmid_int (integrable_const _),
      integral_add (integrable_const _) (hnorm_int.1.div_const _),
      integral_div, integral_const, integral_const, probReal_univ, one_smul, one_smul, hnorm_int.2]
  have hhi_eval : ∫ μ, ((logStar (1 / noiseRatio σ ρ) : ℝ) + normSq μ / ((σ ^ 2 + ρ ^ 2) * Real.log 3) + 7)
      ∂(priorMeasure 1 σ) =
      (logStar (1 / noiseRatio σ ρ) : ℝ) + σ ^ 2 / ((σ ^ 2 + ρ ^ 2) * Real.log 3) + 7 := by
    rw [integral_add hmid_int (integrable_const _),
      integral_add (integrable_const _) (hnorm_int.1.div_const _),
      integral_div, integral_const, integral_const, probReal_univ, one_smul, one_smul, hnorm_int.2]
  have hfrac_pos : 0 < σ ^ 2 / ((σ ^ 2 + ρ ^ 2) * Real.log 3) := by positivity
  have hfrac_lt1 : σ ^ 2 / ((σ ^ 2 + ρ ^ 2) * Real.log 3) < 1 := by
    rw [div_lt_one (by positivity)]
    have h1 : σ ^ 2 < σ ^ 2 + ρ ^ 2 := by nlinarith
    have h3 : 1 < Real.log 3 := by linarith [log_three_gt]
    nlinarith
  rw [hlo_eval] at hlo_lt
  rw [hhi_eval] at hhi_lt
  exact ⟨hrt_int, by linarith, by linarith⟩

/-- Scale invariance of 1D centered step-2 survival `S₂⁰` and `D_KL[Q₀ ‖ P]` under equal `t`. -/
lemma agrsSurvival_two_and_kl_scale_inv {σ₁ ρ₁ σ₂ ρ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hρ₁ : 0 < ρ₁) (hσ₂ : 0 < σ₂) (hρ₂ : 0 < ρ₂)
    (ht : noiseRatio σ₁ ρ₁ = noiseRatio σ₂ ρ₂) :
    agrsSurvival 1 σ₁ ρ₁ 0 2 = agrsSurvival 1 σ₂ ρ₂ 0 2 ∧
    klGauss 1 σ₁ ρ₁ 0 = klGauss 1 σ₂ ρ₂ 0 := by
  have hlam : snrRatio σ₁ ρ₁ = snrRatio σ₂ ρ₂ := by
    rw [snrRatio_eq_noiseRatio hσ₁ hρ₁, snrRatio_eq_noiseRatio hσ₂ hρ₂, ht]
  have hinv := refNormRadius_and_refMass_scale_inv le_rfl hσ₁ hρ₁ hσ₂ hρ₂ hlam
  have hS_eq : ∀ σ ρ : ℝ, 0 < σ → 0 < ρ →
      agrsSurvival 1 σ ρ 0 2 =
        (targetMeasure 1 0 ρ (superlevelSet 1 σ ρ 0 (refLevel 1 σ ρ 1))).toReal - refMass 1 σ ρ 1 := by
    intro σ ρ hσ hρ
    simp only [agrsSurvival, survivalAt, refMass]
    rw [← refLevel_eq_agrsLevel_zero, refLevel_one 1 hσ hρ, one_mul]
  have hS : agrsSurvival 1 σ₁ ρ₁ 0 2 = agrsSurvival 1 σ₂ ρ₂ 0 2 := by
    rw [hS_eq σ₁ ρ₁ hσ₁ hρ₁, hS_eq σ₂ ρ₂ hσ₂ hρ₂,
        targetMeasure_refSuperlevel_eq_integral le_rfl hσ₁ hρ₁ le_rfl,
        targetMeasure_refSuperlevel_eq_integral le_rfl hσ₂ hρ₂ le_rfl,
        hlam, hinv.1 1 le_rfl, hinv.2 1]
  have hKL : klGauss 1 σ₁ ρ₁ 0 = klGauss 1 σ₂ ρ₂ 0 := by
    rw [klGauss_one_eq_noiseRatio hσ₁ hρ₁ 0, klGauss_one_eq_noiseRatio hσ₂ hρ₂ 0, ht,
        normSq_zero, zero_div, zero_div]
  exact ⟨hS, hKL⟩

/-- As `t ↑ 1` at the scales `σ = √(1 - t²)`, `ρ = t`, `D_KL[Q₀ ‖ P] / (1 - t)² → 1`. -/
lemma klGauss_zero_div_sq_tendsto :
    Tendsto (fun t : ℝ => klGauss 1 (Real.sqrt (1 - t ^ 2)) t 0 / (1 - t) ^ 2)
      (nhdsWithin 1 (Iio 1)) (nhds 1) := by
  have hev_Ioo : ∀ᶠ t : ℝ in nhdsWithin 1 (Iio 1), t ∈ Ioo (1 / 2 : ℝ) 1 :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))) self_mem_nhdsWithin
  have hKL_deriv : ∀ u : ℝ, 0 < u → u < 1 → ∀ s ∈ uIcc (0 : ℝ) u,
      HasDerivAt (fun r => -Real.log (1 - r) - (2 * r - r ^ 2) / 2)
        (s * (2 - s) / (1 - s)) s := by
    intro u hu0 hu1 s hs
    rw [uIcc_of_le hu0.le] at hs
    have h1s : 0 < 1 - s := by linarith [hs.2]
    have h1 : HasDerivAt (fun r : ℝ => -Real.log (1 - r)) (-((1 - s)⁻¹ * (-1))) s := by
      have ha : HasDerivAt (fun r : ℝ => 1 - r) (0 - 1) s :=
        (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)
      rw [zero_sub] at ha
      exact ((Real.hasDerivAt_log h1s.ne').comp s ha).neg
    have h2 : HasDerivAt (fun r : ℝ => (2 * r - r ^ 2) / 2) ((2 * 1 - (2 : ℕ) * s ^ (2 - 1)) / 2) s :=
      (((hasDerivAt_id' s).const_mul 2).sub (hasDerivAt_pow 2 s)).div_const 2
    convert h1.sub h2 using 1
    norm_num; field_simp [h1s.ne']; ring
  have hhi_inv : Tendsto (fun t : ℝ => 1 / t) (nhdsWithin 1 (Iio 1)) (nhds 1) := by
    have h : Tendsto (fun t : ℝ => 1 / t) (nhdsWithin 1 (Iio 1)) (nhds (1 / 1)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div (tendsto_id.mono_left nhdsWithin_le_nhds) one_ne_zero
    rw [div_one] at h; exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_inv ?_ ?_
  · filter_upwards [hev_Ioo] with t ht
    have hσ : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
    have hρ : 0 < t := by linarith [ht.1]
    have hnr : noiseRatio (Real.sqrt (1 - t ^ 2)) t = t := by
      unfold noiseRatio proposalStd
      rw [Real.sq_sqrt (by nlinarith [ht.1, ht.2])]; simp
    have hkl_eq : klGauss 1 (Real.sqrt (1 - t ^ 2)) t 0 = -Real.log t - (1 - t ^ 2) / 2 := by
      rw [klGauss_one_eq_noiseRatio hσ hρ 0, hnr, Real.log_div one_ne_zero hρ.ne', Real.log_one, zero_sub]
      simp [normSq]; ring
    rw [hkl_eq, le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr ht.2)), one_mul]
    set u := 1 - t
    have hu0 : 0 < u := by dsimp [u]; linarith [ht.2]
    have hu1 : u < 1 := by dsimp [u]; linarith [ht.1]
    have hcont : ContinuousOn (fun s => s * (2 - s) / (1 - s)) (Icc 0 u) := by
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => by linarith [hs.2]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (hKL_deriv u hu0 hu1)
      (hcont.intervalIntegrable_of_Icc hu0.le)
    have hlo_int : u ^ 2 ≤ ∫ s in (0 : ℝ)..u, s * (2 - s) / (1 - s) := by
      have h2s : ∫ s in (0 : ℝ)..u, (2 * s) = u ^ 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]; ring
      rw [← h2s]
      refine intervalIntegral.integral_mono_on hu0.le (Continuous.intervalIntegrable (by fun_prop) _ _)
        (hcont.intervalIntegrable_of_Icc hu0.le) fun s hs => ?_
      rw [le_div_iff₀ (by linarith [hs.2] : 0 < 1 - s)]; nlinarith [hs.1, hs.2]
    have hrew_u : 1 - u = t := by dsimp [u]; ring
    have hrew_u2 : 2 * u - u ^ 2 = 1 - t ^ 2 := by dsimp [u]; ring
    simp only [sub_zero, Real.log_one, neg_zero, mul_zero, zero_pow two_ne_zero, zero_div] at hftc
    rw [hrew_u, hrew_u2] at hftc
    linarith
  · filter_upwards [hev_Ioo] with t ht
    have hσ : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
    have hρ : 0 < t := by linarith [ht.1]
    have hnr : noiseRatio (Real.sqrt (1 - t ^ 2)) t = t := by
      unfold noiseRatio proposalStd
      rw [Real.sq_sqrt (by nlinarith [ht.1, ht.2])]; simp
    have hkl_eq : klGauss 1 (Real.sqrt (1 - t ^ 2)) t 0 = -Real.log t - (1 - t ^ 2) / 2 := by
      rw [klGauss_one_eq_noiseRatio hσ hρ 0, hnr, Real.log_div one_ne_zero hρ.ne', Real.log_one, zero_sub]
      simp [normSq]; ring
    rw [hkl_eq, div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr ht.2))]
    set u := 1 - t
    have hu0 : 0 < u := by dsimp [u]; linarith [ht.2]
    have hu1 : u < 1 := by dsimp [u]; linarith [ht.1]
    have hcont : ContinuousOn (fun s => s * (2 - s) / (1 - s)) (Icc 0 u) := by
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => by linarith [hs.2]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (hKL_deriv u hu0 hu1)
      (hcont.intervalIntegrable_of_Icc hu0.le)
    have hhi_int : ∫ s in (0 : ℝ)..u, s * (2 - s) / (1 - s) ≤ (1 / t) * u ^ 2 := by
      have h2s : ∫ s in (0 : ℝ)..u, ((2 / t) * s) = (1 / t) * u ^ 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]; ring
      rw [← h2s]
      refine intervalIntegral.integral_mono_on hu0.le (hcont.intervalIntegrable_of_Icc hu0.le)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
      rw [div_le_iff₀ (by linarith [hs.2] : 0 < 1 - s)]
      have h1s_ge : t ≤ 1 - s := by dsimp [u] at hs; linarith [hs.2]
      have : s * (2 - s) ≤ 2 * s := by nlinarith [hs.1]
      have hmul := mul_le_mul_of_nonneg_left h1s_ge (mul_nonneg (div_nonneg zero_le_two hρ.le) hs.1)
      have hsimp : 2 / t * s * t = 2 * s := by field_simp [hρ.ne']
      linarith
    have hrew_u : 1 - u = t := by dsimp [u]; ring
    have hrew_u2 : 2 * u - u ^ 2 = 1 - t ^ 2 := by dsimp [u]; ring
    simp only [sub_zero, Real.log_one, neg_zero, mul_zero, zero_pow two_ne_zero, zero_div] at hftc
    rw [hrew_u, hrew_u2] at hftc
    linarith

/-- As `t ↑ 1` at the scales `σ = √(1 - t²)`, `ρ = t`, `S₂⁰ / (1 - t) → √(2 / (π e))`. -/
lemma agrsSurvival_two_div_tendsto :
    Tendsto (fun t : ℝ => agrsSurvival 1 (Real.sqrt (1 - t ^ 2)) t 0 2 / (1 - t))
      (nhdsWithin 1 (Iio 1)) (nhds (Real.sqrt (2 / (Real.pi * Real.exp 1)))) := by
  have hev_Ioo : ∀ᶠ t : ℝ in nhdsWithin 1 (Iio 1), t ∈ Ioo (1 / 2 : ℝ) 1 :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))) self_mem_nhdsWithin
  -- R₁(t) → 1 as t → 1⁻
  have hR1_tend : Tendsto (fun t : ℝ => refNormRadius 1 (Real.sqrt (1 - t ^ 2)) t 1)
      (nhdsWithin 1 (Iio 1)) (nhds 1) := by
    have hsq_tend : Tendsto (fun t : ℝ => (refNormRadius 1 (Real.sqrt (1 - t ^ 2)) t 1) ^ 2)
        (nhdsWithin 1 (Iio 1)) (nhds 1) := by
      have hlo_lim : Tendsto (fun t : ℝ => 2 * t ^ 2 / (1 + t)) (nhdsWithin 1 (Iio 1)) (nhds 1) := by
        have h : Tendsto (fun t : ℝ => 2 * t ^ 2 / (1 + t)) (𝓝 (1 : ℝ)) (𝓝 (2 * (1 : ℝ) ^ 2 / (1 + 1))) :=
          ((tendsto_id.pow 2).const_mul 2).div (tendsto_const_nhds.add tendsto_id) (by norm_num)
        norm_num at h
        exact h.mono_left nhdsWithin_le_nhds
      have hhi_lim : Tendsto (fun t : ℝ => 2 * t / (1 + t)) (nhdsWithin 1 (Iio 1)) (nhds 1) := by
        have h : Tendsto (fun t : ℝ => 2 * t / (1 + t)) (𝓝 (1 : ℝ)) (𝓝 (2 * (1 : ℝ) / (1 + 1))) :=
          (tendsto_id.const_mul 2).div (tendsto_const_nhds.add tendsto_id) (by norm_num)
        norm_num at h
        exact h.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
      · filter_upwards [hev_Ioo] with t ht
        have hσ : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
        have hρ : 0 < t := by linarith [ht.1]
        have hnr : noiseRatio (Real.sqrt (1 - t ^ 2)) t = t := by
          unfold noiseRatio proposalStd; rw [Real.sq_sqrt (by nlinarith [ht.1, ht.2])]; simp
        have hR1 := (scaledRad_one_sq hσ hρ).1
        unfold scaledRad at hR1
        rw [hnr, div_pow, Real.log_div one_ne_zero hρ.ne', Real.log_one, zero_sub] at hR1
        have hR1_eq : (refNormRadius 1 (Real.sqrt (1 - t ^ 2)) t 1) ^ 2 =
            2 * t ^ 2 * (-Real.log t) / (1 - t ^ 2) := by
          have := congrArg (· * t ^ 2) hR1
          field_simp [hρ.ne', (by nlinarith [ht.1, ht.2] : 1 - t ^ 2 ≠ 0)] at this ⊢
          linarith
        rw [hR1_eq]
        have hlog : 1 - t ≤ -Real.log t := by linarith [Real.log_le_sub_one_of_pos hρ]
        have h1 : 2 * t ^ 2 / (1 + t) = 2 * t ^ 2 * (1 - t) / (1 - t ^ 2) := by
          have : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
          rw [this]; field_simp [(by linarith [ht.2] : 1 - t ≠ 0), (by linarith [ht.1] : 1 + t ≠ 0)]
        rw [h1]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity)) (by nlinarith [ht.1, ht.2])
      · filter_upwards [hev_Ioo] with t ht
        have hσ : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
        have hρ : 0 < t := by linarith [ht.1]
        have hnr : noiseRatio (Real.sqrt (1 - t ^ 2)) t = t := by
          unfold noiseRatio proposalStd; rw [Real.sq_sqrt (by nlinarith [ht.1, ht.2])]; simp
        have hR1 := (scaledRad_one_sq hσ hρ).1
        unfold scaledRad at hR1
        rw [hnr, div_pow, Real.log_div one_ne_zero hρ.ne', Real.log_one, zero_sub] at hR1
        have hR1_eq : (refNormRadius 1 (Real.sqrt (1 - t ^ 2)) t 1) ^ 2 =
            2 * t ^ 2 * (-Real.log t) / (1 - t ^ 2) := by
          have := congrArg (· * t ^ 2) hR1
          field_simp [hρ.ne', (by nlinarith [ht.1, ht.2] : 1 - t ^ 2 ≠ 0)] at this ⊢
          linarith
        rw [hR1_eq]
        have hlog : -Real.log t ≤ (1 - t) / t := by
          have h := Real.log_le_sub_one_of_pos (div_pos one_pos hρ)
          rw [Real.log_div one_ne_zero hρ.ne', Real.log_one, zero_sub] at h
          have hrew : 1 / t - 1 = (1 - t) / t := by field_simp [hρ.ne']
          linarith
        have h1 : 2 * t / (1 + t) = 2 * t ^ 2 * ((1 - t) / t) / (1 - t ^ 2) := by
          have : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
          rw [this]; field_simp [hρ.ne', (by linarith [ht.2] : 1 - t ≠ 0), (by linarith [ht.1] : 1 + t ≠ 0)]
        rw [h1]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity)) (by nlinarith [ht.1, ht.2])
    have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hsq_tend
    rw [Real.sqrt_one] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [hev_Ioo] with t ht
    have hσ : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
    exact Real.sqrt_sq (refNormRadius_pos le_rfl hσ (by linarith [ht.1]) le_rfl).le
  have hlim_val : Real.sqrt (2 / Real.pi) * Real.exp (-(1 : ℝ) ^ 2 / 2) * 1 =
      Real.sqrt (2 / (Real.pi * Real.exp 1)) := by
    rw [mul_one, one_pow, Real.sqrt_div zero_le_two, Real.sqrt_div zero_le_two,
      Real.sqrt_mul Real.pi_pos.le]
    have he : Real.exp (-(1 : ℝ) / 2) = (Real.sqrt (Real.exp 1))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul, one_mul, ← Real.exp_neg]
      congr 1; ring
    rw [he]; ring
  have hRt : Tendsto (fun t : ℝ => refNormRadius 1 (Real.sqrt (1 - t ^ 2)) t 1 / t)
      (nhdsWithin 1 (Iio 1)) (nhds 1) := by
    have h := hR1_tend.div (tendsto_id.mono_left nhdsWithin_le_nhds) one_ne_zero
    rw [div_one] at h; exact h
  have hlo_t : Tendsto (fun t : ℝ => Real.sqrt (2 / Real.pi) *
      Real.exp (-(refNormRadius 1 (Real.sqrt (1 - t ^ 2)) t 1 / t) ^ 2 / 2) *
      (refNormRadius 1 (Real.sqrt (1 - t ^ 2)) t 1 / t))
      (nhdsWithin 1 (Iio 1)) (nhds (Real.sqrt (2 / (Real.pi * Real.exp 1)))) := by
    rw [← hlim_val]
    exact (tendsto_const_nhds.mul (Real.continuous_exp.tendsto _ |>.comp ((hRt.pow 2).neg.div_const 2))).mul hRt
  have hhi_t : Tendsto (fun t : ℝ => Real.sqrt (2 / Real.pi) *
      Real.exp (-(refNormRadius 1 (Real.sqrt (1 - t ^ 2)) t 1) ^ 2 / 2) *
      (refNormRadius 1 (Real.sqrt (1 - t ^ 2)) t 1 / t))
      (nhdsWithin 1 (Iio 1)) (nhds (Real.sqrt (2 / (Real.pi * Real.exp 1)))) := by
    rw [← hlim_val]
    exact (tendsto_const_nhds.mul (Real.continuous_exp.tendsto _ |>.comp ((hR1_tend.pow 2).neg.div_const 2))).mul hRt
  have hS2_eq : ∀ t ∈ Ioo (1 / 2 : ℝ) 1,
      agrsSurvival 1 (Real.sqrt (1 - t ^ 2)) t 0 2 =
        Real.sqrt (2 / Real.pi) *
          ∫ u in (refNormRadius 1 (Real.sqrt (1 - t ^ 2)) t 1)..(refNormRadius 1 (Real.sqrt (1 - t ^ 2)) t 1 / t),
            Real.exp (-u ^ 2 / 2) := by
    intro t ht
    have hσ : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
    have hρ : 0 < t := by linarith [ht.1]
    have hnr : noiseRatio (Real.sqrt (1 - t ^ 2)) t = t := by
      unfold noiseRatio proposalStd; rw [Real.sq_sqrt (by nlinarith [ht.1, ht.2])]; simp
    have h1lam : 1 + snrRatio (Real.sqrt (1 - t ^ 2)) t = 1 / t ^ 2 := by
      rw [one_add_snrRatio_eq_inv_noiseRatio_sq hσ hρ, hnr, inv_pow, one_div]
    have hS2 : agrsSurvival 1 (Real.sqrt (1 - t ^ 2)) t 0 2 =
        (targetMeasure 1 0 t (superlevelSet 1 (Real.sqrt (1 - t ^ 2)) t 0 (refLevel 1 (Real.sqrt (1 - t ^ 2)) t 1))).toReal -
          refMass 1 (Real.sqrt (1 - t ^ 2)) t 1 := by
      simp only [agrsSurvival, survivalAt, refMass]
      rw [← refLevel_eq_agrsLevel_zero, refLevel_one 1 hσ hρ, one_mul]
    rw [hS2, targetMeasure_refSuperlevel_eq_integral le_rfl hσ hρ le_rfl, refMass_one_eq_integral hσ hρ le_rfl,
      radialPrefactor_one, h1lam]
    simp only [Nat.sub_self, pow_zero, one_mul, Nat.cast_one]
    have hpow : (1 / t ^ 2 : ℝ) ^ (1 / 2 : ℝ) = 1 / t := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hρ.le]
    rw [hpow]
    set R₁ := refNormRadius 1 (Real.sqrt (1 - t ^ 2)) t 1
    have hsub : (1 / t) * ∫ r in (0 : ℝ)..R₁, Real.exp (-(1 / t ^ 2) * r ^ 2 / 2) =
        ∫ u in (0 : ℝ)..(R₁ / t), Real.exp (-u ^ 2 / 2) := by
      have h := intervalIntegral.integral_comp_mul_left (fun u => Real.exp (-u ^ 2 / 2))
        (inv_ne_zero hρ.ne') (a := 0) (b := R₁)
      simp only [mul_zero, inv_inv, smul_eq_mul] at h
      have h2 := congrArg ((1 / t) * ·) h
      simp only [one_div, inv_mul_cancel_left₀ hρ.ne'] at h2
      rw [show R₁ / t = t⁻¹ * R₁ by ring, ← h2, one_div]
      exact congrArg (t⁻¹ * ·) (intervalIntegral.integral_congr fun r _ => by congr 1; ring)
    rw [mul_assoc, hsub, ← mul_sub]
    congr 1
    have hc_exp : Continuous (fun u : ℝ => Real.exp (-u ^ 2 / 2)) := by fun_prop
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := (0 : ℝ)) (b := R₁) (c := R₁ / t)
      (hc_exp.intervalIntegrable _ _) (hc_exp.intervalIntegrable _ _)
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
  · filter_upwards [hev_Ioo] with t ht
    have hσ : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
    have hρ : 0 < t := by linarith [ht.1]
    set R₁ := refNormRadius 1 (Real.sqrt (1 - t ^ 2)) t 1
    have hR₁ : 0 < R₁ := refNormRadius_pos le_rfl hσ hρ le_rfl
    have hle : R₁ ≤ R₁ / t := (le_div_iff₀ hρ).mpr (by nlinarith [ht.2])
    rw [hS2_eq t ht, le_div_iff₀ (sub_pos.mpr ht.2)]
    have hint_ge : (R₁ / t - R₁) * Real.exp (-(R₁ / t) ^ 2 / 2) ≤
        ∫ u in R₁..(R₁ / t), Real.exp (-u ^ 2 / 2) := by
      have hc : ∫ _u in R₁..(R₁ / t), Real.exp (-(R₁ / t) ^ 2 / 2) =
          (R₁ / t - R₁) * Real.exp (-(R₁ / t) ^ 2 / 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [← hc]
      exact intervalIntegral.integral_mono_on hle (continuous_const.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu =>
          Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2])
    have hdiff : R₁ / t - R₁ = (R₁ / t) * (1 - t) := by field_simp [hρ.ne']
    rw [hdiff] at hint_ge
    have hmul := mul_le_mul_of_nonneg_left hint_ge (Real.sqrt_nonneg (2 / Real.pi))
    linarith
  · filter_upwards [hev_Ioo] with t ht
    have hσ : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
    have hρ : 0 < t := by linarith [ht.1]
    set R₁ := refNormRadius 1 (Real.sqrt (1 - t ^ 2)) t 1
    have hR₁ : 0 < R₁ := refNormRadius_pos le_rfl hσ hρ le_rfl
    have hle : R₁ ≤ R₁ / t := (le_div_iff₀ hρ).mpr (by nlinarith [ht.2])
    rw [hS2_eq t ht, div_le_iff₀ (sub_pos.mpr ht.2)]
    have hint_le : ∫ u in R₁..(R₁ / t), Real.exp (-u ^ 2 / 2) ≤
        (R₁ / t - R₁) * Real.exp (-R₁ ^ 2 / 2) := by
      have hc : ∫ _u in R₁..(R₁ / t), Real.exp (-R₁ ^ 2 / 2) =
          (R₁ / t - R₁) * Real.exp (-R₁ ^ 2 / 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [← hc]
      exact intervalIntegral.integral_mono_on hle (Continuous.intervalIntegrable (by fun_prop) _ _)
        (continuous_const.intervalIntegrable _ _) fun u hu =>
          Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2])
    have hdiff : R₁ / t - R₁ = (R₁ / t) * (1 - t) := by field_simp [hρ.ne']
    rw [hdiff] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le (Real.sqrt_nonneg (2 / Real.pi))
    linarith

/-- **Theorem 3(4):** Exact `E[K|μ]/D_KL` ratio classification and small-KL lower barrier as `t ↑ 1`. -/
theorem theorem_3_part4 :
    ((∀ (σ ρ : ℕ → ℝ) (μ : ℕ → Fin 1 → ℝ) (B : ℕ → ℕ → Set (Fin 1 → ℝ)),
        (∀ n, 0 < σ n ∧ 0 < ρ n ∧ IsCoveringEqualMass 1 (σ n) (ρ n) (μ n) (B n)) →
        Tendsto (fun n => klGauss 1 (σ n) (ρ n) (μ n)) atTop atTop →
        (∀ θ : ℝ, 0 ≤ θ →
          Tendsto
            (fun n => normSq (μ n) /
              ((σ n ^ 2 + ρ n ^ 2) * (2 * Real.log (1 / noiseRatio (σ n) (ρ n)))))
            atTop (nhds θ) →
          Tendsto
            (fun n => expectedRuntime 1 (σ n) (ρ n) (μ n) (B n) / klGauss 1 (σ n) (ρ n) (μ n))
            atTop (nhds ((2 / Real.log 3) * (θ / (1 + θ))))) ∧
        (Tendsto
            (fun n => normSq (μ n) /
              ((σ n ^ 2 + ρ n ^ 2) * (2 * Real.log (1 / noiseRatio (σ n) (ρ n)))))
            atTop atTop →
          Tendsto
            (fun n => expectedRuntime 1 (σ n) (ρ n) (μ n) (B n) / klGauss 1 (σ n) (ρ n) (μ n))
            atTop (nhds (2 / Real.log 3)))) ∧
      (∀ (σ ρ : ℝ), 0 < σ → 0 < ρ → ∀ B : ℕ → Set (Fin 1 → ℝ),
        IsCoveringEqualMass 1 σ ρ 0 B →
        agrsSurvival 1 σ ρ 0 2 / klGauss 1 σ ρ 0 ≤
          (expectedRuntime 1 σ ρ 0 B - 1) / klGauss 1 σ ρ 0) ∧
      (Tendsto
        (fun t : ℝ => (1 - t) *
          (agrsSurvival 1 (Real.sqrt (1 - t ^ 2)) t 0 2 /
            klGauss 1 (Real.sqrt (1 - t ^ 2)) t 0))
        (nhdsWithin 1 (Iio 1))
        (nhds (Real.sqrt (2 / (Real.pi * Real.exp 1)))) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ σ ρ : ℝ, 0 < σ → 0 < ρ → 1 - δ < noiseRatio σ ρ →
          |(1 - noiseRatio σ ρ) * (agrsSurvival 1 σ ρ 0 2 / klGauss 1 σ ρ 0) -
            Real.sqrt (2 / (Real.pi * Real.exp 1))| < ε) ∧
      (∀ C : ℝ, ∃ σ ρ : ℝ, 0 < σ ∧ 0 < ρ ∧ ∀ B : ℕ → Set (Fin 1 → ℝ),
        IsCoveringEqualMass 1 σ ρ 0 B →
        1 + C * klGauss 1 σ ρ 0 < expectedRuntime 1 σ ρ 0 B)) := by
  -- 1. Ratio classification for all diverging KL sequences
  have hratio : ∀ (σ ρ : ℕ → ℝ) (μ : ℕ → Fin 1 → ℝ) (B : ℕ → ℕ → Set (Fin 1 → ℝ)),
      (∀ n, 0 < σ n ∧ 0 < ρ n ∧ IsCoveringEqualMass 1 (σ n) (ρ n) (μ n) (B n)) →
      Tendsto (fun n => klGauss 1 (σ n) (ρ n) (μ n)) atTop atTop →
      (∀ θ : ℝ, 0 ≤ θ →
        Tendsto
          (fun n => normSq (μ n) /
            ((σ n ^ 2 + ρ n ^ 2) * (2 * Real.log (1 / noiseRatio (σ n) (ρ n)))))
          atTop (nhds θ) →
        Tendsto
          (fun n => expectedRuntime 1 (σ n) (ρ n) (μ n) (B n) / klGauss 1 (σ n) (ρ n) (μ n))
          atTop (nhds ((2 / Real.log 3) * (θ / (1 + θ))))) ∧
      (Tendsto
          (fun n => normSq (μ n) /
            ((σ n ^ 2 + ρ n ^ 2) * (2 * Real.log (1 / noiseRatio (σ n) (ρ n)))))
          atTop atTop →
        Tendsto
          (fun n => expectedRuntime 1 (σ n) (ρ n) (μ n) (B n) / klGauss 1 (σ n) (ρ n) (μ n))
          atTop (nhds (2 / Real.log 3))) := by
    intro σ ρ μ B hvalid hD_top
    let D : ℕ → ℝ := fun n => klGauss 1 (σ n) (ρ n) (μ n)
    let I : ℕ → ℝ := fun n => Real.log (1 / noiseRatio (σ n) (ρ n))
    let m2 : ℕ → ℝ := fun n => normSq (μ n) / (σ n ^ 2 + ρ n ^ 2)
    let r : ℕ → ℝ := fun n => m2 n / (2 * I n)
    have hI_pos : ∀ n, 0 < I n := fun n =>
      Real.log_pos ((one_lt_div (noiseRatio_pos (hvalid n).1 (hvalid n).2.1)).mpr
        (noiseRatio_lt_one (hvalid n).1 (hvalid n).2.1))
    have hD_pos : ∀ n, 0 < D n := fun n => klGauss_pos le_rfl (hvalid n).1 (hvalid n).2.1 (μ n)
    -- Show logStar(1/t_n) / D_n → 0 via Eq. (3.8)
    have hlogStar_zero : Tendsto (fun n => (logStar (1 / noiseRatio (σ n) (ρ n)) : ℝ) / D n) atTop (nhds 0) := by
      have hup : Tendsto (fun n => (2 + Real.log (D n + 1 / 2)) / D n) atTop (nhds 0) := by
        have h1 : Tendsto (fun n => (2 : ℝ) / D n) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop hD_top
        have h2 : Tendsto (fun n => Real.log (D n + 1 / 2) / D n) atTop (nhds 0) := by
          have hlog_x : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
            simpa [Real.rpow_neg_one, div_eq_mul_inv] using
              Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
          have hcomp := hlog_x.comp (hD_top.atTop_add (tendsto_const_nhds (x := (1 / 2 : ℝ))))
          have hratio_d : Tendsto (fun n => (D n + 1 / 2) / D n) atTop (nhds 1) := by
            have hinv : Tendsto (fun n => (1 / 2 : ℝ) / D n) atTop (nhds 0) :=
              tendsto_const_nhds.div_atTop hD_top
            have hsum := (tendsto_const_nhds (x := (1 : ℝ))).add hinv
            rw [add_zero] at hsum
            refine hsum.congr fun n => ?_
            have hDn := (hD_pos n).ne'; field_simp [hDn]
          have hprod := hcomp.mul hratio_d
          rw [zero_mul] at hprod
          refine hprod.congr' ?_
          filter_upwards [hD_top.eventually_ge_atTop 1] with n hn
          dsimp only [Function.comp_apply, D] at hn ⊢
          have h1 : klGauss 1 (σ n) (ρ n) (μ n) + 1 / 2 ≠ 0 := by linarith
          have h2 : klGauss 1 (σ n) (ρ n) (μ n) ≠ 0 := (hD_pos n).ne'
          field_simp [h1, h2]
        have hadd := h1.add h2
        rw [add_zero] at hadd
        exact hadd.congr fun n => by ring
      refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (hD_pos n).le) ?_ hup
      filter_upwards [hD_top.eventually_ge_atTop 1] with n hn
      have hI_le : I n < D n + 1 / 2 := by
        have hkl := klGauss_one_eq_noiseRatio (hvalid n).1 (hvalid n).2.1 (μ n)
        have hm2_nn : 0 ≤ m2 n := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        have h1t : 1 - (noiseRatio (σ n) (ρ n)) ^ 2 < 1 := by nlinarith [noiseRatio_pos (hvalid n).1 (hvalid n).2.1]
        dsimp only [D, I, m2] at hkl hm2_nn ⊢; linarith
      have h38 := logStar_exp_le (hI_pos n)
      rw [Real.exp_log (div_pos one_pos (noiseRatio_pos (hvalid n).1 (hvalid n).2.1))] at h38
      have hmax_le : max (Real.log (I n)) 0 ≤ Real.log (D n + 1 / 2) :=
        max_le (Real.log_le_log (hI_pos n) hI_le.le) (Real.log_nonneg (by linarith))
      exact div_le_div_of_nonneg_right (by linarith) (hD_pos n).le
    have hmain_eq : ∀ n, m2 n / (Real.log 3 * D n) =
        (2 / Real.log 3) * (r n / (1 + r n)) * ((I n + m2 n / 2) / D n) := by
      intro n
      have hIn := (hI_pos n).ne'
      have hDn := (hD_pos n).ne'
      have hlog3 := (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'
      have h1r : 1 + r n = (2 * I n + m2 n) / (2 * I n) := by dsimp only [r]; field_simp [hIn]
      have h2I : 2 * I n + m2 n ≠ 0 := by
        have hm2 : 0 ≤ m2 n := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        linarith [hI_pos n]
      rw [h1r]; dsimp only [r]; field_simp [hIn, hDn, hlog3, h2I]
    have hfactor1 : Tendsto (fun n => (I n + m2 n / 2) / D n) atTop (nhds 1) := by
      have hzero : Tendsto (fun n => (1 - (noiseRatio (σ n) (ρ n)) ^ 2) / (2 * D n)) atTop (nhds 0) := by
        refine squeeze_zero
          (fun n => div_nonneg (by nlinarith [noiseRatio_lt_one (hvalid n).1 (hvalid n).2.1, noiseRatio_pos (hvalid n).1 (hvalid n).2.1])
            (mul_nonneg zero_le_two (hD_pos n).le))
          (fun n => div_le_div_of_nonneg_right
            (by nlinarith [noiseRatio_pos (hvalid n).1 (hvalid n).2.1] : 1 - (noiseRatio (σ n) (ρ n)) ^ 2 ≤ 1)
            (mul_nonneg zero_le_two (hD_pos n).le))
          (tendsto_const_nhds.div_atTop (hD_top.const_mul_atTop zero_lt_two))
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hzero
      rw [add_zero] at h1
      refine h1.congr fun n => ?_
      have hkl := klGauss_one_eq_noiseRatio (hvalid n).1 (hvalid n).2.1 (μ n)
      have hDn := (hD_pos n).ne'
      dsimp only [D, I, m2] at hkl hDn ⊢
      field_simp [hDn]; linarith
    have hsandwich : ∀ L : ℝ,
        Tendsto (fun n => r n / (1 + r n)) atTop (nhds L) →
        Tendsto (fun n => expectedRuntime 1 (σ n) (ρ n) (μ n) (B n) / D n) atTop
          (nhds ((2 / Real.log 3) * L)) := by
      intro L hL
      have hmid : Tendsto (fun n => m2 n / (Real.log 3 * D n)) atTop (nhds ((2 / Real.log 3) * L)) := by
        simp_rw [hmain_eq]
        simpa using (tendsto_const_nhds.mul hL).mul hfactor1
      have hlo : Tendsto (fun n => (logStar (1 / noiseRatio (σ n) (ρ n)) : ℝ) / D n +
          m2 n / (Real.log 3 * D n) - 16 / D n) atTop (nhds ((2 / Real.log 3) * L)) := by
        have h16 : Tendsto (fun n => (16 : ℝ) / D n) atTop (nhds 0) := tendsto_const_nhds.div_atTop hD_top
        simpa using (hlogStar_zero.add hmid).sub h16
      have hhi : Tendsto (fun n => (logStar (1 / noiseRatio (σ n) (ρ n)) : ℝ) / D n +
          m2 n / (Real.log 3 * D n) + 7 / D n) atTop (nhds ((2 / Real.log 3) * L)) := by
        have h7 : Tendsto (fun n => (7 : ℝ) / D n) atTop (nhds 0) := tendsto_const_nhds.div_atTop hD_top
        simpa using (hlogStar_zero.add hmid).add h7
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun n => ?_) (fun n => ?_)
      · have h2 := (theorem_3_part2 (hvalid n).1 (hvalid n).2.1 (μ n) (hvalid n).2.2).2.1
        have hdiv := div_le_div_of_nonneg_right h2.le (hD_pos n).le
        have hrew : ((logStar (1 / noiseRatio (σ n) (ρ n)) : ℝ) +
            normSq (μ n) / ((σ n ^ 2 + ρ n ^ 2) * Real.log 3) - 16) / D n =
            (logStar (1 / noiseRatio (σ n) (ρ n)) : ℝ) / D n + m2 n / (Real.log 3 * D n) - 16 / D n := by
          dsimp only [m2]
          field_simp [(hD_pos n).ne', (add_pos (sq_pos_of_pos (hvalid n).1) (sq_pos_of_pos (hvalid n).2.1)).ne',
            (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne']
        linarith
      · have h2 := (theorem_3_part2 (hvalid n).1 (hvalid n).2.1 (μ n) (hvalid n).2.2).2.2
        have hdiv := div_le_div_of_nonneg_right h2.le (hD_pos n).le
        have hrew : ((logStar (1 / noiseRatio (σ n) (ρ n)) : ℝ) +
            normSq (μ n) / ((σ n ^ 2 + ρ n ^ 2) * Real.log 3) + 7) / D n =
            (logStar (1 / noiseRatio (σ n) (ρ n)) : ℝ) / D n + m2 n / (Real.log 3 * D n) + 7 / D n := by
          dsimp only [m2]
          field_simp [(hD_pos n).ne', (add_pos (sq_pos_of_pos (hvalid n).1) (sq_pos_of_pos (hvalid n).2.1)).ne',
            (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne']
        linarith
    have hr_rew : ∀ n, normSq (μ n) / ((σ n ^ 2 + ρ n ^ 2) * (2 * Real.log (1 / noiseRatio (σ n) (ρ n)))) = r n := by
      intro n; dsimp only [r, m2, I]; rw [div_div]
    constructor
    · intro θ hθ hθ_tend
      simp_rw [hr_rew] at hθ_tend
      exact hsandwich (θ / (1 + θ)) (hθ_tend.div (tendsto_const_nhds.add hθ_tend) (by linarith))
    · intro hr_top
      simp_rw [hr_rew] at hr_top
      have hL1 : Tendsto (fun n => r n / (1 + r n)) atTop (nhds 1) := by
        have hinv : Tendsto (fun n => 1 / (1 + r n)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop hr_top)
        have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
        rw [sub_zero] at hsub
        refine hsub.congr' ?_
        filter_upwards [hr_top.eventually_ge_atTop 1] with n hn
        field_simp [(by linarith : 1 + r n ≠ 0)]; ring
      simpa using hsandwich 1 hL1
  -- 2. S_2^0 / D_KL ≤ (E[K | 0] - 1) / D_KL
  have hS2_le : ∀ (σ ρ : ℝ), 0 < σ → 0 < ρ → ∀ B : ℕ → Set (Fin 1 → ℝ),
      IsCoveringEqualMass 1 σ ρ 0 B →
      agrsSurvival 1 σ ρ 0 2 / klGauss 1 σ ρ 0 ≤
        (expectedRuntime 1 σ ρ 0 B - 1) / klGauss 1 σ ρ 0 := by
    intro σ ρ hσ hρ B hB
    have hrt := expectedRuntime_eq_tsum_survival le_rfl hσ hρ 0 hB
    have hsum2 : agrsSurvival 1 σ ρ 0 1 + agrsSurvival 1 σ ρ 0 2 ≤ expectedRuntime 1 σ ρ 0 B := by
      rw [hrt.2]
      have h := hrt.1.sum_le_tsum (Finset.range 2) fun j _ => (agrsSurvival_pos le_rfl hσ hρ 0 j).le
      simpa [Finset.sum_range_succ] using h
    have hS1 : agrsSurvival 1 σ ρ 0 1 = 1 := by
      simp [agrsSurvival, agrsLevel, survivalAt, superlevelSet_zero 1 hσ hρ 0]
    exact div_le_div_of_nonneg_right (by linarith) (klGauss_pos le_rfl hσ hρ 0).le
  -- 3. Small-KL barrier limit as t → 1⁻
  have hlimit : Tendsto
      (fun t : ℝ => (1 - t) *
        (agrsSurvival 1 (Real.sqrt (1 - t ^ 2)) t 0 2 /
          klGauss 1 (Real.sqrt (1 - t ^ 2)) t 0))
      (nhdsWithin 1 (Iio 1))
      (nhds (Real.sqrt (2 / (Real.pi * Real.exp 1)))) := by
    have hev_Ioo : ∀ᶠ t : ℝ in nhdsWithin 1 (Iio 1), t ∈ Ioo (1 / 2 : ℝ) 1 :=
      Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))) self_mem_nhdsWithin
    have hdiv := agrsSurvival_two_div_tendsto.div klGauss_zero_div_sq_tendsto one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hev_Ioo] with t ht
    dsimp only [Pi.div_apply]
    have h1t : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    have hσ : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
    have hkl : klGauss 1 (Real.sqrt (1 - t ^ 2)) t 0 ≠ 0 :=
      (klGauss_pos le_rfl hσ (by linarith [ht.1]) 0).ne'
    field_simp [h1t, hkl]
  -- 4. Failure of uniform multiplicative bound 1 + C * D_KL
  have hno_C : ∀ C : ℝ, ∃ σ ρ : ℝ, 0 < σ ∧ 0 < ρ ∧ ∀ B : ℕ → Set (Fin 1 → ℝ),
      IsCoveringEqualMass 1 σ ρ 0 B →
      1 + C * klGauss 1 σ ρ 0 < expectedRuntime 1 σ ρ 0 B := by
    intro C
    set L := Real.sqrt (2 / (Real.pi * Real.exp 1))
    have hL : 0 < L := Real.sqrt_pos.mpr (by positivity)
    have hev1 : ∀ᶠ t : ℝ in nhdsWithin 1 (Iio 1),
        L / 2 < (1 - t) * (agrsSurvival 1 (Real.sqrt (1 - t ^ 2)) t 0 2 /
          klGauss 1 (Real.sqrt (1 - t ^ 2)) t 0) :=
      hlimit (Ioi_mem_nhds (half_lt_self hL))
    have hev2 : ∀ᶠ t : ℝ in nhdsWithin 1 (Iio 1),
        max (1 / 2 : ℝ) (1 - L / (2 * (max C 0 + 1))) < t ∧ t < 1 :=
      Filter.inter_mem
        (nhdsWithin_le_nhds (Ioi_mem_nhds (max_lt (by norm_num) (by
          have : 0 < L / (2 * (max C 0 + 1)) := div_pos hL (by positivity)
          linarith))))
        self_mem_nhdsWithin
    have hne : (nhdsWithin (1 : ℝ) (Iio 1)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Iio]; exact le_rfl)
    obtain ⟨t, ht1, ht2⟩ := (hev1.and hev2).exists
    have hσ : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith [lt_of_le_of_lt (le_max_left _ _) ht2.1, ht2.2])
    have hρ : 0 < t := lt_trans (by norm_num) (lt_of_le_of_lt (le_max_left _ _) ht2.1)
    refine ⟨Real.sqrt (1 - t ^ 2), t, hσ, hρ, fun B hB => ?_⟩
    have hD_pos := klGauss_pos le_rfl hσ hρ 0
    have h1t : 0 < 1 - t := sub_pos.mpr ht2.2
    have h1t_lt : 1 - t < L / (2 * (max C 0 + 1)) := by
      have := lt_of_le_of_lt (le_max_right _ _) ht2.1; linarith
    have hS2_gt : max C 0 + 1 < agrsSurvival 1 (Real.sqrt (1 - t ^ 2)) t 0 2 /
        klGauss 1 (Real.sqrt (1 - t ^ 2)) t 0 := by
      have h1 : L / 2 / (1 - t) < agrsSurvival 1 (Real.sqrt (1 - t ^ 2)) t 0 2 /
          klGauss 1 (Real.sqrt (1 - t ^ 2)) t 0 := (div_lt_iff₀ h1t).mpr (by linarith)
      have h2 : max C 0 + 1 < L / 2 / (1 - t) := by
        rw [lt_div_iff₀ h1t]
        have hmul := mul_lt_mul_of_pos_left h1t_lt (by positivity : 0 < max C 0 + 1)
        have hsimp : (max C 0 + 1) * (L / (2 * (max C 0 + 1))) = L / 2 := by
          field_simp [(by positivity : 0 < max C 0 + 1).ne']
        linarith
      linarith
    have hC_lt : C < (expectedRuntime 1 (Real.sqrt (1 - t ^ 2)) t 0 B - 1) /
        klGauss 1 (Real.sqrt (1 - t ^ 2)) t 0 :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_trans (le_max_left C 0) (by linarith)) hS2_gt)
        (hS2_le _ _ hσ hρ B hB)
    have := (lt_div_iff₀ hD_pos).mp hC_lt
    linarith
  have hlimit_all : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ σ ρ : ℝ, 0 < σ → 0 < ρ → 1 - δ < noiseRatio σ ρ →
        |(1 - noiseRatio σ ρ) * (agrsSurvival 1 σ ρ 0 2 / klGauss 1 σ ρ 0) -
          Real.sqrt (2 / (Real.pi * Real.exp 1))| < ε := by
    intro ε hε
    rcases Metric.tendsto_nhdsWithin_nhds.mp hlimit ε hε with ⟨δ, hδ, hdist⟩
    refine ⟨δ, hδ, fun σ ρ hσ hρ ht_gt => ?_⟩
    set t := noiseRatio σ ρ
    have ht0 : 0 < t := noiseRatio_pos hσ hρ
    have ht1 : t < 1 := noiseRatio_lt_one hσ hρ
    have hσ' : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    have hnr : noiseRatio (Real.sqrt (1 - t ^ 2)) t = t := by
      unfold noiseRatio proposalStd
      rw [Real.sq_sqrt (by nlinarith)]
      simp
    have hinv := agrsSurvival_two_and_kl_scale_inv hσ hρ hσ' ht0 hnr.symm
    rw [hinv.1, hinv.2]
    have hdt : dist t 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith
    simpa [Real.dist_eq] using hdist ht1 hdt
  exact ⟨hratio, hS2_le, ⟨hlimit, hlimit_all⟩, hno_C⟩

/-- **C3 (Theorem 3):** The four parts as proved in this file. The compared statement in `Main.lean`
adds the divergence of the prior-averaged runtime and the asymptotics as `t ↑ 1`, both proved in
`ChannelFacts.lean`. -/
theorem theorem_3_iterated_log_law_proved :
    (∀ (σ ρ : ℝ), 0 < σ → 0 < ρ →
      (logStar (1 / noiseRatio σ ρ) : ℤ) - 2 ≤ (crossoverIndex σ ρ : ℤ) ∧
      (crossoverIndex σ ρ : ℤ) ≤ (logStar (1 / noiseRatio σ ρ) : ℤ) + 1) ∧
    (∀ (σ ρ : ℝ), 0 < σ → 0 < ρ → ∀ (μ : Fin 1 → ℝ) (B : ℕ → Set (Fin 1 → ℝ)),
      IsCoveringEqualMass 1 σ ρ μ B →
      MeasureTheory.Integrable
        (fun ω => ((stopTime 1 σ ρ μ B ω).toNat : ℝ)) (agrsLaw 1 σ ρ B) ∧
      (logStar (1 / noiseRatio σ ρ) : ℝ) + normSq μ / ((σ ^ 2 + ρ ^ 2) * Real.log 3) - 16 <
        expectedRuntime 1 σ ρ μ B ∧
      expectedRuntime 1 σ ρ μ B <
        (logStar (1 / noiseRatio σ ρ) : ℝ) + normSq μ / ((σ ^ 2 + ρ ^ 2) * Real.log 3) + 7) ∧
    (∀ (σ ρ : ℝ), 0 < σ → 0 < ρ → ∀ B : (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ),
      IsBorelFamily 1 B → (∀ μ, IsCoveringEqualMass 1 σ ρ μ (B μ)) →
      MeasureTheory.Integrable
        (fun μ => expectedRuntime 1 σ ρ μ (B μ)) (priorMeasure 1 σ) ∧
      (logStar (Real.exp (mutualInfo 1 σ ρ)) : ℝ) - 16 <
        ∫ μ, expectedRuntime 1 σ ρ μ (B μ) ∂(priorMeasure 1 σ) ∧
      ∫ μ, expectedRuntime 1 σ ρ μ (B μ) ∂(priorMeasure 1 σ) <
        (logStar (Real.exp (mutualInfo 1 σ ρ)) : ℝ) + 8) ∧
    ((∀ (σ ρ : ℕ → ℝ) (μ : ℕ → Fin 1 → ℝ) (B : ℕ → ℕ → Set (Fin 1 → ℝ)),
        (∀ n, 0 < σ n ∧ 0 < ρ n ∧ IsCoveringEqualMass 1 (σ n) (ρ n) (μ n) (B n)) →
        Filter.Tendsto (fun n => klGauss 1 (σ n) (ρ n) (μ n)) Filter.atTop Filter.atTop →
        (∀ θ : ℝ, 0 ≤ θ →
          Filter.Tendsto
            (fun n => normSq (μ n) /
              ((σ n ^ 2 + ρ n ^ 2) * (2 * Real.log (1 / noiseRatio (σ n) (ρ n)))))
            Filter.atTop (nhds θ) →
          Filter.Tendsto
            (fun n => expectedRuntime 1 (σ n) (ρ n) (μ n) (B n) / klGauss 1 (σ n) (ρ n) (μ n))
            Filter.atTop (nhds ((2 / Real.log 3) * (θ / (1 + θ))))) ∧
        (Filter.Tendsto
            (fun n => normSq (μ n) /
              ((σ n ^ 2 + ρ n ^ 2) * (2 * Real.log (1 / noiseRatio (σ n) (ρ n)))))
            Filter.atTop Filter.atTop →
          Filter.Tendsto
            (fun n => expectedRuntime 1 (σ n) (ρ n) (μ n) (B n) / klGauss 1 (σ n) (ρ n) (μ n))
            Filter.atTop (nhds (2 / Real.log 3)))) ∧
      (∀ (σ ρ : ℝ), 0 < σ → 0 < ρ → ∀ B : ℕ → Set (Fin 1 → ℝ),
        IsCoveringEqualMass 1 σ ρ 0 B →
        agrsSurvival 1 σ ρ 0 2 / klGauss 1 σ ρ 0 ≤
          (expectedRuntime 1 σ ρ 0 B - 1) / klGauss 1 σ ρ 0) ∧
      (Filter.Tendsto
        (fun t : ℝ => (1 - t) *
          (agrsSurvival 1 (Real.sqrt (1 - t ^ 2)) t 0 2 /
            klGauss 1 (Real.sqrt (1 - t ^ 2)) t 0))
        (nhdsWithin 1 (Set.Iio 1))
        (nhds (Real.sqrt (2 / (Real.pi * Real.exp 1)))) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ σ ρ : ℝ, 0 < σ → 0 < ρ → 1 - δ < noiseRatio σ ρ →
          |(1 - noiseRatio σ ρ) * (agrsSurvival 1 σ ρ 0 2 / klGauss 1 σ ρ 0) -
            Real.sqrt (2 / (Real.pi * Real.exp 1))| < ε) ∧
      (∀ C : ℝ, ∃ σ ρ : ℝ, 0 < σ ∧ 0 < ρ ∧ ∀ B : ℕ → Set (Fin 1 → ℝ),
        IsCoveringEqualMass 1 σ ρ 0 B →
        1 + C * klGauss 1 σ ρ 0 < expectedRuntime 1 σ ρ 0 B)) :=
  ⟨fun _ _ hσ hρ => theorem_3_part1 hσ hρ,
   fun _ _ hσ hρ μ _ hB => theorem_3_part2 hσ hρ μ hB,
   fun _ _ hσ hρ B _ hB => theorem_3_part3 hσ hρ B hB,
   theorem_3_part4⟩

/-- **L7 (Lemma 7):** Complete assembly of `G_t`, crossover `y_J`, and post-crossover mass bounds. -/
theorem lemma_7_post_crossover_mass_bounds_proved :
    (∀ t : ℝ, 0 < t → t < 1 →
      StrictMonoOn (scaledStep t) (Set.Ioi 0) ∧
      ∀ y : ℝ, 0 < y → y ≤ 1 →
        (y ^ 2 / 3) * (1 - (2 / 3) * y ^ 2) ≤ (scaledStep t y) ^ 2) ∧
    (∀ σ ρ : ℝ, 0 < σ → 0 < ρ →
      (∀ k : ℕ, 1 ≤ k → scaledRad σ ρ (k + 1) = scaledStep (noiseRatio σ ρ) (scaledRad σ ρ k)) ∧
      1 ≤ crossoverIndex σ ρ ∧
      1 / Real.sqrt 2 < scaledRad σ ρ (crossoverIndex σ ρ) ∧
      scaledRad σ ρ (crossoverIndex σ ρ) ≤ 2 ∧
      ∀ n : ℕ,
        (3 / 20 : ℝ) * noiseRatio σ ρ * (3 : ℝ) ^ (-(n : ℝ) / 2) <
          refMass 1 σ ρ (crossoverIndex σ ρ + n) ∧
        refMass 1 σ ρ (crossoverIndex σ ρ + n) <
          (8 / 5 : ℝ) * noiseRatio σ ρ * (3 : ℝ) ^ (-(n : ℝ) / 2)) :=
  ⟨fun _ ht0 ht1 => ⟨scaledStep_strictMonoOn ht0 ht1, fun _ hy0 hy1 => scaledStep_sq_ge ht0 ht1 hy0 hy1⟩,
   fun _ _ hσ hρ =>
     ⟨fun _ hk => scaledRad_succ hσ hρ hk,
      (crossoverIndex_mem hσ hρ).1,
      scaledRad_crossover_gt hσ hρ,
      (crossoverIndex_mem hσ hρ).2.1,
      fun n => refMass_crossover_bounds hσ hρ n⟩⟩

/-- **L8 (Lemma 8):** Complete assembly of the exact accepted-layer coupling and universal 1D level bounds. -/
theorem lemma_8_coupling_and_level_bounds_proved :
    (∀ (d : ℕ), 1 ≤ d → ∀ (σ ρ : ℝ), 0 < σ → 0 < ρ →
      ∀ (μ : Fin d → ℝ) (B : ℕ → Set (Fin d → ℝ)), IsCoveringEqualMass d σ ρ μ B →
        coupleMeasure d μ ρ { p | tildeK d σ ρ μ p < ⊤ } = 1 ∧
        ∀ (j : ℕ) (A : Set (Fin d → ℝ)), MeasurableSet A →
          coupleMeasure d μ ρ { p | tildeK d σ ρ μ p = ((j + 1 : ℕ) : ℕ∞) ∧ p.1 ∈ A } =
            agrsLaw d σ ρ B { ω | stopTime d σ ρ μ B ω = ((j + 1 : ℕ) : ℕ∞) ∧
              outputX d σ ρ μ B ω ∈ A }) ∧
    (∀ (σ ρ : ℝ), 0 < σ → 0 < ρ → ∀ (μ : Fin 1 → ℝ),
      (∀ j : ℕ, agrsLevel 1 σ ρ μ (j + 1) < (33 / 10 : ℝ) / refMass 1 σ ρ j) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ crossoverIndex σ ρ →
        noiseRatio σ ρ * agrsLevel 1 σ ρ μ k ≤
          6 * (3 : ℝ) ^ (-((crossoverIndex σ ρ - k : ℕ) : ℝ) / 2)) ∧
      (∀ k : ℕ, 1 ≤ k →
        noiseRatio σ ρ * agrsLevel 1 σ ρ μ k ≤
          13 * (3 : ℝ) ^ (((k - crossoverIndex σ ρ : ℕ) : ℝ) / 2))) :=
  ⟨fun _ hd _ _ hσ hρ μ _ hB =>
     ⟨(coupleMeasure_tildeK_eq hd hσ hρ μ hB).2.2.1,
      fun j A hA => coupleMeasure_tildeK_eq_joint hd hσ hρ μ hB j A hA⟩,
   fun _ _ hσ hρ μ =>
     ⟨fun j => agrsLevel_one_lt_inv_refMass hσ hρ μ j,
      (noiseRatio_mul_agrsLevel_le hσ hρ μ).1,
      (noiseRatio_mul_agrsLevel_le hσ hρ μ).2⟩⟩

end GaussianAGRS
