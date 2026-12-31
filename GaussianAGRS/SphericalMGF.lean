/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GaussianAGRS.RadialIntegral

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spherical MGF Riccati Concavity, Radius Flow, and Proof of Theorem 1(1)

Proves:
1. Entire real-analyticity (`ContDiff ℝ ⊤`) of `sphF1`, `sphF2`, `sphMGF`, exact spherical MGF ODE
   `M_d''(z) + ((d - 1)/z) M_d'(z) = M_d(z)`, and Lemma 1.1 (`w' > 0`, `w'' < 0` on `[0, ∞)`).
2. Lemma 1.2: 1D real-analyticity (`ContDiffAt ℝ ⊤`) and 2D `C^∞` smoothness (`ContDiffAt ℝ ∞`)
   of `stdBallMass` and `stdBallRadius`, exact radius flow `∂R/∂a = M_d'(a R) / M_d(a R)`, and
   strict concavity `Φ'_{a₂, a₁} > 1`, `Φ''_{a₂, a₁} < 0` for `0 ≤ a₁ < a₂`.
3. Theorem 1(1): for `‖μ₁‖ < ‖μ₂‖`, `transferMap d σ ρ μ₂ μ₁` is `ContDiffOn ℝ ⊤`
   (real-analytic), strictly increasing, and strictly convex with strictly positive second derivative on `(0, r_{μ₁}^*)`.
-/

@[expose] public section

open scoped BigOperators ContDiff Topology
open MeasureTheory Set Filter

namespace GaussianAGRS

/-! ### Real-Analytic Power Series Helper (`ContDiff ℝ ⊤`) -/

/-- Real power series `∑' n, c n * x ^ n`. -/
noncomputable def powerSeries (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, c n * x ^ n

/-- Complex extension `∑' n, (c n : ℂ) * z ^ n` of a real power series. -/
noncomputable def powerSeriesC (c : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (c n : ℂ) * z ^ n

lemma powerSeriesC_ofReal (c : ℕ → ℝ) (x : ℝ) :
    (powerSeriesC c (x : ℂ)).re = powerSeries c x := by
  unfold powerSeriesC powerSeries
  have hterm : ∀ n : ℕ, ((c n : ℂ) * (x : ℂ) ^ n) = ((c n * x ^ n : ℝ) : ℂ) := fun n => by
    push_cast; rfl
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]

lemma summable_powerSeriesC {c : ℕ → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hc : ∀ n, |c n| ≤ C / (Nat.factorial n : ℝ)) (z : ℂ) :
    Summable fun n : ℕ => (c n : ℂ) * z ^ n := by
  have hexp0 : Summable fun n : ℕ => ‖z‖ ^ n / (Nat.factorial n : ℝ) := by
    simpa [div_eq_mul_inv, mul_comm] using Real.summable_pow_div_factorial ‖z‖
  have hexp : Summable fun n : ℕ => C * (‖z‖ ^ n / (Nat.factorial n : ℝ)) := hexp0.mul_left C
  refine Summable.of_norm_bounded hexp fun n => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  calc |c n| * ‖z‖ ^ n
      ≤ (C / (Nat.factorial n : ℝ)) * ‖z‖ ^ n :=
        mul_le_mul_of_nonneg_right (hc n) (pow_nonneg (norm_nonneg z) _)
    _ = C * (‖z‖ ^ n / (Nat.factorial n : ℝ)) := by ring

lemma hasDerivAt_powerSeriesC {c : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ n, |c n| ≤ C / (Nat.factorial n : ℝ)) (z : ℂ) :
    HasDerivAt (powerSeriesC c)
      (powerSeriesC (fun n => ((n + 1 : ℕ) : ℝ) * c (n + 1)) z) z := by
  let R : ℝ := ‖z‖ + 1
  have hR : 0 ≤ R := by positivity
  let u : ℕ → ℝ := fun n =>
    match n with
    | 0 => 0
    | m + 1 => C * (R ^ m / (Nat.factorial m : ℝ))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    change Summable fun m : ℕ => C * (R ^ m / (Nat.factorial m : ℝ))
    have h1 : Summable fun m : ℕ => R ^ m / (Nat.factorial m : ℝ) := by
      simpa [div_eq_mul_inv, mul_comm] using Real.summable_pow_div_factorial R
    exact h1.mul_left C
  have hcm_le : ∀ m : ℕ, |c (m + 1)| * ((m + 1 : ℕ) : ℝ) ≤ C / (Nat.factorial m : ℝ) := by
    intro m
    have h1 := hc (m + 1)
    have hfac : (Nat.factorial (m + 1) : ℝ) = ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac] at h1
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hmf : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    calc |c (m + 1)| * ((m + 1 : ℕ) : ℝ)
        ≤ (C / (((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ))) * ((m + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hm1.le
      _ = C / (Nat.factorial m : ℝ) := by field_simp [hm1.ne', hmf.ne']
  have hdiff := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℂ) (F := ℂ)
    (g := fun n (w : ℂ) => (c n : ℂ) * w ^ n)
    (g' := fun n (w : ℂ) => (c n : ℂ) * ((n : ℂ) * w ^ (n - 1)))
    (t := Metric.ball z 1) (y₀ := z) hu Metric.isOpen_ball
    (convex_ball z 1).isPreconnected
    (fun n w _ => (hasDerivAt_pow n w).const_mul (c n : ℂ))
    (fun n w hw => by
      cases n with
      | zero => simp [u]
      | succ m =>
        simp only [u, Nat.add_sub_cancel]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_natCast, norm_pow]
        have hwR : ‖w‖ ≤ R := by
          have hdist : ‖w - z‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
          have htri := norm_le_insert' w z
          linarith [norm_sub_rev w z]
        calc |c (m + 1)| * (((m + 1 : ℕ) : ℝ) * ‖w‖ ^ m)
            = (|c (m + 1)| * ((m + 1 : ℕ) : ℝ)) * ‖w‖ ^ m := by ring
          _ ≤ (C / (Nat.factorial m : ℝ)) * R ^ m :=
              mul_le_mul (hcm_le m) (pow_le_pow_left₀ (norm_nonneg w) hwR m)
                (pow_nonneg (norm_nonneg w) m) (by positivity)
          _ = C * (R ^ m / (Nat.factorial m : ℝ)) := by ring)
    (Metric.mem_ball_self zero_lt_one) (summable_powerSeriesC hC hc z)
    (Metric.mem_ball_self zero_lt_one)
  have hshift :
      (∑' n : ℕ, (c n : ℂ) * ((n : ℂ) * z ^ (n - 1))) =
        powerSeriesC (fun m => ((m + 1 : ℕ) : ℝ) * c (m + 1)) z := by
    have hsum' : Summable fun n : ℕ => (c n : ℂ) * ((n : ℂ) * z ^ (n - 1)) := by
      refine Summable.of_norm_bounded hu fun n => ?_
      cases n with
      | zero => simp [u]
      | succ m =>
        simp only [u, Nat.add_sub_cancel]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_natCast, norm_pow]
        have hzR : ‖z‖ ≤ R := by dsimp [R]; linarith
        calc |c (m + 1)| * (((m + 1 : ℕ) : ℝ) * ‖z‖ ^ m)
            = (|c (m + 1)| * ((m + 1 : ℕ) : ℝ)) * ‖z‖ ^ m := by ring
          _ ≤ (C / (Nat.factorial m : ℝ)) * R ^ m :=
              mul_le_mul (hcm_le m) (pow_le_pow_left₀ (norm_nonneg z) hzR m)
                (pow_nonneg (norm_nonneg z) m) (by positivity)
          _ = C * (R ^ m / (Nat.factorial m : ℝ)) := by ring
    rw [hsum'.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    unfold powerSeriesC
    congr 1; ext m; push_cast; ring
  rw [hshift] at hdiff
  exact hdiff

lemma contDiff_powerSeriesC {c : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ n, |c n| ≤ C / (Nat.factorial n : ℝ)) :
    ContDiff ℂ ⊤ (powerSeriesC c) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have hana : AnalyticAt ℂ (powerSeriesC c) z :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (Eventually.of_forall fun w => (hasDerivAt_powerSeriesC hC hc w).differentiableAt)
  exact hana.contDiffAt

lemma contDiff_powerSeries {c : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ n, |c n| ≤ C / (Nat.factorial n : ℝ)) :
    ContDiff ℝ ⊤ (powerSeries c) := by
  have heq : powerSeries c = fun x : ℝ => (powerSeriesC c (x : ℂ)).re :=
    funext fun x => (powerSeriesC_ofReal c x).symm
  rw [heq]
  exact (contDiff_powerSeriesC hC hc).real_of_complex

lemma hasDerivAt_powerSeries {c : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ n, |c n| ≤ C / (Nat.factorial n : ℝ)) (x : ℝ) :
    HasDerivAt (powerSeries c)
      (powerSeries (fun n => ((n + 1 : ℕ) : ℝ) * c (n + 1)) x) x := by
  have heq : powerSeries c = fun t : ℝ => (powerSeriesC c (t : ℂ)).re :=
    funext fun t => (powerSeriesC_ofReal c t).symm
  rw [heq, ← powerSeriesC_ofReal]
  exact (hasDerivAt_powerSeriesC hC hc (x : ℂ)).real_of_complex

/-! ### Spherical MGF Series `sphF1`, `sphF2`, `sphMGF`, ODE (1.3), and Lemma 1.1 -/

/-- Complex spherical MGF `M_d(z)` on `ℂ`. -/
noncomputable def sphMGFC (d : ℕ) (z : ℂ) : ℂ :=
  powerSeriesC (fun n => sphCoeff d n / (Nat.factorial (2 * n) : ℝ)) (z ^ 2)

lemma sphF1_coeff_bound {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    |sphCoeff d n / (Nat.factorial (2 * n) : ℝ)| ≤ 1 / (Nat.factorial n : ℝ) := by
  rw [abs_of_pos (div_pos (sphCoeff_pos hd n) (Nat.cast_pos.mpr (Nat.factorial_pos _)))]
  have h1 : sphCoeff d n ≤ 1 := sphCoeff_le_one hd n
  have h2 : (Nat.factorial n : ℝ) ≤ (Nat.factorial (2 * n) : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  exact div_le_div₀ zero_le_one h1 (Nat.cast_pos.mpr (Nat.factorial_pos n)) h2

lemma sphF2_coeff_bound {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    |sphCoeff d (n + 1) / (Nat.factorial (2 * n + 1) : ℝ)| ≤ 1 / (Nat.factorial n : ℝ) := by
  rw [abs_of_pos (div_pos (sphCoeff_pos hd (n + 1)) (Nat.cast_pos.mpr (Nat.factorial_pos _)))]
  have h1 : sphCoeff d (n + 1) ≤ 1 := sphCoeff_le_one hd (n + 1)
  have h2 : (Nat.factorial n : ℝ) ≤ (Nat.factorial (2 * n + 1) : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  exact div_le_div₀ zero_le_one h1 (Nat.cast_pos.mpr (Nat.factorial_pos n)) h2

lemma contDiff_sphF1 {d : ℕ} (hd : 1 ≤ d) : ContDiff ℝ ⊤ (sphF1 d) :=
  contDiff_powerSeries zero_le_one (sphF1_coeff_bound hd)

lemma contDiff_sphF2 {d : ℕ} (hd : 1 ≤ d) : ContDiff ℝ ⊤ (sphF2 d) :=
  contDiff_powerSeries zero_le_one (sphF2_coeff_bound hd)

lemma sphMGF_eq_sphF1_sq (d : ℕ) (z : ℝ) : sphMGF d z = sphF1 d (z ^ 2) := by
  unfold sphMGF sphF1
  congr 1; ext n
  rw [← pow_mul]

lemma sphMGFC_ofReal_eq (d : ℕ) (z : ℝ) : sphMGFC d (z : ℂ) = (sphMGF d z : ℂ) := by
  unfold sphMGFC sphMGF powerSeriesC
  have hterm : ∀ n : ℕ,
      ((sphCoeff d n / (Nat.factorial (2 * n) : ℝ) : ℝ) : ℂ) * ((z : ℂ) ^ 2) ^ n =
        ((sphCoeff d n / (Nat.factorial (2 * n) : ℝ) * z ^ (2 * n) : ℝ) : ℂ) := fun n => by
    rw [← pow_mul]; push_cast; rfl
  simp_rw [hterm]
  rw [Complex.ofReal_tsum]

lemma contDiff_sphMGFC {d : ℕ} (hd : 1 ≤ d) : ContDiff ℂ ⊤ (sphMGFC d) := by
  unfold sphMGFC
  exact (contDiff_powerSeriesC zero_le_one (sphF1_coeff_bound hd)).comp (contDiff_id.pow 2)

lemma contDiff_sphMGF {d : ℕ} (hd : 1 ≤ d) : ContDiff ℝ ⊤ (sphMGF d) := by
  have heq : sphMGF d = fun z => sphF1 d (z ^ 2) := funext (sphMGF_eq_sphF1_sq d)
  rw [heq]
  exact (contDiff_sphF1 hd).comp (contDiff_id.pow 2)

lemma sphF1_zero (d : ℕ) : sphF1 d 0 = 1 := by
  rw [show (0 : ℝ) = (0 : ℝ) ^ 2 by norm_num, ← sphMGF_eq_sphF1_sq]
  unfold sphMGF
  rw [tsum_eq_single 0]
  · simp [sphCoeff_zero]
  · intro n hn
    have : 2 * n ≠ 0 := by omega
    simp [zero_pow this]

lemma sphF1_ge_one {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ sphF1 d x := by
  have hsq : sphF1 d x = sphMGF d (Real.sqrt x) := by
    rw [sphMGF_eq_sphF1_sq, Real.sq_sqrt hx]
  rw [hsq]
  exact sphMGF_ge_one hd _

lemma sphF1_pos {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) : 0 < sphF1 d x :=
  lt_of_lt_of_le zero_lt_one (sphF1_ge_one hd hx)

lemma sphF2_pos {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) : 0 < sphF2 d x := by
  unfold sphF2
  have hsum : Summable fun n : ℕ => sphCoeff d (n + 1) / (Nat.factorial (2 * n + 1) : ℝ) * x ^ n := by
    have := (summable_powerSeriesC zero_le_one (sphF2_coeff_bound hd) (x : ℂ)).map
      Complex.reCLM Complex.reCLM.continuous
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, Complex.reCLM_apply]
    rw [show ((sphCoeff d (n + 1) / (Nat.factorial (2 * n + 1) : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ n =
      ((sphCoeff d (n + 1) / (Nat.factorial (2 * n + 1) : ℝ) * x ^ n : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  have h0 : 0 < sphCoeff d (0 + 1) / (Nat.factorial (2 * 0 + 1) : ℝ) * x ^ 0 := by
    have hc : 0 < sphCoeff d 1 := sphCoeff_pos hd 1
    simp [hc]
  exact lt_of_lt_of_le h0 (hsum.le_tsum 0 fun n _ =>
    mul_nonneg (div_nonneg (sphCoeff_pos hd _).le (Nat.cast_nonneg _)) (pow_nonneg hx n))

lemma hasDerivAt_sphF1 {d : ℕ} (hd : 1 ≤ d) (x : ℝ) :
    HasDerivAt (sphF1 d) ((1 / 2 : ℝ) * sphF2 d x) x := by
  have h := hasDerivAt_powerSeries zero_le_one (sphF1_coeff_bound hd) x
  have heq : powerSeries (fun n => ((n + 1 : ℕ) : ℝ) *
        (sphCoeff d (n + 1) / (Nat.factorial (2 * (n + 1)) : ℝ))) x =
      (1 / 2 : ℝ) * sphF2 d x := by
    unfold sphF2
    unfold powerSeries
    rw [← tsum_mul_left]
    congr 1; ext n
    dsimp only
    have hfac : (Nat.factorial (2 * (n + 1)) : ℝ) =
        (2 * ((n + 1 : ℕ) : ℝ)) * (Nat.factorial (2 * n + 1) : ℝ) := by
      have : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [this, Nat.factorial_succ]
      push_cast; ring
    rw [hfac]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hnf : (Nat.factorial (2 * n + 1) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
    field_simp [hn1, hnf]
  rw [heq] at h
  exact h

lemma hasDerivAt_sphMGF {d : ℕ} (hd : 1 ≤ d) (z : ℝ) :
    HasDerivAt (sphMGF d) (z * sphF2 d (z ^ 2)) z := by
  have heq : sphMGF d = fun t => sphF1 d (t ^ 2) := funext (sphMGF_eq_sphF1_sq d)
  rw [heq]
  have h := (hasDerivAt_sphF1 hd (z ^ 2)).comp z (by simpa using hasDerivAt_pow 2 z : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z) z)
  have hval : (1 / 2 : ℝ) * sphF2 d (z ^ 2) * (2 * z) = z * sphF2 d (z ^ 2) := by ring
  rw [← hval]
  exact h

lemma deriv_sphMGF {d : ℕ} (hd : 1 ≤ d) (z : ℝ) :
    deriv (sphMGF d) z = z * sphF2 d (z ^ 2) :=
  (hasDerivAt_sphMGF hd z).deriv

lemma deriv_sphMGF_zero {d : ℕ} (hd : 1 ≤ d) : deriv (sphMGF d) 0 = 0 := by
  rw [deriv_sphMGF hd 0, zero_mul]

/-- Exact power-series Bessel identity: `d · f₂(x) + 2 x · f₂'(x) = f₁(x)` for all `x ∈ ℝ`. -/
lemma sphF2_ode {d : ℕ} (hd : 1 ≤ d) (x : ℝ) :
    (d : ℝ) * sphF2 d x + 2 * x * deriv (sphF2 d) x = sphF1 d x := by
  have hd2 := hasDerivAt_powerSeries zero_le_one (sphF2_coeff_bound hd) x
  change HasDerivAt (sphF2 d) _ x at hd2
  rw [hd2.deriv]
  unfold sphF2 sphF1 powerSeries
  have hs1 : Summable fun n : ℕ =>
      (d : ℝ) * (sphCoeff d (n + 1) / (Nat.factorial (2 * n + 1) : ℝ) * x ^ n) := by
    have h := (summable_powerSeriesC zero_le_one (sphF2_coeff_bound hd) (x : ℂ)).map
      Complex.reCLM Complex.reCLM.continuous
    refine (h.congr fun n => ?_).mul_left (d : ℝ)
    simp only [Function.comp_apply, Complex.reCLM_apply]
    rw [show ((sphCoeff d (n + 1) / (Nat.factorial (2 * n + 1) : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ n =
      ((sphCoeff d (n + 1) / (Nat.factorial (2 * n + 1) : ℝ) * x ^ n : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  have hs2_raw : Summable fun n : ℕ =>
      ((n + 1 : ℕ) : ℝ) * (sphCoeff d (n + 2) / (Nat.factorial (2 * (n + 1) + 1) : ℝ)) * x ^ n := by
    have hc' : ∀ n : ℕ, |((n + 1 : ℕ) : ℝ) *
        (sphCoeff d (n + 2) / (Nat.factorial (2 * (n + 1) + 1) : ℝ))| ≤ 1 / (Nat.factorial n : ℝ) := by
      intro n
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
      have h1 := sphF2_coeff_bound hd (n + 1)
      have hfac : (Nat.factorial (n + 1) : ℝ) = ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac] at h1
      calc ((n + 1 : ℕ) : ℝ) * |sphCoeff d (n + 2) / (Nat.factorial (2 * (n + 1) + 1) : ℝ)|
          ≤ ((n + 1 : ℕ) : ℝ) * (1 / (((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 / (Nat.factorial n : ℝ) := by
            field_simp [(by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)).ne',
              (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne']
    have h := (summable_powerSeriesC zero_le_one hc' (x : ℂ)).map
      Complex.reCLM Complex.reCLM.continuous
    refine h.congr fun n => ?_
    change (((((n + 1 : ℕ) : ℝ) *
      (sphCoeff d (n + 2) / (Nat.factorial (2 * (n + 1) + 1) : ℝ)) : ℝ) : ℂ) * (x : ℂ) ^ n).re = _
    rw [show (((((n + 1 : ℕ) : ℝ) *
        (sphCoeff d (n + 2) / (Nat.factorial (2 * (n + 1) + 1) : ℝ)) : ℝ) : ℂ) * (x : ℂ) ^ n) =
      ((((n + 1 : ℕ) : ℝ) *
        (sphCoeff d (n + 2) / (Nat.factorial (2 * (n + 1) + 1) : ℝ)) * x ^ n : ℝ) : ℂ) by
        push_cast; rfl, Complex.ofReal_re]
  have hs2_shift : Summable fun n : ℕ =>
      (2 * (n : ℝ)) * (sphCoeff d (n + 1) / (Nat.factorial (2 * n + 1) : ℝ) * x ^ n) := by
    rw [← summable_nat_add_iff 1]
    refine (hs2_raw.mul_left (2 * x)).congr fun m => ?_
    push_cast
    rw [pow_succ]; ring
  have hterm2 :
      2 * x * ∑' n : ℕ,
        ((n + 1 : ℕ) : ℝ) * (sphCoeff d (n + 2) / (Nat.factorial (2 * (n + 1) + 1) : ℝ)) * x ^ n =
      ∑' n : ℕ, (2 * (n : ℝ)) * (sphCoeff d (n + 1) / (Nat.factorial (2 * n + 1) : ℝ) * x ^ n) := by
    rw [hs2_shift.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
    rw [← tsum_mul_left]
    congr 1; ext m
    push_cast; rw [pow_succ]; ring
  rw [← tsum_mul_left, hterm2, ← hs1.tsum_add hs2_shift]
  congr 1; ext n
  rw [sphCoeff_succ]
  have hfac : (Nat.factorial (2 * n + 1) : ℝ) = (2 * (n : ℝ) + 1) * (Nat.factorial (2 * n) : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac]
  have hden1 : (d : ℝ) + 2 * (n : ℝ) ≠ 0 := by positivity
  have hden2 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have hfac0 : (Nat.factorial (2 * n) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  field_simp [hden1, hden2, hfac0]

/-- Lemma 1.1(1) / Equation (1.3): `M_d''(z) + (d - 1) f₂(z²) = M_d(z)` for all `z ∈ ℝ`. -/
theorem sphMGF_ode_all {d : ℕ} (hd : 1 ≤ d) (z : ℝ) :
    deriv (deriv (sphMGF d)) z + ((d : ℝ) - 1) * sphF2 d (z ^ 2) = sphMGF d z := by
  have heq : deriv (sphMGF d) = fun t => t * sphF2 d (t ^ 2) := funext (deriv_sphMGF hd)
  rw [heq]
  have hcomp : HasDerivAt (fun t => sphF2 d (t ^ 2)) (deriv (sphF2 d) (z ^ 2) * (2 * z)) z :=
    (((contDiff_sphF2 hd).differentiable (by simp)).differentiableAt.hasDerivAt).comp z
      (by simpa using hasDerivAt_pow 2 z : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z) z)
  have hmul : HasDerivAt (fun t => t * sphF2 d (t ^ 2))
      (1 * sphF2 d (z ^ 2) + z * (deriv (sphF2 d) (z ^ 2) * (2 * z))) z :=
    (hasDerivAt_id z).mul hcomp
  rw [hmul.deriv, sphMGF_eq_sphF1_sq, ← sphF2_ode hd (z ^ 2)]
  ring

/-- Equation (1.3) in standard form for `z ≠ 0`. -/
theorem sphMGF_ode {d : ℕ} (hd : 1 ≤ d) {z : ℝ} (hz : z ≠ 0) :
    deriv (deriv (sphMGF d)) z + ((d : ℝ) - 1) / z * deriv (sphMGF d) z = sphMGF d z := by
  have h := sphMGF_ode_all hd z
  rw [deriv_sphMGF hd z]
  have : ((d : ℝ) - 1) / z * (z * sphF2 d (z ^ 2)) = ((d : ℝ) - 1) * sphF2 d (z ^ 2) := by
    field_simp [hz]
  rw [this]
  exact h

lemma sphW_zero (d : ℕ) : sphW d 0 = 0 := by
  simp [sphW]

lemma sphW_sq {d : ℕ} (hd : 1 ≤ d) (z : ℝ) :
    sphW d (z ^ 2) = z * (deriv (sphMGF d) z / sphMGF d z) := by
  unfold sphW
  rw [deriv_sphMGF hd z, sphMGF_eq_sphF1_sq]
  ring

lemma contDiffOn_sphW_posF1 {d : ℕ} (hd : 1 ≤ d) :
    ContDiffOn ℝ ⊤ (sphW d) { t : ℝ | 0 < sphF1 d t } := by
  unfold sphW
  exact contDiffOn_id.mul
    ((contDiff_sphF2 hd).contDiffOn.div (contDiff_sphF1 hd).contDiffOn fun _ ht => ht.ne')

lemma isOpen_posF1 {d : ℕ} (hd : 1 ≤ d) : IsOpen { t : ℝ | 0 < sphF1 d t } :=
  isOpen_lt continuous_const (contDiff_sphF1 hd).continuous

lemma contDiffAt_sphW {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    ContDiffAt ℝ ⊤ (sphW d) x :=
  (contDiffOn_sphW_posF1 hd).contDiffAt ((isOpen_posF1 hd).mem_nhds (sphF1_pos hd hx))

lemma sphW_pos {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 < x) : 0 < sphW d x := by
  unfold sphW
  exact mul_pos hx (div_pos (sphF2_pos hd hx.le) (sphF1_pos hd hx.le))

/-- Lemma 1.1(2) / Equation (1.5): Riccati ODE on `{t | 0 < sphF1 d t}`. -/
lemma sphW_riccati_of_posF1 {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 < sphF1 d x) :
    2 * x * deriv (sphW d) x = x - ((d : ℝ) - 2) * sphW d x - (sphW d x) ^ 2 := by
  have hd1 : HasDerivAt (sphF1 d) ((1 / 2 : ℝ) * sphF2 d x) x := hasDerivAt_sphF1 hd x
  have hd2 : HasDerivAt (sphF2 d) (deriv (sphF2 d) x) x :=
    ((contDiff_sphF2 hd).differentiable (by simp)).differentiableAt.hasDerivAt
  have hnum : HasDerivAt (fun t => t * sphF2 d t) (1 * sphF2 d x + x * deriv (sphF2 d) x) x :=
    (hasDerivAt_id x).mul hd2
  have hdiv : HasDerivAt (fun t => (t * sphF2 d t) / sphF1 d t)
      (((1 * sphF2 d x + x * deriv (sphF2 d) x) * sphF1 d x -
        (x * sphF2 d x) * ((1 / 2 : ℝ) * sphF2 d x)) / (sphF1 d x) ^ 2) x :=
    hnum.div hd1 hx.ne'
  have hweq : sphW d = fun t => (t * sphF2 d t) / sphF1 d t := by
    ext t; unfold sphW; ring
  rw [hweq, hdiv.deriv]
  have hode := sphF2_ode hd x
  field_simp [hx.ne']
  have hode2 : 2 * x * deriv (sphF2 d) x = sphF1 d x - (d : ℝ) * sphF2 d x := by linarith
  calc x * (2 * (sphF2 d x + x * deriv (sphF2 d) x) * sphF1 d x - x * sphF2 d x ^ 2)
      = x * ((2 * sphF2 d x + 2 * x * deriv (sphF2 d) x) * sphF1 d x - x * sphF2 d x ^ 2) := by ring
    _ = x * ((2 * sphF2 d x + (sphF1 d x - (d : ℝ) * sphF2 d x)) * sphF1 d x - x * sphF2 d x ^ 2) := by rw [hode2]
    _ = x * (sphF1 d x * (sphF1 d x - sphF2 d x * ((d : ℝ) - 2)) - x * sphF2 d x ^ 2) := by ring

theorem sphW_riccati {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    2 * x * deriv (sphW d) x = x - ((d : ℝ) - 2) * sphW d x - (sphW d x) ^ 2 :=
  sphW_riccati_of_posF1 hd (sphF1_pos hd hx)

/-- First differentiated Riccati identity: `2 x w''(x) = 1 - (d + 2 w(x)) w'(x)`. -/
lemma sphW_riccati_deriv1_of_posF1 {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 < sphF1 d x) :
    2 * x * deriv (deriv (sphW d)) x = 1 - ((d : ℝ) + 2 * sphW d x) * deriv (sphW d) x := by
  have hU := isOpen_posF1 hd
  have hW : ContDiffOn ℝ ⊤ (sphW d) { t | 0 < sphF1 d t } := contDiffOn_sphW_posF1 hd
  have hW' : ContDiffOn ℝ ⊤ (deriv (sphW d)) { t | 0 < sphF1 d t } :=
    hW.deriv_of_isOpen hU le_top
  have hdw : HasDerivAt (sphW d) (deriv (sphW d) x) x :=
    ((hW.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have hdw' : HasDerivAt (deriv (sphW d)) (deriv (deriv (sphW d)) x) x :=
    ((hW'.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have hlhs : HasDerivAt (fun t => 2 * t * deriv (sphW d) t)
      (2 * deriv (sphW d) x + 2 * x * deriv (deriv (sphW d)) x) x := by
    have h2x : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    exact h2x.mul hdw'
  have hrhs : HasDerivAt (fun t => t - ((d : ℝ) - 2) * sphW d t - (sphW d t) ^ 2)
      (1 - ((d : ℝ) - 2) * deriv (sphW d) x - 2 * sphW d x * deriv (sphW d) x) x := by
    have h1 := (hasDerivAt_id x).sub (hdw.const_mul ((d : ℝ) - 2))
    have h2 : HasDerivAt (fun t => (sphW d t) ^ 2) (2 * sphW d x * deriv (sphW d) x) x := by
      have h := hdw.pow 2
      convert h using 1; ring
    exact h1.sub h2
  have hev : (fun t => 2 * t * deriv (sphW d) t) =ᶠ[𝓝 x]
      (fun t => t - ((d : ℝ) - 2) * sphW d t - (sphW d t) ^ 2) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun t ht => sphW_riccati_of_posF1 hd ht
  have heq := (hlhs.congr_of_eventuallyEq hev.symm).unique hrhs
  linarith

/-- Second differentiated Riccati identity:
`2 x w'''(x) + (d + 2 + 2 w(x)) w''(x) = -2 (w'(x))²`. -/
lemma sphW_riccati_deriv2_of_posF1 {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 < sphF1 d x) :
    2 * x * deriv (deriv (deriv (sphW d))) x +
      ((d : ℝ) + 2 + 2 * sphW d x) * deriv (deriv (sphW d)) x =
      -2 * (deriv (sphW d) x) ^ 2 := by
  have hU := isOpen_posF1 hd
  have hW : ContDiffOn ℝ ⊤ (sphW d) { t | 0 < sphF1 d t } := contDiffOn_sphW_posF1 hd
  have hW' : ContDiffOn ℝ ⊤ (deriv (sphW d)) { t | 0 < sphF1 d t } :=
    hW.deriv_of_isOpen hU le_top
  have hW'' : ContDiffOn ℝ ⊤ (deriv (deriv (sphW d))) { t | 0 < sphF1 d t } :=
    hW'.deriv_of_isOpen hU le_top
  have hdw : HasDerivAt (sphW d) (deriv (sphW d) x) x :=
    ((hW.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have hdw' : HasDerivAt (deriv (sphW d)) (deriv (deriv (sphW d)) x) x :=
    ((hW'.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have hdw'' : HasDerivAt (deriv (deriv (sphW d))) (deriv (deriv (deriv (sphW d))) x) x :=
    ((hW''.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have hlhs : HasDerivAt (fun t => 2 * t * deriv (deriv (sphW d)) t)
      (2 * deriv (deriv (sphW d)) x + 2 * x * deriv (deriv (deriv (sphW d))) x) x := by
    have h2x : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    exact h2x.mul hdw''
  have hrhs : HasDerivAt (fun t => 1 - ((d : ℝ) + 2 * sphW d t) * deriv (sphW d) t)
      (-(2 * deriv (sphW d) x * deriv (sphW d) x +
        ((d : ℝ) + 2 * sphW d x) * deriv (deriv (sphW d)) x)) x := by
    have ha : HasDerivAt (fun t => (d : ℝ) + 2 * sphW d t) (2 * deriv (sphW d) x) x := by
      have h := (hasDerivAt_const x (d : ℝ)).add (hdw.const_mul 2)
      convert h using 1; ring
    have hb := (hasDerivAt_const x (1 : ℝ)).sub (ha.mul hdw')
    convert hb using 1; ring
  have hev : (fun t => 2 * t * deriv (deriv (sphW d)) t) =ᶠ[𝓝 x]
      (fun t => 1 - ((d : ℝ) + 2 * sphW d t) * deriv (sphW d) t) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun t ht => sphW_riccati_deriv1_of_posF1 hd ht
  have heq := (hlhs.congr_of_eventuallyEq hev.symm).unique hrhs
  linarith

lemma deriv_sphW_zero {d : ℕ} (hd : 1 ≤ d) : deriv (sphW d) 0 = 1 / (d : ℝ) := by
  have h := sphW_riccati_deriv1_of_posF1 hd (sphF1_pos hd le_rfl)
  rw [sphW_zero] at h
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  field_simp [hd_pos.ne']
  linarith

lemma deriv2_sphW_zero {d : ℕ} (hd : 1 ≤ d) :
    deriv (deriv (sphW d)) 0 = -2 / ((d : ℝ) ^ 2 * ((d : ℝ) + 2)) := by
  have h := sphW_riccati_deriv2_of_posF1 hd (sphF1_pos hd le_rfl)
  rw [sphW_zero, deriv_sphW_zero hd] at h
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  field_simp [hd_pos.ne', hd2_pos.ne'] at h ⊢
  linarith

/-- Barrier positivity lemma: if `g` is differentiable on `[0, ∞)` with `g(0) > 0` and
`g'(x) > 0` whenever `x > 0` and `g(x) = 0`, then `g(x) > 0` for all `x ≥ 0`. -/
lemma pos_of_first_zero_deriv_pos {g : ℝ → ℝ}
    (hdiff : ∀ x ≥ 0, DifferentiableAt ℝ g x)
    (h0 : 0 < g 0)
    (hcross : ∀ x > 0, g x = 0 → 0 < deriv g x) :
    ∀ x ≥ 0, 0 < g x := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨x₁, hx₁_nn, hgx₁⟩
  let S : Set ℝ := { x : ℝ | 0 ≤ x ∧ g x ≤ 0 }
  have hSne : S.Nonempty := ⟨x₁, hx₁_nn, hgx₁⟩
  have hSbdd : BddBelow S := ⟨0, fun _ h => h.1⟩
  let x₀ : ℝ := sInf S
  have hx₀_nn : 0 ≤ x₀ := le_csInf hSne fun _ h => h.1
  have hcont : ContinuousOn g (Ici 0) := fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
  have hSclosed : IsClosed S := by
    have hcl : closure S ⊆ S := by
      intro y hy
      have hy0 : 0 ≤ y := isClosed_Ici.closure_subset (closure_mono (fun _ h => h.1) hy)
      refine ⟨hy0, ?_⟩
      have hcont_y : ContinuousAt g y := (hdiff y hy0).continuousAt
      by_contra hpos
      push Not at hpos
      have hnhds : { t | 0 < g t } ∈ 𝓝 y := hcont_y.preimage_mem_nhds (Ioi_mem_nhds hpos)
      rcases mem_closure_iff_nhds.mp hy _ hnhds with ⟨z, hz1, hz2⟩
      exact not_lt_of_ge hz2.2 hz1
    exact closure_subset_iff_isClosed.mp hcl
  have hx₀_mem : x₀ ∈ S := hSclosed.csInf_mem hSne hSbdd
  have hx₀_pos : 0 < x₀ := lt_of_le_of_ne hx₀_nn fun h => by
    rw [← h] at hx₀_mem; linarith [hx₀_mem.2]
  have hpos_left : ∀ x ∈ Ico 0 x₀, 0 < g x := by
    intro x hx
    by_contra hle
    push Not at hle
    exact not_lt_of_ge (csInf_le hSbdd ⟨hx.1, hle⟩) hx.2
  have hgx₀ : g x₀ = 0 := by
    refine le_antisymm hx₀_mem.2 ?_
    by_contra hneg
    push Not at hneg
    have hnhds : { t | g t < 0 } ∈ 𝓝 x₀ :=
      (hdiff x₀ hx₀_nn).continuousAt.preimage_mem_nhds (Iio_mem_nhds hneg)
    rcases Metric.mem_nhds_iff.mp hnhds with ⟨ε, hε, hball⟩
    let y : ℝ := max (x₀ / 2) (x₀ - ε / 2)
    have hy0 : 0 ≤ y := le_trans (by linarith) (le_max_left _ _)
    have hylt : y < x₀ := max_lt (by linarith) (by linarith)
    have hydist : dist y x₀ < ε := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hylt)]
      linarith [le_max_right (x₀ / 2) (x₀ - ε / 2)]
    have hgy_neg : g y < 0 := hball (Metric.mem_ball.mpr hydist)
    linarith [hpos_left y ⟨hy0, hylt⟩]
  have hderiv_pos : 0 < deriv g x₀ := hcross x₀ hx₀_pos hgx₀
  have hhd := (hdiff x₀ hx₀_nn).hasDerivAt
  have hslope : Tendsto (slope g x₀) (𝓝[≠] x₀) (𝓝 (deriv g x₀)) :=
    hasDerivAt_iff_tendsto_slope.mp hhd
  have hlt_nhds : Ioi (0 : ℝ) ∈ 𝓝 (deriv g x₀) := Ioi_mem_nhds hderiv_pos
  have hev : ∀ᶠ x in 𝓝[≠] x₀, 0 < slope g x₀ x := hslope hlt_nhds
  rw [eventually_nhdsWithin_iff] at hev
  rcases Metric.mem_nhds_iff.mp hev with ⟨ε, hε, hball⟩
  let y : ℝ := max (x₀ / 2) (x₀ - ε / 2)
  have hy0 : 0 ≤ y := le_trans (by linarith) (le_max_left _ _)
  have hylt : y < x₀ := max_lt (by linarith) (by linarith)
  have hydist : dist y x₀ < ε := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hylt)]
    linarith [le_max_right (x₀ / 2) (x₀ - ε / 2)]
  have hsp : 0 < slope g x₀ y := hball hydist hylt.ne
  rw [slope_def_field, hgx₀, sub_zero] at hsp
  have hgy : 0 < g y := hpos_left y ⟨hy0, hylt⟩
  have hden : y - x₀ < 0 := sub_neg.mpr hylt
  exact not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos hgy.le hden.le) hsp

/-- Lemma 1.1(3a): `w'(x) > 0` for all `x ≥ 0`. -/
theorem deriv_sphW_pos {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    0 < deriv (sphW d) x := by
  have hU := isOpen_posF1 hd
  have hW' : ContDiffOn ℝ ⊤ (deriv (sphW d)) { t | 0 < sphF1 d t } :=
    (contDiffOn_sphW_posF1 hd).deriv_of_isOpen hU le_top
  refine pos_of_first_zero_deriv_pos
    (fun t ht => (hW'.contDiffAt (hU.mem_nhds (sphF1_pos hd ht))).differentiableAt (by simp))
    (by rw [deriv_sphW_zero hd]; positivity)
    (fun t ht hzero => ?_) x hx
  have h := sphW_riccati_deriv1_of_posF1 hd (sphF1_pos hd ht.le)
  rw [hzero, mul_zero, sub_zero] at h
  nlinarith

/-- Lemma 1.1(3b): `w''(x) < 0` for all `x ≥ 0`. -/
theorem deriv2_sphW_neg {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    deriv (deriv (sphW d)) x < 0 := by
  have hU := isOpen_posF1 hd
  have hW'' : ContDiffOn ℝ ⊤ (deriv (deriv (sphW d))) { t | 0 < sphF1 d t } :=
    ((contDiffOn_sphW_posF1 hd).deriv_of_isOpen hU le_top).deriv_of_isOpen hU le_top
  have hpos : 0 < -deriv (deriv (sphW d)) x := by
    refine pos_of_first_zero_deriv_pos (g := fun u => -deriv (deriv (sphW d)) u)
      (fun t ht =>
        ((hW''.contDiffAt (hU.mem_nhds (sphF1_pos hd ht))).differentiableAt (by simp)).neg)
      (by rw [deriv2_sphW_zero hd, neg_div, neg_neg]; positivity)
      (fun t ht hzero => ?_) x hx
    have hz : deriv (deriv (sphW d)) t = 0 := by linarith
    have h := sphW_riccati_deriv2_of_posF1 hd (sphF1_pos hd ht.le)
    rw [hz, mul_zero, add_zero] at h
    have hw'_pos : 0 < deriv (sphW d) t := deriv_sphW_pos hd ht.le
    have hw'''_neg : deriv (deriv (deriv (sphW d))) t < 0 := by nlinarith [sq_pos_of_pos hw'_pos]
    have hdn : deriv (fun u => -deriv (deriv (sphW d)) u) t = -deriv (deriv (deriv (sphW d))) t :=
      (((hW''.contDiffAt (hU.mem_nhds (sphF1_pos hd ht.le))).differentiableAt
        (by simp)).hasDerivAt.neg).deriv
    rw [hdn]; linarith
  linarith

/-! ### Smoothness Helpers: Parametric Interval Integral and Linear Equivalences -/

/-- Exact 1D scaling continuous linear equivalence `v ↦ q * v` (`q ≠ 0`). -/
noncomputable def scaleCLE (q : ℝ) (hq : q ≠ 0) : ℝ ≃L[ℝ] ℝ where
  toFun v := q * v
  invFun w := w / q
  map_add' u v := by ring
  map_smul' c v := by simp; ring
  left_inv v := by field_simp [hq]
  right_inv w := by field_simp [hq]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Exact 2D lower-triangular continuous linear equivalence `(da, dR) ↦ (da, p * da + q * dR)`. -/
noncomputable def lowerTriCLE (p q : ℝ) (hq : q ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun v := (v.1, p * v.1 + q * v.2)
  invFun w := (w.1, (w.2 - p * w.1) / q)
  map_add' u v := by
    ext
    · rfl
    · dsimp; ring
  map_smul' c v := by
    ext
    · rfl
    · dsimp; ring
  left_inv v := by
    ext
    · rfl
    · dsimp; field_simp [hq]; ring
  right_inv w := by
    ext
    · rfl
    · dsimp; field_simp [hq]; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- First partial derivative `∂₁ F (a, y)` of a function `F : ℝ × ℝ → ℝ`. -/
noncomputable def partial1 (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ F p (1, 0)

/-- Second partial derivative `∂₂ F (a, y)` of a function `F : ℝ × ℝ → ℝ`. -/
noncomputable def partial2 (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ F p (0, 1)

lemma hasDerivAt_fst_of_hasFDerivAt {F : ℝ × ℝ → ℝ} {L : (ℝ × ℝ) →L[ℝ] ℝ} {a y : ℝ}
    (h : HasFDerivAt F L (a, y)) :
    HasDerivAt (fun t => F (t, y)) (L (1, 0)) a := by
  have hg : HasDerivAt (fun t : ℝ => (t, y)) (1, 0) a :=
    (hasDerivAt_id a).prodMk (hasDerivAt_const a y)
  exact h.comp_hasDerivAt a hg

lemma hasDerivAt_snd_of_hasFDerivAt {F : ℝ × ℝ → ℝ} {L : (ℝ × ℝ) →L[ℝ] ℝ} {a y : ℝ}
    (h : HasFDerivAt F L (a, y)) :
    HasDerivAt (fun t => F (a, t)) (L (0, 1)) y := by
  have hg : HasDerivAt (fun t : ℝ => (a, t)) (0, 1) y :=
    (hasDerivAt_const y a).prodMk (hasDerivAt_id y)
  exact h.comp_hasDerivAt y hg

lemma partial1_eq_deriv {F : ℝ × ℝ → ℝ} {a y : ℝ} (h : DifferentiableAt ℝ F (a, y)) :
    partial1 F (a, y) = deriv (fun t => F (t, y)) a :=
  (hasDerivAt_fst_of_hasFDerivAt h.hasFDerivAt).deriv.symm

lemma partial2_eq_deriv {F : ℝ × ℝ → ℝ} {a y : ℝ} (h : DifferentiableAt ℝ F (a, y)) :
    partial2 F (a, y) = deriv (fun t => F (a, t)) y :=
  (hasDerivAt_snd_of_hasFDerivAt h.hasFDerivAt).deriv.symm

lemma contDiffAt_partial1 {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {n : ℕ∞ω}
    (h : ContDiffAt ℝ (n + 1) F p) : ContDiffAt ℝ n (partial1 F) p :=
  (h.fderiv_right_succ).clm_apply contDiffAt_const

lemma contDiffAt_partial2 {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {n : ℕ∞ω}
    (h : ContDiffAt ℝ (n + 1) F p) : ContDiffAt ℝ n (partial2 F) p :=
  (h.fderiv_right_succ).clm_apply contDiffAt_const

lemma contDiffAt_partial1_infty {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h : ContDiffAt ℝ (∞ : ℕ∞ω) F p) : ContDiffAt ℝ (∞ : ℕ∞ω) (partial1 F) p :=
  contDiffAt_partial1 (n := (∞ : ℕ∞ω)) (by simpa using h)

lemma contDiffAt_partial2_infty {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h : ContDiffAt ℝ (∞ : ℕ∞ω) F p) : ContDiffAt ℝ (∞ : ℕ∞ω) (partial2 F) p :=
  contDiffAt_partial2 (n := (∞ : ℕ∞ω)) (by simpa using h)

/-- Clairaut symmetry of mixed partial derivatives for `C^∞` functions on `ℝ × ℝ`. -/
lemma partial1_partial2_eq_partial2_partial1 {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h : ContDiffAt ℝ (∞ : ℕ∞ω) F p) :
    partial1 (partial2 F) p = partial2 (partial1 F) p := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (h.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h1 : HasFDerivAt (fun q => (ContinuousLinearMap.apply ℝ ℝ (0, 1)) (fderiv ℝ F q))
      ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).comp (fderiv ℝ (fderiv ℝ F) p)) p :=
    (ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp p hf1.hasFDerivAt
  have h2 : HasFDerivAt (fun q => (ContinuousLinearMap.apply ℝ ℝ (1, 0)) (fderiv ℝ F q))
      ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).comp (fderiv ℝ (fderiv ℝ F) p)) p :=
    (ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp p hf1.hasFDerivAt
  change fderiv ℝ (fun q => (ContinuousLinearMap.apply ℝ ℝ (0, 1)) (fderiv ℝ F q)) p (1, 0) =
    fderiv ℝ (fun q => (ContinuousLinearMap.apply ℝ ℝ (1, 0)) (fderiv ℝ F q)) p (0, 1)
  rw [h1.fderiv, h2.fderiv]
  exact h.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)

/-- Full Fréchet derivative of `p = (a, R) ↦ ∫ r in 0..R, K (a, r)` for smooth `K : ℝ × ℝ → ℝ`. -/
lemma hasFDerivAt_parametric_intervalIntegral {K : ℝ × ℝ → ℝ} (hK : ContDiff ℝ 1 K)
    (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => ∫ r in (0 : ℝ)..q.2, K (q.1, r))
      ((∫ r in (0 : ℝ)..p.2, partial1 K (p.1, r)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        K p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  rcases p with ⟨a, R⟩
  -- Derivative of a' ↦ ∫ r in 0..R, K(a', r) at a
  have hK1_cont : Continuous (partial1 K) := by
    have hfd : Continuous (fderiv ℝ K) := hK.continuous_fderiv one_ne_zero
    exact hfd.clm_apply continuous_const
  have hbox_comp : IsCompact (Icc (a - 1) (a + 1) ×ˢ uIcc (0 : ℝ) R) :=
    isCompact_Icc.prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hbox_comp.exists_bound_of_continuousOn (hK1_cont.continuousOn)
  have hda : HasDerivAt (fun x => ∫ r in (0 : ℝ)..R, K (x, r))
      (∫ r in (0 : ℝ)..R, partial1 K (a, r)) a := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x r => K (x, r)) (F' := fun x r => partial1 K (x, r))
      (bound := fun _ => M) (s := Icc (a - 1) (a + 1))
      (Icc_mem_nhds (by linarith) (by linarith))
      (Eventually.of_forall fun x => (hK.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hK.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      (hK1_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun r hr x hx => hM (x, r) ⟨hx, uIoc_subset_uIcc hr⟩)
      (continuous_const.intervalIntegrable _ _)
      (ae_of_all _ fun r _ x _ =>
        hasDerivAt_fst_of_hasFDerivAt ((hK.differentiable one_ne_zero).differentiableAt.hasFDerivAt))).2
  -- Show HasFDerivAt directly from the definition (o(‖q - (a, R)‖))
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  -- Term 1 from hda
  have hda_o := (hasDerivAt_iff_isLittleO_nhds_zero.mp hda)
  have h1_ev : ∀ᶠ h : ℝ in 𝓝 0,
      ‖(∫ r in (0 : ℝ)..R, K (a + h, r)) - (∫ r in (0 : ℝ)..R, K (a, r)) -
        (∫ r in (0 : ℝ)..R, partial1 K (a, r)) * h‖ ≤ (ε / 2) * ‖h‖ := by
    simpa [mul_comm] using (Asymptotics.isLittleO_iff.mp hda_o hε2)
  rcases Metric.mem_nhds_iff.mp h1_ev with ⟨δ₁, hδ₁, hball₁⟩
  -- Term 2 from continuity of K at (a, R)
  have hK_cont_at : ContinuousAt K (a, R) := hK.continuous.continuousAt
  rcases Metric.continuousAt_iff.mp hK_cont_at (ε / 2) hε2 with ⟨δ₂, hδ₂, hball₂⟩
  refine Metric.mem_nhds_iff.mpr ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hv => ?_⟩
  rcases v with ⟨da, dR⟩
  have hnorm_v : ‖(da, dR)‖ < min δ₁ δ₂ := by simpa [dist_eq_norm] using hv
  have hda_lt : ‖da‖ < δ₁ := lt_of_le_of_lt (norm_fst_le (da, dR)) (lt_of_lt_of_le hnorm_v (min_le_left _ _))
  have hd_lt2 : max ‖da‖ ‖dR‖ < δ₂ := by
    have : ‖(da, dR)‖ = max ‖da‖ ‖dR‖ := rfl
    rw [← this]
    exact lt_of_lt_of_le hnorm_v (min_le_right _ _)
  have hsplit : (∫ r in (0 : ℝ)..(R + dR), K (a + da, r)) - (∫ r in (0 : ℝ)..R, K (a, r)) =
      ((∫ r in (0 : ℝ)..R, K (a + da, r)) - (∫ r in (0 : ℝ)..R, K (a, r))) +
      (∫ r in R..(R + dR), K (a + da, r)) := by
    have hci : ∀ x y : ℝ, IntervalIntegrable (fun r => K (a + da, r)) volume x y := fun x y =>
      (hK.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable x y
    rw [← intervalIntegral.integral_add_adjacent_intervals (hci 0 R) (hci R (R + dR))]
    ring
  have hlin : ((∫ r in (0 : ℝ)..R, partial1 K (a, r)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      K (a, R) • ContinuousLinearMap.snd ℝ ℝ ℝ) (da, dR) =
      (∫ r in (0 : ℝ)..R, partial1 K (a, r)) * da + K (a, R) * dR := by
    simp [mul_comm]
  have hterm1 : ‖(∫ r in (0 : ℝ)..R, K (a + da, r)) - (∫ r in (0 : ℝ)..R, K (a, r)) -
      (∫ r in (0 : ℝ)..R, partial1 K (a, r)) * da‖ ≤ (ε / 2) * ‖(da, dR)‖ := by
    have hb := hball₁ (by simpa [dist_eq_norm] using hda_lt)
    exact le_trans hb (mul_le_mul_of_nonneg_left (norm_fst_le (da, dR)) hε2.le)
  have hterm2 : ‖(∫ r in R..(R + dR), K (a + da, r)) - K (a, R) * dR‖ ≤ (ε / 2) * ‖(da, dR)‖ := by
    have hconst : K (a, R) * dR = ∫ _r in R..(R + dR), K (a, R) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hc1 : IntervalIntegrable (fun r => K (a + da, r)) volume R (R + dR) :=
      (hK.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable R (R + dR)
    rw [hconst, ← intervalIntegral.integral_sub hc1 (continuous_const.intervalIntegrable _ _)]
    have hbound_r : ∀ r ∈ uIoc R (R + dR), ‖K (a + da, r) - K (a, R)‖ ≤ ε / 2 := by
      intro r hr
      have hr_uIcc := uIoc_subset_uIcc hr
      have hr_dist : ‖r - R‖ ≤ ‖dR‖ := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        rcases le_total R (R + dR) with hle | hle
        · rw [uIcc_of_le hle] at hr_uIcc
          rw [abs_of_nonneg (sub_nonneg.mpr hr_uIcc.1), abs_of_nonneg (by linarith)]
          linarith [hr_uIcc.2]
        · rw [uIcc_of_ge hle] at hr_uIcc
          rw [abs_of_nonpos (sub_nonpos.mpr hr_uIcc.2), abs_of_nonpos (by linarith)]
          linarith [hr_uIcc.1]
      have hpair_dist : dist (a + da, r) (a, R) < δ₂ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
        exact max_lt (lt_of_le_of_lt (le_max_left _ _) hd_lt2)
          (lt_of_le_of_lt hr_dist (lt_of_le_of_lt (le_max_right _ _) hd_lt2))
      exact (le_of_lt (by simpa [Real.dist_eq, Real.norm_eq_abs] using hball₂ hpair_dist))
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const hbound_r
    have hsub_eq : |(R + dR) - R| = ‖dR‖ := by simp [Real.norm_eq_abs]
    rw [hsub_eq] at hnorm_int
    exact le_trans hnorm_int (mul_le_mul_of_nonneg_left (norm_snd_le (da, dR)) hε2.le)
  change ‖(∫ r in (0 : ℝ)..(R + dR), K (a + da, r)) - (∫ r in (0 : ℝ)..R, K (a, r)) -
      ((∫ r in (0 : ℝ)..R, partial1 K (a, r)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        K (a, R) • ContinuousLinearMap.snd ℝ ℝ ℝ) (da, dR)‖ ≤ ε * ‖(da, dR)‖
  rw [hsplit, hlin]
  have hrew : ((∫ r in (0 : ℝ)..R, K (a + da, r)) - (∫ r in (0 : ℝ)..R, K (a, r)) +
        ∫ r in R..(R + dR), K (a + da, r)) -
      ((∫ r in (0 : ℝ)..R, partial1 K (a, r)) * da + K (a, R) * dR) =
      ((∫ r in (0 : ℝ)..R, K (a + da, r)) - (∫ r in (0 : ℝ)..R, K (a, r)) -
        (∫ r in (0 : ℝ)..R, partial1 K (a, r)) * da) +
      ((∫ r in R..(R + dR), K (a + da, r)) - K (a, R) * dR) := by ring
  rw [hrew]
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ (ε / 2) * ‖(da, dR)‖ + (ε / 2) * ‖(da, dR)‖ := add_le_add hterm1 hterm2
    _ = ε * ‖(da, dR)‖ := by ring

/-- `C^∞` smoothness of `p = (a, R) ↦ ∫ r in 0..R, K (a, r)` for every `C^∞` kernel `K`. -/
lemma contDiff_parametric_intervalIntegral_nat :
    ∀ (n : ℕ) (K : ℝ × ℝ → ℝ), ContDiff ℝ (∞ : ℕ∞ω) K →
      ContDiff ℝ n (fun p : ℝ × ℝ => ∫ r in (0 : ℝ)..p.2, K (p.1, r))
  | 0, K, hK => by
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun p =>
      (hasFDerivAt_parametric_intervalIntegral (hK.of_le (by simp)) p).continuousAt
  | n + 1, K, hK => by
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun p => (hasFDerivAt_parametric_intervalIntegral (hK.of_le (by simp)) p).differentiableAt,
      by simp, ?_⟩
    have hfd_eq : fderiv ℝ (fun p : ℝ × ℝ => ∫ r in (0 : ℝ)..p.2, K (p.1, r)) =
        fun p => (∫ r in (0 : ℝ)..p.2, partial1 K (p.1, r)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          K p • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      funext fun p => (hasFDerivAt_parametric_intervalIntegral (hK.of_le (by simp)) p).fderiv
    rw [hfd_eq]
    have hK1 : ContDiff ℝ (∞ : ℕ∞ω) (partial1 K) := by
      unfold partial1
      exact (contDiff_infty_iff_fderiv.mp hK).2.clm_apply contDiff_const
    have hpart1 := contDiff_parametric_intervalIntegral_nat n (partial1 K) hK1
    exact (hpart1.smul contDiff_const).add ((hK.of_le (by simp)).smul contDiff_const)

theorem contDiff_parametric_intervalIntegral {K : ℝ × ℝ → ℝ} (hK : ContDiff ℝ (∞ : ℕ∞ω) K) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun p : ℝ × ℝ => ∫ r in (0 : ℝ)..p.2, K (p.1, r)) :=
  contDiff_infty.mpr fun n => contDiff_parametric_intervalIntegral_nat n K hK

/-! ### Lemma 1.2: Smoothness, Bijectivity, Exact Flow, and Transfer Map Concavity -/

/-- Radial prefactor `2 / (2^(d/2) Γ(d/2))`. -/
noncomputable def radialPrefactor (d : ℕ) : ℝ :=
  2 / (2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2))

lemma radialPrefactor_pos {d : ℕ} (hd : 1 ≤ d) : 0 < radialPrefactor d := by
  unfold radialPrefactor
  have hG : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Smooth kernel `K_d(a, r) = C_d · r^{d-1} e^{-(r² + a²)/2} M_d(a r)` in Equation (1.6). -/
noncomputable def radialKernel (d : ℕ) (p : ℝ × ℝ) : ℝ :=
  radialPrefactor d * (p.2 ^ (d - 1) * Real.exp (-(p.2 ^ 2 + p.1 ^ 2) / 2) * sphMGF d (p.1 * p.2))

/-- Smooth extension of `stdBallMass d a R` to all `(a, R) ∈ ℝ × ℝ` via Equation (1.6). -/
noncomputable def stdBallMassSmooth (d : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..p.2, radialKernel d (p.1, r)

lemma stdBallMass_eq_smooth {d : ℕ} (hd : 1 ≤ d) (a : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    stdBallMass d a R = stdBallMassSmooth d (a, R) := by
  rw [stdBallMass_eq_integral hd a hR]
  unfold stdBallMassSmooth radialKernel radialPrefactor
  rw [intervalIntegral.integral_const_mul]

lemma contDiff_radialKernel {d : ℕ} (hd : 1 ≤ d) : ContDiff ℝ ⊤ (radialKernel d) := by
  unfold radialKernel
  refine contDiff_const.mul (((contDiff_snd.pow (d - 1)).mul ?_).mul ?_)
  · exact Real.contDiff_exp.comp ((((contDiff_snd.pow 2).add (contDiff_fst.pow 2)).neg).div_const 2)
  · exact (contDiff_sphMGF hd).comp (contDiff_fst.mul contDiff_snd)

lemma contDiff_stdBallMassSmooth {d : ℕ} (hd : 1 ≤ d) :
    ContDiff ℝ (∞ : ℕ∞ω) (stdBallMassSmooth d) :=
  contDiff_parametric_intervalIntegral ((contDiff_radialKernel hd).of_le (by simp))

lemma stdBallMass_zero {d : ℕ} (hd : 1 ≤ d) (a : ℝ) : stdBallMass d a 0 = 0 := by
  rw [stdBallMass_eq_smooth hd a le_rfl]
  simp [stdBallMassSmooth]

lemma hasDerivAt_stdBallMassSmooth_R {d : ℕ} (hd : 1 ≤ d) (a R : ℝ) :
    HasDerivAt (fun r => stdBallMassSmooth d (a, r)) (radialKernel d (a, R)) R := by
  have h := hasFDerivAt_parametric_intervalIntegral
    ((contDiff_radialKernel hd).of_le (by simp)) (a, R)
  have h2 := hasDerivAt_snd_of_hasFDerivAt h
  simpa [stdBallMassSmooth] using h2

lemma hasDerivAt_stdBallMass_R {d : ℕ} (hd : 1 ≤ d) (a : ℝ) {R : ℝ} (hR : 0 < R) :
    HasDerivAt (stdBallMass d a) (radialKernel d (a, R)) R := by
  have hev : stdBallMass d a =ᶠ[𝓝 R] fun r => stdBallMassSmooth d (a, r) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hR) fun r hr => stdBallMass_eq_smooth hd a hr.le
  exact (hasDerivAt_stdBallMassSmooth_R hd a R).congr_of_eventuallyEq hev

lemma radialKernel_pos {d : ℕ} (hd : 1 ≤ d) (a : ℝ) {R : ℝ} (hR : 0 < R) :
    0 < radialKernel d (a, R) := by
  unfold radialKernel
  have h1 : 0 < radialPrefactor d := radialPrefactor_pos hd
  have h2 : 0 < sphMGF d (a * R) := sphMGF_pos hd (a * R)
  positivity

/-- Exact `a`-derivative of `stdBallMassSmooth`:
`∂_a u_d(a, R) = -C_d R^{d-1} e^{-(R² + a²)/2} M_d'(a R)`. -/
lemma hasDerivAt_stdBallMassSmooth_a {d : ℕ} (hd : 1 ≤ d) (a : ℝ) {R : ℝ} (_hR : 0 ≤ R) :
    HasDerivAt (fun x => stdBallMassSmooth d (x, R))
      (-(radialPrefactor d * (R ^ (d - 1) * Real.exp (-(R ^ 2 + a ^ 2) / 2) *
        deriv (sphMGF d) (a * R)))) a := by
  have h := hasFDerivAt_parametric_intervalIntegral
    ((contDiff_radialKernel hd).of_le (by simp)) (a, R)
  have h1 := hasDerivAt_fst_of_hasFDerivAt h
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_one, mul_zero, add_zero] at h1
  -- Evaluate ∫ r in 0..R, partial1 (radialKernel d) (a, r) via the exact antiderivative
  -- G(r) = -C_d e^{-a²/2} r^{d-1} e^{-r²/2} M_d'(a r)
  let G : ℝ → ℝ := fun r =>
    -(radialPrefactor d * (r ^ (d - 1) * Real.exp (-(r ^ 2 + a ^ 2) / 2) *
      deriv (sphMGF d) (a * r)))
  have hpart1_eq : ∀ r : ℝ, partial1 (radialKernel d) (a, r) =
      radialPrefactor d * (r ^ (d - 1) * Real.exp (-(r ^ 2 + a ^ 2) / 2) *
        (r * deriv (sphMGF d) (a * r) - a * sphMGF d (a * r))) := by
    intro r
    rw [partial1_eq_deriv ((contDiff_radialKernel hd).differentiable (by simp)).differentiableAt]
    have hexp_d : HasDerivAt (fun x => Real.exp (-(r ^ 2 + x ^ 2) / 2))
        (Real.exp (-(r ^ 2 + a ^ 2) / 2) * (-a)) a := by
      have h_in : HasDerivAt (fun x : ℝ => -(r ^ 2 + x ^ 2) / 2) (-a) a := by
        have h := (((hasDerivAt_const a (r ^ 2)).add (hasDerivAt_pow 2 a)).neg).div_const 2
        convert h using 1; ring
      exact h_in.exp
    have hmgf_d : HasDerivAt (fun x => sphMGF d (x * r))
        (deriv (sphMGF d) (a * r) * r) a := by
      have h_in : HasDerivAt (fun x : ℝ => x * r) r a := by
        simpa using (hasDerivAt_id a).mul_const r
      exact ((((contDiff_sphMGF hd).differentiable (by simp)).differentiableAt).hasDerivAt).comp a h_in
    have htot : HasDerivAt (fun x => radialKernel d (x, r))
        (radialPrefactor d * ((r ^ (d - 1) * (Real.exp (-(r ^ 2 + a ^ 2) / 2) * (-a))) * sphMGF d (a * r) +
          (r ^ (d - 1) * Real.exp (-(r ^ 2 + a ^ 2) / 2)) * (deriv (sphMGF d) (a * r) * r))) a := by
      unfold radialKernel
      exact ((hexp_d.const_mul (r ^ (d - 1))).mul hmgf_d).const_mul (radialPrefactor d)
    rw [htot.deriv]; ring
  have hG_deriv : ∀ r : ℝ, HasDerivAt G (partial1 (radialKernel d) (a, r)) r := by
    intro r
    rw [hpart1_eq r]
    have hpow_d : HasDerivAt (fun t : ℝ => t ^ (d - 1)) (((d - 1 : ℕ) : ℝ) * r ^ (d - 2)) r := by
      simpa [Nat.sub_sub] using hasDerivAt_pow (d - 1) r
    have hexp_d : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2 + a ^ 2) / 2))
        (Real.exp (-(r ^ 2 + a ^ 2) / 2) * (-r)) r := by
      have h_in : HasDerivAt (fun t : ℝ => -(t ^ 2 + a ^ 2) / 2) (-r) r := by
        have h := (((hasDerivAt_pow 2 r).add (hasDerivAt_const r (a ^ 2))).neg).div_const 2
        convert h using 1; ring
      exact h_in.exp
    have hmgf'_diff : Differentiable ℝ (deriv (sphMGF d)) :=
      (((contDiff_sphMGF hd).of_le (by simp : (2 : ℕ∞ω) ≤ ⊤)).deriv' (n := 1)).differentiable one_ne_zero
    have hmgf'_d : HasDerivAt (fun t => deriv (sphMGF d) (a * t))
        (deriv (deriv (sphMGF d)) (a * r) * a) r := by
      have h_in : HasDerivAt (fun t : ℝ => a * t) a r := by
        simpa using (hasDerivAt_id r).const_mul a
      exact (hmgf'_diff.differentiableAt.hasDerivAt).comp r h_in
    have hprod := ((hpow_d.mul hexp_d).mul hmgf'_d).const_mul (radialPrefactor d) |>.neg
    convert hprod using 1
    simp only [Pi.mul_apply]
    have hode := sphMGF_ode_all hd (a * r)
    have hmd' : deriv (sphMGF d) (a * r) = (a * r) * sphF2 d ((a * r) ^ 2) :=
      deriv_sphMGF hd (a * r)
    cases d with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        -- d = 1: r^(d-1) = 1, (d-1) = 0, M_1'' = M_1
        simp only [Nat.cast_one, Nat.sub_self, pow_zero, Nat.cast_zero, zero_mul, zero_add,
          sub_self] at hode ⊢
        rw [add_zero] at hode
        rw [← hode]
        ring
      | succ k =>
        -- d = k + 2 ≥ 2: r^(d-2) * (a*r) = a * r^(d-1)
        have hpow_step : r ^ (k + 1) = r ^ k * r := pow_succ r k
        have hd_cast : (((k + 2 : ℕ) - 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) - 1 := by
          push_cast; ring
        have hstep : (((k + 2 : ℕ) - 1 : ℕ) : ℝ) * r ^ ((k + 2) - 2) * deriv (sphMGF (k + 2)) (a * r) =
            r ^ ((k + 2) - 1) * (a * ((((k + 2 : ℕ) : ℝ) - 1) * sphF2 (k + 2) ((a * r) ^ 2))) := by
          rw [hd_cast, hmd']
          change (((k + 2 : ℕ) : ℝ) - 1) * r ^ k * (a * r * sphF2 (k + 2) ((a * r) ^ 2)) =
            r ^ (k + 1) * (a * ((((k + 2 : ℕ) : ℝ) - 1) * sphF2 (k + 2) ((a * r) ^ 2)))
          rw [hpow_step]; ring
        have h1' : - (radialPrefactor (k + 2) *
            (((((k + 2 : ℕ) - 1 : ℕ) : ℝ) * r ^ ((k + 2) - 2) * Real.exp (-(r ^ 2 + a ^ 2) / 2) +
                r ^ ((k + 2) - 1) * (Real.exp (-(r ^ 2 + a ^ 2) / 2) * -r)) *
              deriv (sphMGF (k + 2)) (a * r) +
              r ^ ((k + 2) - 1) * Real.exp (-(r ^ 2 + a ^ 2) / 2) *
                (deriv (deriv (sphMGF (k + 2))) (a * r) * a))) =
            radialPrefactor (k + 2) * (Real.exp (-(r ^ 2 + a ^ 2) / 2) *
              (r ^ ((k + 2) - 1) * r * deriv (sphMGF (k + 2)) (a * r) -
                ((((k + 2 : ℕ) - 1 : ℕ) : ℝ) * r ^ ((k + 2) - 2) * deriv (sphMGF (k + 2)) (a * r) +
                  r ^ ((k + 2) - 1) * (a * deriv (deriv (sphMGF (k + 2))) (a * r))))) := by ring
        rw [h1', hstep]
        have hode' : a * ((((k + 2 : ℕ) : ℝ) - 1) * sphF2 (k + 2) ((a * r) ^ 2)) +
            a * deriv (deriv (sphMGF (k + 2))) (a * r) = a * sphMGF (k + 2) (a * r) := by
          have h2 : deriv (deriv (sphMGF (k + 2))) (a * r) +
              (((k + 2 : ℕ) : ℝ) - 1) * sphF2 (k + 2) ((a * r) ^ 2) =
              sphMGF (k + 2) (a * r) := hode
          linear_combination a * h2
        calc radialPrefactor (k + 2) * (r ^ ((k + 2) - 1) * Real.exp (-(r ^ 2 + a ^ 2) / 2) *
              (r * deriv (sphMGF (k + 2)) (a * r) - a * sphMGF (k + 2) (a * r)))
            = radialPrefactor (k + 2) * (Real.exp (-(r ^ 2 + a ^ 2) / 2) *
              (r ^ ((k + 2) - 1) * r * deriv (sphMGF (k + 2)) (a * r) -
                r ^ ((k + 2) - 1) * (a * sphMGF (k + 2) (a * r)))) := by ring
          _ = _ := by rw [← hode']; ring
  have hK1_cont : Continuous (fun r => partial1 (radialKernel d) (a, r)) := by
    have hfd : Continuous (fderiv ℝ (radialKernel d)) :=
      ((contDiff_radialKernel hd).of_le (by simp)).continuous_fderiv one_ne_zero
    exact (hfd.clm_apply continuous_const).comp (continuous_const.prodMk continuous_id)
  have hint_eq : ∫ r in (0 : ℝ)..R, partial1 (radialKernel d) (a, r) = G R - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hG_deriv r)
      (hK1_cont.intervalIntegrable 0 R)
  have hG0 : G 0 = 0 := by
    simp only [G, mul_zero, deriv_sphMGF_zero hd, mul_zero, neg_zero]
  rw [hint_eq, hG0, sub_zero] at h1
  exact h1

/-- 1D complex analytic extension of `R ↦ stdBallMass d a R` (proves `ContDiffAt ℝ ⊤`). -/
noncomputable def stdBallMassC (d : ℕ) (a : ℝ) (R : ℂ) : ℂ :=
  (radialPrefactor d : ℂ) * ∫ t in (0 : ℝ)..1,
    R ^ d * (t : ℂ) ^ (d - 1) *
      Complex.exp (-((R * (t : ℂ)) ^ 2 + (a : ℂ) ^ 2) / 2) *
      sphMGFC d ((a : ℂ) * R * (t : ℂ))

lemma contDiff_stdBallMassC {d : ℕ} (hd : 1 ≤ d) (a : ℝ) :
    ContDiff ℂ ⊤ (stdBallMassC d a) := by
  let F : ℂ → ℝ → ℂ := fun R t =>
    R ^ d * (t : ℂ) ^ (d - 1) *
      Complex.exp (-((R * (t : ℂ)) ^ 2 + (a : ℂ) ^ 2) / 2) *
      sphMGFC d ((a : ℂ) * R * (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun R t =>
    ((d : ℂ) * R ^ (d - 1) * (t : ℂ) ^ (d - 1) *
        Complex.exp (-((R * (t : ℂ)) ^ 2 + (a : ℂ) ^ 2) / 2) +
      R ^ d * (t : ℂ) ^ (d - 1) *
        (Complex.exp (-((R * (t : ℂ)) ^ 2 + (a : ℂ) ^ 2) / 2) * (-(R * (t : ℂ) ^ 2)))) *
      sphMGFC d ((a : ℂ) * R * (t : ℂ)) +
    R ^ d * (t : ℂ) ^ (d - 1) *
      Complex.exp (-((R * (t : ℂ)) ^ 2 + (a : ℂ) ^ 2) / 2) *
      (deriv (sphMGFC d) ((a : ℂ) * R * (t : ℂ)) * ((a : ℂ) * (t : ℂ)))
  have hmgf_diff : Differentiable ℂ (sphMGFC d) :=
    (contDiff_sphMGFC hd).differentiable (by simp)
  have hmgf'_cont : Continuous (deriv (sphMGFC d)) :=
    (((contDiff_sphMGFC hd).of_le (by simp : (2 : ℕ∞ω) ≤ ⊤)).deriv' (n := 1)).continuous
  have hF'_cont : Continuous (fun p : ℂ × ℝ => F' p.1 p.2) := by
    dsimp only [F']
    have hc1 : Continuous (fun p : ℂ × ℝ => sphMGFC d ((a : ℂ) * p.1 * (p.2 : ℂ))) :=
      (contDiff_sphMGFC hd).continuous.comp (by fun_prop)
    have hc2 : Continuous (fun p : ℂ × ℝ => deriv (sphMGFC d) ((a : ℂ) * p.1 * (p.2 : ℂ))) :=
      hmgf'_cont.comp (by fun_prop)
    fun_prop
  have hF_deriv : ∀ (t : ℝ) (R : ℂ), HasDerivAt (fun z => F z t) (F' R t) R := by
    intro t R
    have h1 : HasDerivAt (fun z : ℂ => z ^ d * (t : ℂ) ^ (d - 1))
        ((d : ℂ) * R ^ (d - 1) * (t : ℂ) ^ (d - 1)) R :=
      (hasDerivAt_pow d R).mul_const _
    have h2 : HasDerivAt (fun z : ℂ => Complex.exp (-((z * (t : ℂ)) ^ 2 + (a : ℂ) ^ 2) / 2))
        (Complex.exp (-((R * (t : ℂ)) ^ 2 + (a : ℂ) ^ 2) / 2) * (-(R * (t : ℂ) ^ 2))) R := by
      have hin0 := (((((hasDerivAt_id R).mul_const (t : ℂ)).pow 2).add
        (hasDerivAt_const R ((a : ℂ) ^ 2))).neg).div_const 2
      have hin : HasDerivAt (fun z : ℂ => -((z * (t : ℂ)) ^ 2 + (a : ℂ) ^ 2) / 2)
          (-(R * (t : ℂ) ^ 2)) R := hin0.congr_deriv (by simp; ring)
      exact hin.cexp
    have h3 : HasDerivAt (fun z : ℂ => sphMGFC d ((a : ℂ) * z * (t : ℂ)))
        (deriv (sphMGFC d) ((a : ℂ) * R * (t : ℂ)) * ((a : ℂ) * (t : ℂ))) R := by
      have hin0 := ((hasDerivAt_id R).const_mul (a : ℂ)).mul_const (t : ℂ)
      have hin : HasDerivAt (fun z : ℂ => (a : ℂ) * z * (t : ℂ)) ((a : ℂ) * (t : ℂ)) R :=
        hin0.congr_deriv (by ring)
      exact (hmgf_diff.differentiableAt.hasDerivAt).comp R hin
    exact (h1.mul h2).mul h3
  have hdiff_C : Differentiable ℂ (stdBallMassC d a) := by
    intro R₀
    have hcomp : IsCompact (Metric.closedBall R₀ 1 ×ˢ Icc (0 : ℝ) 1) :=
      (isCompact_closedBall R₀ 1).prod isCompact_Icc
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hF'_cont.continuousOn
    have hda := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (bound := fun _ => M) (s := Metric.closedBall R₀ 1)
      (Metric.closedBall_mem_nhds R₀ zero_lt_one)
      (Eventually.of_forall fun R =>
        ((contDiff_sphMGFC hd).continuous.comp (by fun_prop : Continuous fun t : ℝ => (a : ℂ) * R * (t : ℂ))
          |> fun hc => (by fun_prop : Continuous fun t : ℝ => F R t)).aestronglyMeasurable)
      ((by
        have hc : Continuous fun t : ℝ => sphMGFC d ((a : ℂ) * R₀ * (t : ℂ)) :=
          (contDiff_sphMGFC hd).continuous.comp (by fun_prop)
        dsimp only [F]; fun_prop : Continuous fun t : ℝ => F R₀ t).intervalIntegrable 0 1)
      ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (ae_of_all _ fun t ht R hR =>
        hM (R, t) ⟨hR, by simpa [uIcc_of_le zero_le_one] using uIoc_subset_uIcc ht⟩)
      (continuous_const.intervalIntegrable (μ := volume) 0 1)
      (ae_of_all _ fun t _ R _ => hF_deriv t R)).2
    exact (hda.const_mul (radialPrefactor d : ℂ)).differentiableAt
  rw [contDiff_iff_contDiffAt]
  intro R
  exact (Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (Eventually.of_forall fun z => hdiff_C z)).contDiffAt

lemma stdBallMassC_ofReal {d : ℕ} (hd : 1 ≤ d) (a : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (stdBallMassC d a (R : ℂ)).re = stdBallMass d a R := by
  rw [stdBallMass_eq_integral hd a hR]
  unfold stdBallMassC radialPrefactor
  have hcast : ∀ t : ℝ,
      ((R : ℂ) ^ d * (t : ℂ) ^ (d - 1) *
        Complex.exp (-(((R : ℂ) * (t : ℂ)) ^ 2 + (a : ℂ) ^ 2) / 2) *
        sphMGFC d ((a : ℂ) * (R : ℂ) * (t : ℂ))) =
      ((R ^ d * t ^ (d - 1) * Real.exp (-((R * t) ^ 2 + a ^ 2) / 2) *
        sphMGF d (a * R * t) : ℝ) : ℂ) := by
    intro t
    rw [show (a : ℂ) * (R : ℂ) * (t : ℂ) = ((a * R * t : ℝ) : ℂ) by push_cast; rfl,
      sphMGFC_ofReal_eq,
      show -(((R : ℂ) * (t : ℂ)) ^ 2 + (a : ℂ) ^ 2) / 2 = ((-((R * t) ^ 2 + a ^ 2) / 2 : ℝ) : ℂ) by
        push_cast; rfl,
      ← Complex.ofReal_exp]
    push_cast; rfl
  have hint_c : ∫ t in (0 : ℝ)..1,
      (R : ℂ) ^ d * (t : ℂ) ^ (d - 1) *
        Complex.exp (-(((R : ℂ) * (t : ℂ)) ^ 2 + (a : ℂ) ^ 2) / 2) *
        sphMGFC d ((a : ℂ) * (R : ℂ) * (t : ℂ)) =
      ((∫ t in (0 : ℝ)..1,
        R ^ d * t ^ (d - 1) * Real.exp (-((R * t) ^ 2 + a ^ 2) / 2) *
          sphMGF d (a * R * t) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_congr fun t _ => hcast t, intervalIntegral.integral_ofReal]
  rw [hint_c, ← Complex.ofReal_mul, Complex.ofReal_re]
  congr 1
  by_cases hR0 : R = 0
  · subst hR0
    have hd0 : d ≠ 0 := by omega
    simp [zero_pow hd0]
  · have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun r => r ^ (d - 1) * Real.exp (-(r ^ 2 + a ^ 2) / 2) * sphMGF d (a * r))
      hR0 (a := 0) (b := 1)
    simp only [mul_zero, mul_one] at hsub
    have hsub' : ∫ r in (0 : ℝ)..R, r ^ (d - 1) * Real.exp (-(r ^ 2 + a ^ 2) / 2) * sphMGF d (a * r) =
        R * ∫ t in (0 : ℝ)..1,
          (R * t) ^ (d - 1) * Real.exp (-((R * t) ^ 2 + a ^ 2) / 2) * sphMGF d (a * (R * t)) := by
      have := congrArg (R * ·) hsub
      simpa [smul_eq_mul, mul_inv_cancel_left₀ hR0] using this.symm
    rw [hsub', ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hpow : R * R ^ (d - 1) = R ^ d := by
      cases d with
      | zero => omega
      | succ m => simp [pow_succ']
    rw [mul_pow (a := R) (b := t) (n := d - 1), mul_assoc a R t]
    calc R ^ d * t ^ (d - 1) * Real.exp (-((R * t) ^ 2 + a ^ 2) / 2) * sphMGF d (a * (R * t))
        = (R * R ^ (d - 1)) * t ^ (d - 1) * Real.exp (-((R * t) ^ 2 + a ^ 2) / 2) *
          sphMGF d (a * (R * t)) := by rw [hpow]
      _ = R * (R ^ (d - 1) * t ^ (d - 1) * Real.exp (-((R * t) ^ 2 + a ^ 2) / 2) *
          sphMGF d (a * (R * t))) := by ring

/-- 1D real-analyticity (`ContDiffAt ℝ ⊤`) of `R ↦ stdBallMass d a R` on `(0, ∞)`. -/
lemma contDiffAt_stdBallMass_oneVar {d : ℕ} (hd : 1 ≤ d) (a : ℝ) {R : ℝ} (hR : 0 < R) :
    ContDiffAt ℝ ⊤ (stdBallMass d a) R := by
  have h1 : ContDiffAt ℝ ⊤ (fun r : ℝ => (stdBallMassC d a (r : ℂ)).re) R :=
    (contDiff_stdBallMassC hd a).real_of_complex.contDiffAt
  exact h1.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds hR) fun r hr => (stdBallMassC_ofReal hd a hr.le).symm)

lemma stdBallMass_strictMonoOn {d : ℕ} (hd : 1 ≤ d) (a : ℝ) :
    StrictMonoOn (stdBallMass d a) (Ici 0) := by
  have hcont : ContinuousOn (stdBallMass d a) (Ici 0) := by
    have hs : Continuous (fun r => stdBallMassSmooth d (a, r)) :=
      (contDiff_stdBallMassSmooth hd).continuous.comp (continuous_const.prodMk continuous_id)
    exact hs.continuousOn.congr fun r hr => stdBallMass_eq_smooth hd a hr
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun R hR => ?_
  rw [interior_Ici] at hR
  rw [(hasDerivAt_stdBallMass_R hd a hR).deriv]
  exact radialKernel_pos hd a hR

lemma stdBallMass_le_one (d : ℕ) (a R : ℝ) : stdBallMass d a R ≤ 1 := by
  unfold stdBallMass
  have hle : stdGauss d (closedBallE (fun i : Fin d => if i.1 = 0 then a else 0) R) ≤ 1 := by
    simpa using prob_le_one (μ := stdGauss d)
      (s := closedBallE (fun i : Fin d => if i.1 = 0 then a else 0) R)
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

lemma tendsto_stdBallMass_atTop {d : ℕ} (hd : 1 ≤ d) (a : ℝ) :
    Tendsto (stdBallMass d a) atTop (nhds 1) := by
  let c : Fin d → ℝ := fun i => if i.1 = 0 then a else 0
  have hmono_nat : Monotone fun n : ℕ => closedBallE c (n : ℝ) := by
    intro m n hmn x hx
    simp only [closedBallE, Set.mem_ofPred_eq] at hx ⊢
    have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    nlinarith [sq_nonneg (m : ℝ), sq_nonneg (n : ℝ)]
  have hunion : ⋃ n : ℕ, closedBallE c (n : ℝ) = Set.univ := by
    ext x
    simp only [mem_iUnion, closedBallE, Set.mem_ofPred_eq, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.sqrt (normSq (x - c)))
    refine ⟨n, ?_⟩
    have hnn : 0 ≤ normSq (x - c) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq := Real.sq_sqrt hnn
    nlinarith [Real.sqrt_nonneg (normSq (x - c))]
  have ht_nat : Tendsto (fun n : ℕ => stdGauss d (closedBallE c (n : ℝ))) atTop (nhds 1) := by
    have h := tendsto_measure_iUnion_atTop (μ := stdGauss d) hmono_nat
    rw [hunion, measure_univ] at h
    exact h
  have ht_real : Tendsto (fun n : ℕ => stdBallMass d a (n : ℝ)) atTop (nhds 1) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp ht_nat
    simpa [stdBallMass, c, Function.comp_def] using h
  rw [Metric.tendsto_atTop] at ht_real ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := ht_real ε hε
  refine ⟨(N : ℝ), fun R hR => ?_⟩
  have hle1 : stdBallMass d a R ≤ 1 := stdBallMass_le_one d a R
  have hgeN : stdBallMass d a (N : ℝ) ≤ stdBallMass d a R :=
    (stdBallMass_strictMonoOn hd a).monotoneOn (Nat.cast_nonneg N) (le_trans (Nat.cast_nonneg N) hR) hR
  have hNdist : |stdBallMass d a (N : ℝ) - 1| < ε := by simpa [Real.dist_eq] using hN N le_rfl
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle1)]
  rw [abs_of_nonpos (sub_nonpos.mpr (stdBallMass_le_one d a N))] at hNdist
  linarith

lemma stdBallMass_mem_Ioo {d : ℕ} (hd : 1 ≤ d) (a : ℝ) {R : ℝ} (hR : 0 < R) :
    stdBallMass d a R ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [← stdBallMass_zero hd a]
    exact stdBallMass_strictMonoOn hd a le_rfl hR.le hR
  · by_contra hge
    push Not at hge
    have hlt : stdBallMass d a R < stdBallMass d a (R + 1) :=
      stdBallMass_strictMonoOn hd a hR.le (show (0 : ℝ) ≤ R + 1 by linarith) (by linarith)
    linarith [stdBallMass_le_one d a (R + 1)]

lemma exists_stdBallMass_eq {d : ℕ} (hd : 1 ≤ d) (a : ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃ R > 0, stdBallMass d a R = u := by
  have ht := tendsto_stdBallMass_atTop hd a
  have hev : ∀ᶠ R in atTop, u < stdBallMass d a R := ht (Ioi_mem_nhds hu.2)
  rcases Filter.eventually_atTop.mp hev with ⟨M, hM⟩
  let R₁ : ℝ := max M 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hu_le : u ≤ stdBallMass d a R₁ := (hM R₁ (le_max_left M 1)).le
  have hcont : ContinuousOn (stdBallMass d a) (Icc 0 R₁) := by
    have hs : Continuous (fun r => stdBallMassSmooth d (a, r)) :=
      (contDiff_stdBallMassSmooth hd).continuous.comp (continuous_const.prodMk continuous_id)
    exact hs.continuousOn.congr fun r hr => stdBallMass_eq_smooth hd a hr.1
  have hmem : u ∈ Icc (stdBallMass d a 0) (stdBallMass d a R₁) := by
    rw [stdBallMass_zero hd a]; exact ⟨hu.1.le, hu_le⟩
  rcases intermediate_value_Icc hR₁_pos.le hcont hmem with ⟨R, hR_icc, hR_eq⟩
  have hR_pos : 0 < R := lt_of_le_of_ne hR_icc.1 fun h0 => by
    rw [← h0, stdBallMass_zero hd a] at hR_eq; linarith [hu.1]
  exact ⟨R, hR_pos, hR_eq⟩

lemma stdBallRadius_stdBallMass {d : ℕ} (hd : 1 ≤ d) (a : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    stdBallRadius d a (stdBallMass d a R) = R := by
  unfold stdBallRadius
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨0, fun _ h => h.1⟩ ⟨hR, le_rfl⟩
  · refine le_csInf ⟨R, hR, le_rfl⟩ fun r hr => ?_
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge hr.2 (stdBallMass_strictMonoOn hd a hr.1 hR hlt)

lemma stdBallRadius_pos {d : ℕ} (hd : 1 ≤ d) (a : ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < stdBallRadius d a u := by
  rcases exists_stdBallMass_eq hd a hu with ⟨R, hR, rfl⟩
  rw [stdBallRadius_stdBallMass hd a hR.le]
  exact hR

lemma stdBallMass_stdBallRadius {d : ℕ} (hd : 1 ≤ d) (a : ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    stdBallMass d a (stdBallRadius d a u) = u := by
  rcases exists_stdBallMass_eq hd a hu with ⟨R, hR, rfl⟩
  rw [stdBallRadius_stdBallMass hd a hR.le]

lemma radiusInv_eq_stdBallRadius {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ}
    (hσ : 0 < σ) (hρ : 0 < ρ) (μ : Fin d → ℝ) (u : ℝ) :
    radiusInv d σ ρ μ u =
      stdBallRadius d (Real.sqrt (normSq μ) * proposalStd σ ρ / σ ^ 2) u := by
  unfold radiusInv stdBallRadius
  congr 1; ext R
  constructor <;> rintro ⟨hR, hle⟩ <;> refine ⟨hR, ?_⟩
  · rwa [← ballMass_eq_stdBallMass hd hσ hρ μ R]
  · rwa [ballMass_eq_stdBallMass hd hσ hρ μ R]

/-- 1D real-analyticity (`ContDiffAt ℝ ⊤`) of `u ↦ stdBallRadius d a u` on `(0, 1)`. -/
lemma contDiffAt_stdBallRadius_oneVar {d : ℕ} (hd : 1 ≤ d) (a : ℝ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ⊤ (stdBallRadius d a) u := by
  set R := stdBallRadius d a u
  have hR : 0 < R := stdBallRadius_pos hd a hu
  have huR : stdBallMass d a R = u := stdBallMass_stdBallRadius hd a hu
  have hcd : ContDiffAt ℝ ⊤ (stdBallMass d a) R := contDiffAt_stdBallMass_oneVar hd a hR
  have hq : 0 < radialKernel d (a, R) := radialKernel_pos hd a hR
  let L : ℝ ≃L[ℝ] ℝ := scaleCLE (radialKernel d (a, R)) hq.ne'
  have hfd : HasFDerivAt (stdBallMass d a) (L : ℝ →L[ℝ] ℝ) R := by
    have h1 := (hasDerivAt_stdBallMass_R hd a hR).hasFDerivAt
    convert h1 using 1
    ext; simp [L, scaleCLE, mul_comm]
  have hinv_cd : ContDiffAt ℝ ⊤ (hcd.localInverse hfd (by simp)) u := by
    rw [← huR]
    exact hcd.to_localInverse hfd (by simp)
  have hev : stdBallRadius d a =ᶠ[𝓝 u] hcd.localInverse hfd (by simp) := by
    let g := hcd.localInverse hfd (by simp)
    have hcont_g : ContinuousAt g u := by
      rw [← huR]; exact (hcd.to_localInverse hfd (by simp)).continuousAt
    have hg_u : g u = R := by rw [← huR]; exact hcd.localInverse_apply_image hfd (by simp)
    have hright : ∀ᶠ y in 𝓝 u, stdBallMass d a (g y) = y := by
      rw [← huR]
      exact (hcd.hasStrictFDerivAt' hfd (by simp)).eventually_right_inverse
    have hpos_g : ∀ᶠ y in 𝓝 u, 0 < g y :=
      hcont_g.preimage_mem_nhds (by rw [hg_u]; exact Ioi_mem_nhds hR)
    filter_upwards [hright, hpos_g] with y hy hy_pos
    conv_lhs => rw [← hy]
    exact stdBallRadius_stdBallMass hd a hy_pos.le
  exact hinv_cd.congr_of_eventuallyEq hev

/-- 2D `C^∞` smoothness (`ContDiffAt ℝ ∞`) of `(a, u) ↦ stdBallRadius d a u` on `ℝ × (0, 1)`. -/
lemma contDiffAt_stdBallRadius_twoVar {d : ℕ} (hd : 1 ≤ d) (a : ℝ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ (∞ : ℕ∞ω) (fun p : ℝ × ℝ => stdBallRadius d p.1 p.2) (a, u) := by
  set R := stdBallRadius d a u
  have hR : 0 < R := stdBallRadius_pos hd a hu
  have huR : stdBallMass d a R = u := stdBallMass_stdBallRadius hd a hu
  let H : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, stdBallMassSmooth d p)
  have hH_cd : ContDiffAt ℝ (∞ : ℕ∞ω) H (a, R) :=
    contDiffAt_fst.prodMk (contDiff_stdBallMassSmooth hd).contDiffAt
  have hq : 0 < radialKernel d (a, R) := radialKernel_pos hd a hR
  let p_val : ℝ := -(radialPrefactor d * (R ^ (d - 1) * Real.exp (-(R ^ 2 + a ^ 2) / 2) *
    deriv (sphMGF d) (a * R)))
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := lowerTriCLE p_val (radialKernel d (a, R)) hq.ne'
  have hH_fd : HasFDerivAt H (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (a, R) := by
    have hsm_fd := hasFDerivAt_parametric_intervalIntegral
      ((contDiff_radialKernel hd).of_le (by simp)) (a, R)
    have hda_eq : (∫ r in (0 : ℝ)..R, partial1 (radialKernel d) (a, r)) = p_val := by
      have h1 := hasDerivAt_fst_of_hasFDerivAt hsm_fd
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, mul_one, mul_zero, add_zero] at h1
      exact h1.unique (hasDerivAt_stdBallMassSmooth_a hd a hR.le)
    rw [hda_eq] at hsm_fd
    have htot := (hasFDerivAt_fst (𝕜 := ℝ) (p := (a, R))).prodMk hsm_fd
    have hL_eq : (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) =
        (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (p_val • ContinuousLinearMap.fst ℝ ℝ ℝ + radialKernel d (a, R) • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      ext <;> simp [L, lowerTriCLE, mul_comm]
    rw [hL_eq]
    exact htot
  have hHR : H (a, R) = (a, u) := by
    ext
    · rfl
    · dsimp [H]; rw [← stdBallMass_eq_smooth hd a hR.le, huR]
  have hinv_cd : ContDiffAt ℝ (∞ : ℕ∞ω) (hH_cd.localInverse hH_fd (by simp)) (a, u) := by
    rw [← hHR]
    exact hH_cd.to_localInverse hH_fd (by simp)
  have hev : (fun p : ℝ × ℝ => stdBallRadius d p.1 p.2) =ᶠ[𝓝 (a, u)]
      fun p => (hH_cd.localInverse hH_fd (by simp) p).2 := by
    let g := hH_cd.localInverse hH_fd (by simp)
    have hcont_g : ContinuousAt g (a, u) := by
      rw [← hHR]; exact (hH_cd.to_localInverse hH_fd (by simp)).continuousAt
    have hg_au : g (a, u) = (a, R) := by
      rw [← hHR]; exact hH_cd.localInverse_apply_image hH_fd (by simp)
    have hright : ∀ᶠ q in 𝓝 (a, u), H (g q) = q := by
      rw [← hHR]; exact (hH_cd.hasStrictFDerivAt' hH_fd (by simp)).eventually_right_inverse
    have hpos_g : ∀ᶠ q in 𝓝 (a, u), (g q).2 ∈ Ioi (0 : ℝ) :=
      (continuousAt_snd.comp hcont_g).preimage_mem_nhds (by rw [Function.comp_apply, hg_au]; exact Ioi_mem_nhds hR)
    filter_upwards [hright, hpos_g] with q hq_eq hq_pos
    dsimp only [H] at hq_eq
    have h1 : (g q).1 = q.1 := by have := congrArg Prod.fst hq_eq; exact this
    have h2 : stdBallMassSmooth d (g q) = q.2 := by have := congrArg Prod.snd hq_eq; exact this
    have h3 : stdBallMass d q.1 (g q).2 = q.2 := by
      rw [stdBallMass_eq_smooth hd q.1 (mem_Ioi.mp hq_pos).le, ← h1, Prod.mk.eta, h2]
    rw [← h3, stdBallRadius_stdBallMass hd q.1 (mem_Ioi.mp hq_pos).le]
  exact (contDiffAt_snd.comp (a, u) hinv_cd).congr_of_eventuallyEq hev

/-- Lemma 1.2(1) / Equation (1.7): exact radius flow `∂R/∂a = M_d'(a R) / M_d(a R)`. -/
theorem hasDerivAt_stdBallRadius_a {d : ℕ} (hd : 1 ≤ d) (a : ℝ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => stdBallRadius d x u)
      (deriv (sphMGF d) (a * stdBallRadius d a u) / sphMGF d (a * stdBallRadius d a u)) a := by
  set R := stdBallRadius d a u
  have hR : 0 < R := stdBallRadius_pos hd a hu
  have hdiff_R : DifferentiableAt ℝ (fun x => stdBallRadius d x u) a :=
    (hasDerivAt_fst_of_hasFDerivAt
      ((contDiffAt_stdBallRadius_twoVar hd a hu).differentiableAt (by simp)).hasFDerivAt).differentiableAt
  have hcomp_eq : (fun x => stdBallMassSmooth d (x, stdBallRadius d x u)) = fun _ => u := by
    ext x
    rw [← stdBallMass_eq_smooth hd x (stdBallRadius_pos hd x hu).le,
      stdBallMass_stdBallRadius hd x hu]
  have hsm_fd := hasFDerivAt_parametric_intervalIntegral
    ((contDiff_radialKernel hd).of_le (by simp)) (a, R)
  have hda_eq : (∫ r in (0 : ℝ)..R, partial1 (radialKernel d) (a, r)) =
      -(radialPrefactor d * (R ^ (d - 1) * Real.exp (-(R ^ 2 + a ^ 2) / 2) *
        deriv (sphMGF d) (a * R))) := by
    have h1 := hasDerivAt_fst_of_hasFDerivAt hsm_fd
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, mul_one, mul_zero, add_zero] at h1
    exact h1.unique (hasDerivAt_stdBallMassSmooth_a hd a hR.le)
  have hpair : HasDerivAt (fun x => (x, stdBallRadius d x u))
      (1, deriv (fun x => stdBallRadius d x u) a) a :=
    (hasDerivAt_id a).prodMk hdiff_R.hasDerivAt
  have hchain := hsm_fd.comp_hasDerivAt a hpair
  have hzero : HasDerivAt (fun x => stdBallMassSmooth d (x, stdBallRadius d x u)) 0 a := by
    rw [hcomp_eq]; exact hasDerivAt_const a u
  have heq := hchain.unique hzero
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_one] at heq
  rw [hda_eq] at heq
  have hfac_ne : radialPrefactor d * (R ^ (d - 1) * Real.exp (-(R ^ 2 + a ^ 2) / 2)) ≠ 0 := by
    have h1 : 0 < radialPrefactor d := radialPrefactor_pos hd
    positivity
  have hmgf_ne : sphMGF d (a * R) ≠ 0 := (sphMGF_pos hd (a * R)).ne'
  have hderiv_val : deriv (fun x => stdBallRadius d x u) a =
      deriv (sphMGF d) (a * R) / sphMGF d (a * R) := by
    unfold radialKernel at heq
    have hcancel : radialPrefactor d * (R ^ (d - 1) * Real.exp (-(R ^ 2 + a ^ 2) / 2)) *
        (deriv (fun x => stdBallRadius d x u) a * sphMGF d (a * R) - deriv (sphMGF d) (a * R)) = 0 := by
      linarith
    have hzero2 := (mul_eq_zero.mp hcancel).resolve_left hfac_ne
    field_simp [hmgf_ne]
    linarith
  rw [← hderiv_val]
  exact hdiff_R.hasDerivAt

lemma contDiffAt_phiTransfer {d : ℕ} (hd : 1 ≤ d) (a₂ a₁ : ℝ) {y₁ : ℝ} (hy₁ : 0 < y₁) :
    ContDiffAt ℝ ⊤ (phiTransfer d a₂ a₁) y₁ := by
  unfold phiTransfer
  have hsq : ContDiffAt ℝ ⊤ Real.sqrt y₁ := Real.contDiffAt_sqrt hy₁.ne'
  have hm : ContDiffAt ℝ ⊤ (stdBallMass d a₁) (Real.sqrt y₁) :=
    contDiffAt_stdBallMass_oneVar hd a₁ (Real.sqrt_pos.mpr hy₁)
  have hu : stdBallMass d a₁ (Real.sqrt y₁) ∈ Ioo (0 : ℝ) 1 :=
    stdBallMass_mem_Ioo hd a₁ (Real.sqrt_pos.mpr hy₁)
  have hr : ContDiffAt ℝ ⊤ (stdBallRadius d a₂) (stdBallMass d a₁ (Real.sqrt y₁)) :=
    contDiffAt_stdBallRadius_oneVar hd a₂ hu
  exact (hr.comp y₁ (hm.comp y₁ hsq)).pow 2

/-- Lemma 1.2(2) / Equation (1.8): `Φ'_{a₂, a₁}(y₁) > 1` and `Φ''_{a₂, a₁}(y₁) < 0` for `0 ≤ a₁ < a₂`, `y₁ > 0`. -/
theorem phiTransfer_deriv_bounds {d : ℕ} (hd : 1 ≤ d) {a₁ a₂ y₁ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha : a₁ < a₂) (hy₁ : 0 < y₁) :
    1 < deriv (phiTransfer d a₂ a₁) y₁ ∧
    deriv (deriv (phiTransfer d a₂ a₁)) y₁ < 0 := by
  -- Smooth flow F(a, y) = R(a, u_d(a₁, √y))² on ℝ × (0, ∞)
  let F : ℝ × ℝ → ℝ := fun p => (stdBallRadius d p.1 (stdBallMass d a₁ (Real.sqrt p.2))) ^ 2
  -- Smooth vector field v(a, y) = 2 a y (f₂(a² y) / f₁(a² y)) on { (a, y) | 0 < y }
  let v : ℝ × ℝ → ℝ := fun p => 2 * p.1 * p.2 * (sphF2 d (p.1 ^ 2 * p.2) / sphF1 d (p.1 ^ 2 * p.2))
  have hF_cd : ∀ a : ℝ, ∀ y > 0, ContDiffAt ℝ (∞ : ℕ∞ω) F (a, y) := by
    intro a y hy
    have hsq : ContDiffAt ℝ (∞ : ℕ∞ω) (fun p : ℝ × ℝ => Real.sqrt p.2) (a, y) :=
      ((Real.contDiffAt_sqrt hy.ne').of_le (by simp : (∞ : ℕ∞ω) ≤ ⊤)).comp (a, y) contDiffAt_snd
    have hm : ContDiffAt ℝ (∞ : ℕ∞ω) (fun p : ℝ × ℝ => stdBallMass d a₁ (Real.sqrt p.2)) (a, y) :=
      ContDiffAt.comp (g := stdBallMass d a₁) (f := fun p : ℝ × ℝ => Real.sqrt p.2) (a, y)
        ((contDiffAt_stdBallMass_oneVar hd a₁ (Real.sqrt_pos.mpr hy)).of_le (by simp : (∞ : ℕ∞ω) ≤ ⊤)) hsq
    have hu : stdBallMass d a₁ (Real.sqrt y) ∈ Ioo (0 : ℝ) 1 :=
      stdBallMass_mem_Ioo hd a₁ (Real.sqrt_pos.mpr hy)
    have hr := contDiffAt_stdBallRadius_twoVar hd a hu
    exact (hr.comp (a, y) (contDiffAt_fst.prodMk hm)).pow 2
  have hF_pos : ∀ a : ℝ, ∀ y > 0, 0 < F (a, y) := by
    intro a y hy
    exact sq_pos_of_pos (stdBallRadius_pos hd a (stdBallMass_mem_Ioo hd a₁ (Real.sqrt_pos.mpr hy)))
  have hv_cd : ∀ a : ℝ, ∀ y > 0, ContDiffAt ℝ (∞ : ℕ∞ω) v (a, y) := by
    intro a y hy
    have harg_nn : 0 ≤ a ^ 2 * y := mul_nonneg (sq_nonneg a) hy.le
    have harg : ContDiffAt ℝ (∞ : ℕ∞ω) (fun p : ℝ × ℝ => p.1 ^ 2 * p.2) (a, y) :=
      (contDiffAt_fst.pow 2).mul contDiffAt_snd
    have hf2 : ContDiffAt ℝ (∞ : ℕ∞ω) (fun p : ℝ × ℝ => sphF2 d (p.1 ^ 2 * p.2)) (a, y) :=
      ((contDiff_sphF2 hd).of_le (by simp)).contDiffAt.comp (a, y) harg
    have hf1 : ContDiffAt ℝ (∞ : ℕ∞ω) (fun p : ℝ × ℝ => sphF1 d (p.1 ^ 2 * p.2)) (a, y) :=
      ((contDiff_sphF1 hd).of_le (by simp)).contDiffAt.comp (a, y) harg
    exact (((contDiffAt_const.mul contDiffAt_fst).mul contDiffAt_snd).mul
      (hf2.div hf1 (sphF1_pos hd harg_nn).ne'))
  have hv_eq_sphW : ∀ a > 0, ∀ y > 0, v (a, y) = (2 / a) * sphW d (a ^ 2 * y) := by
    intro a ha_pos y _
    unfold v sphW
    field_simp [ha_pos.ne']
  have hv_partial2 : ∀ a > 0, ∀ y > 0, partial2 v (a, y) = 2 * a * deriv (sphW d) (a ^ 2 * y) := by
    intro a ha_pos y hy
    rw [partial2_eq_deriv ((hv_cd a y hy).differentiableAt (by simp))]
    have hev : (fun t => v (a, t)) =ᶠ[𝓝 y] fun t => (2 / a) * sphW d (a ^ 2 * t) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hy) fun t ht => hv_eq_sphW a ha_pos t ht
    have hdw : HasDerivAt (fun t => (2 / a) * sphW d (a ^ 2 * t))
        ((2 / a) * (deriv (sphW d) (a ^ 2 * y) * a ^ 2)) y := by
      have h1 := ((contDiffAt_sphW hd (mul_nonneg (sq_nonneg a) hy.le)).differentiableAt
        (by simp)).hasDerivAt
      have h2 : HasDerivAt (fun t => a ^ 2 * t) (a ^ 2) y := by
        simpa using (hasDerivAt_id y).const_mul (a ^ 2)
      exact (h1.comp y h2).const_mul (2 / a)
    rw [(hdw.congr_of_eventuallyEq hev).deriv]
    field_simp [ha_pos.ne']
  have hv_partial22 : ∀ a > 0, ∀ y > 0,
      partial2 (partial2 v) (a, y) = 2 * a ^ 3 * deriv (deriv (sphW d)) (a ^ 2 * y) := by
    intro a ha_pos y hy
    rw [partial2_eq_deriv ((contDiffAt_partial2_infty (hv_cd a y hy)).differentiableAt (by simp))]
    have hev : (fun t => partial2 v (a, t)) =ᶠ[𝓝 y] fun t => 2 * a * deriv (sphW d) (a ^ 2 * t) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hy) fun t ht => hv_partial2 a ha_pos t ht
    have hW' : ContDiffOn ℝ ⊤ (deriv (sphW d)) { t | 0 < sphF1 d t } :=
      (contDiffOn_sphW_posF1 hd).deriv_of_isOpen (isOpen_posF1 hd) le_top
    have hdw' : HasDerivAt (fun t => 2 * a * deriv (sphW d) (a ^ 2 * t))
        (2 * a * (deriv (deriv (sphW d)) (a ^ 2 * y) * a ^ 2)) y := by
      have h1 := ((hW'.contDiffAt ((isOpen_posF1 hd).mem_nhds
        (sphF1_pos hd (mul_nonneg (sq_nonneg a) hy.le)))).differentiableAt (by simp)).hasDerivAt
      have h2 : HasDerivAt (fun t => a ^ 2 * t) (a ^ 2) y := by
        simpa using (hasDerivAt_id y).const_mul (a ^ 2)
      exact (h1.comp y h2).const_mul (2 * a)
    rw [(hdw'.congr_of_eventuallyEq hev).deriv]
    ring
  -- Flow PDE: ∂₁ F(a, y) = v(a, F(a, y)) for all a ∈ ℝ, y > 0
  have hF_pde : ∀ a : ℝ, ∀ y > 0, partial1 F (a, y) = v (a, F (a, y)) := by
    intro a y hy
    rw [partial1_eq_deriv ((hF_cd a y hy).differentiableAt (by simp))]
    have hu : stdBallMass d a₁ (Real.sqrt y) ∈ Ioo (0 : ℝ) 1 :=
      stdBallMass_mem_Ioo hd a₁ (Real.sqrt_pos.mpr hy)
    have hR_d := hasDerivAt_stdBallRadius_a hd a hu
    have hsq_d : HasDerivAt (fun x => (stdBallRadius d x (stdBallMass d a₁ (Real.sqrt y))) ^ 2)
        (2 * stdBallRadius d a (stdBallMass d a₁ (Real.sqrt y)) *
          (deriv (sphMGF d) (a * stdBallRadius d a (stdBallMass d a₁ (Real.sqrt y))) /
            sphMGF d (a * stdBallRadius d a (stdBallMass d a₁ (Real.sqrt y))))) a := by
      have h := hR_d.pow 2
      convert h using 1; ring
    rw [hsq_d.deriv]
    set R := stdBallRadius d a (stdBallMass d a₁ (Real.sqrt y))
    dsimp only [v, F]
    rw [deriv_sphMGF hd (a * R), sphMGF_eq_sphF1_sq, mul_pow]
    ring
  -- Define J(a) = ∂₂ F(a, y₁) and K(a) = ∂₂ (∂₂ F)(a, y₁)
  let J : ℝ → ℝ := fun a => partial2 F (a, y₁)
  let K : ℝ → ℝ := fun a => partial2 (partial2 F) (a, y₁)
  have hJ_ode : ∀ a : ℝ, HasDerivAt J (partial2 v (a, F (a, y₁)) * J a) a := by
    intro a
    have hJ_d : HasDerivAt J (partial1 (partial2 F) (a, y₁)) a :=
      hasDerivAt_fst_of_hasFDerivAt ((contDiffAt_partial2_infty (hF_cd a y₁ hy₁)).differentiableAt
        (by simp)).hasFDerivAt
    have hcl := partial1_partial2_eq_partial2_partial1 (hF_cd a y₁ hy₁)
    rw [hcl] at hJ_d
    have hcomp : partial2 (partial1 F) (a, y₁) = partial2 v (a, F (a, y₁)) * J a := by
      rw [partial2_eq_deriv ((contDiffAt_partial1_infty (hF_cd a y₁ hy₁)).differentiableAt (by simp))]
      have hev : (fun t => partial1 F (a, t)) =ᶠ[𝓝 y₁] fun t => v (a, F (a, t)) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hy₁) fun t ht => hF_pde a t ht
      have h1 : HasDerivAt (fun t => F (a, t)) (J a) y₁ :=
        hasDerivAt_snd_of_hasFDerivAt ((hF_cd a y₁ hy₁).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasDerivAt (fun z => v (a, z)) (partial2 v (a, F (a, y₁))) (F (a, y₁)) :=
        hasDerivAt_snd_of_hasFDerivAt
          ((hv_cd a (F (a, y₁)) (hF_pos a y₁ hy₁)).differentiableAt (by simp)).hasFDerivAt
      exact ((h2.comp y₁ h1).congr_of_eventuallyEq hev).deriv
    rw [hcomp] at hJ_d
    exact hJ_d
  have hK_ode : ∀ a : ℝ,
      HasDerivAt K (partial2 (partial2 v) (a, F (a, y₁)) * (J a) ^ 2 +
        partial2 v (a, F (a, y₁)) * K a) a := by
    intro a
    have hF2_cd : ContDiffAt ℝ (∞ : ℕ∞ω) (partial2 F) (a, y₁) :=
      contDiffAt_partial2_infty (hF_cd a y₁ hy₁)
    have hK_d : HasDerivAt K (partial1 (partial2 (partial2 F)) (a, y₁)) a :=
      hasDerivAt_fst_of_hasFDerivAt ((contDiffAt_partial2_infty hF2_cd).differentiableAt
        (by simp)).hasFDerivAt
    have hcl := partial1_partial2_eq_partial2_partial1 hF2_cd
    rw [hcl] at hK_d
    have hcomp : partial2 (partial1 (partial2 F)) (a, y₁) =
        partial2 (partial2 v) (a, F (a, y₁)) * (J a) ^ 2 + partial2 v (a, F (a, y₁)) * K a := by
      rw [partial2_eq_deriv ((contDiffAt_partial1_infty hF2_cd).differentiableAt (by simp))]
      have hev : (fun t => partial1 (partial2 F) (a, t)) =ᶠ[𝓝 y₁]
          fun t => partial2 v (a, F (a, t)) * partial2 F (a, t) := by
        filter_upwards [Ioi_mem_nhds hy₁] with t ht
        rw [partial1_partial2_eq_partial2_partial1 (hF_cd a t ht),
          partial2_eq_deriv ((contDiffAt_partial1_infty (hF_cd a t ht)).differentiableAt (by simp))]
        have hev' : (fun s => partial1 F (a, s)) =ᶠ[𝓝 t] fun s => v (a, F (a, s)) :=
          Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs => hF_pde a s hs
        have h1 : HasDerivAt (fun s => F (a, s)) (partial2 F (a, t)) t :=
          hasDerivAt_snd_of_hasFDerivAt ((hF_cd a t ht).differentiableAt (by simp)).hasFDerivAt
        have h2 : HasDerivAt (fun z => v (a, z)) (partial2 v (a, F (a, t))) (F (a, t)) :=
          hasDerivAt_snd_of_hasFDerivAt
            ((hv_cd a (F (a, t)) (hF_pos a t ht)).differentiableAt (by simp)).hasFDerivAt
        exact ((h2.comp t h1).congr_of_eventuallyEq hev').deriv
      have h1 : HasDerivAt (fun t => F (a, t)) (J a) y₁ :=
        hasDerivAt_snd_of_hasFDerivAt ((hF_cd a y₁ hy₁).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasDerivAt (fun z => partial2 v (a, z))
          (partial2 (partial2 v) (a, F (a, y₁))) (F (a, y₁)) :=
        hasDerivAt_snd_of_hasFDerivAt
          ((contDiffAt_partial2_infty (hv_cd a (F (a, y₁)) (hF_pos a y₁ hy₁))).differentiableAt
            (by simp)).hasFDerivAt
      have h3 : HasDerivAt (fun t => partial2 F (a, t)) (K a) y₁ :=
        hasDerivAt_snd_of_hasFDerivAt (hF2_cd.differentiableAt (by simp)).hasFDerivAt
      have hmul := (h2.comp y₁ h1).mul h3
      have heq := (hmul.congr_of_eventuallyEq hev).deriv
      rw [heq]; dsimp only [Function.comp_apply, J]; ring
    rw [hcomp] at hK_d
    exact hK_d
  -- Initial conditions at a = a₁: F(a₁, y) = y on (0, ∞), so J(a₁) = 1 and K(a₁) = 0
  have hFa1 : ∀ y > 0, F (a₁, y) = y := by
    intro y hy
    dsimp only [F]
    rw [stdBallRadius_stdBallMass hd a₁ (Real.sqrt_nonneg y), Real.sq_sqrt hy.le]
  have hJ_a1 : J a₁ = 1 := by
    dsimp only [J]
    rw [partial2_eq_deriv ((hF_cd a₁ y₁ hy₁).differentiableAt (by simp))]
    have hev : (fun t => F (a₁, t)) =ᶠ[𝓝 y₁] id :=
      Filter.eventually_of_mem (Ioi_mem_nhds hy₁) fun t ht => hFa1 t ht
    exact ((hasDerivAt_id y₁).congr_of_eventuallyEq hev).deriv
  have hK_a1 : K a₁ = 0 := by
    dsimp only [K]
    rw [partial2_eq_deriv ((contDiffAt_partial2_infty (hF_cd a₁ y₁ hy₁)).differentiableAt (by simp))]
    have hev : (fun t => partial2 F (a₁, t)) =ᶠ[𝓝 y₁] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hy₁] with t ht
      rw [partial2_eq_deriv ((hF_cd a₁ t ht).differentiableAt (by simp))]
      have hev' : (fun s => F (a₁, s)) =ᶠ[𝓝 t] id :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs => hFa1 s hs
      exact ((hasDerivAt_id t).congr_of_eventuallyEq hev').deriv
    exact ((hasDerivAt_const y₁ (1 : ℝ)).congr_of_eventuallyEq hev).deriv
  -- Integrating factor E(a) = exp(-∫ s in a₁..a, partial2 v (s, F (s, y₁))) shows J(a) > 0 everywhere
  let g : ℝ → ℝ := fun s => partial2 v (s, F (s, y₁))
  have hg_cont : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun s => ?_
    have hF_s : ContinuousAt (fun t => (t, F (t, y₁))) s :=
      continuousAt_id.prodMk (ContinuousAt.comp (g := F) (f := fun t => (t, y₁))
        (hF_cd s y₁ hy₁).continuousAt (continuousAt_id.prodMk continuousAt_const))
    exact ContinuousAt.comp (g := partial2 v) (f := fun t => (t, F (t, y₁)))
      (contDiffAt_partial2_infty (hv_cd s (F (s, y₁)) (hF_pos s y₁ hy₁))).continuousAt hF_s
  let E : ℝ → ℝ := fun a => Real.exp (-(∫ s in a₁..a, g s))
  have hJE_deriv : ∀ a : ℝ, HasDerivAt (fun s => J s * E s) 0 a := by
    intro a
    have hint_d : HasDerivAt (fun s => ∫ t in a₁..s, g t) (g a) a :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable a₁ a)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 a)) hg_cont.continuousAt
    have hE_d : HasDerivAt E (E a * (-g a)) a := (hint_d.neg).exp
    have hmul := (hJ_ode a).mul hE_d
    convert hmul using 1
    dsimp only [g]; ring
  have hJE_const : ∀ a : ℝ, J a * E a = 1 := by
    intro a
    have h1 := is_const_of_deriv_eq_zero (fun s => (hJE_deriv s).differentiableAt)
      (fun s => (hJE_deriv s).deriv) a a₁
    have hE_a1 : E a₁ = 1 := by simp [E]
    rw [hJ_a1, hE_a1, mul_one] at h1
    exact h1
  have hJ_pos : ∀ a : ℝ, 0 < J a := by
    intro a
    have hEpos : 0 < E a := Real.exp_pos _
    have h1 := hJE_const a
    nlinarith
  -- For a ∈ (a₁, a₂], g(a) > 0, so J'(a) = g(a) * J(a) > 0, giving J(a₂) > J(a₁) = 1
  have hg_pos : ∀ a ∈ Ioc a₁ a₂, 0 < g a := by
    intro a ha_mem
    have ha_pos : 0 < a := lt_of_le_of_lt ha₁ ha_mem.1
    dsimp only [g]
    rw [hv_partial2 a ha_pos (F (a, y₁)) (hF_pos a y₁ hy₁)]
    exact mul_pos (mul_pos zero_lt_two ha_pos)
      (deriv_sphW_pos hd (mul_nonneg (sq_nonneg a) (hF_pos a y₁ hy₁).le))
  have hJ_a2_gt : 1 < J a₂ := by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope J
      (fun s => g s * J s) ha (fun s _ => (hJ_ode s).continuousAt.continuousWithinAt)
      (fun s _ => hJ_ode s)
    have hgc : 0 < g c := hg_pos c ⟨hc.1, hc.2.le⟩
    have hJc : 0 < J c := hJ_pos c
    rw [hJ_a1] at hslope
    have hpos_rhs : 0 < (J a₂ - 1) / (a₂ - a₁) := by rw [← hslope]; exact mul_pos hgc hJc
    have hsub : 0 < a₂ - a₁ := sub_pos.mpr ha
    have := (div_pos_iff_of_pos_right hsub).mp hpos_rhs
    linarith
  -- For a ∈ (a₁, a₂], (K / J)'(a) = v_{yy}(a, F(a, y₁)) * J(a) < 0, so K(a₂) / J(a₂) < 0
  have hKJ_deriv : ∀ a : ℝ, HasDerivAt (fun s => K s / J s)
      (partial2 (partial2 v) (a, F (a, y₁)) * J a) a := by
    intro a
    have hdiv := (hK_ode a).div (hJ_ode a) (hJ_pos a).ne'
    convert hdiv using 1
    have hJne : J a ≠ 0 := (hJ_pos a).ne'
    field_simp [hJne]
    ring
  have hK_a2_neg : K a₂ < 0 := by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => K s / J s)
      (fun s => partial2 (partial2 v) (s, F (s, y₁)) * J s) ha
      (fun s _ => (hKJ_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => hKJ_deriv s)
    have hc_pos : 0 < c := lt_of_le_of_lt ha₁ hc.1
    have hvyy_neg : partial2 (partial2 v) (c, F (c, y₁)) < 0 := by
      rw [hv_partial22 c hc_pos (F (c, y₁)) (hF_pos c y₁ hy₁)]
      exact mul_neg_of_pos_of_neg (by positivity)
        (deriv2_sphW_neg hd (mul_nonneg (sq_nonneg c) (hF_pos c y₁ hy₁).le))
    have hneg_rhs : (K a₂ / J a₂ - K a₁ / J a₁) / (a₂ - a₁) < 0 := by
      rw [← hslope]; exact mul_neg_of_neg_of_pos hvyy_neg (hJ_pos c)
    rw [hK_a1, zero_div, sub_zero] at hneg_rhs
    have hsub : 0 < a₂ - a₁ := sub_pos.mpr ha
    have hdiv_neg : K a₂ / J a₂ < 0 := (div_neg_iff.mp hneg_rhs).resolve_left (fun h => by linarith [h.2]) |>.1
    exact (div_neg_iff.mp hdiv_neg).resolve_left (fun h => by linarith [h.2, hJ_pos a₂]) |>.1
  -- Connect J a₂ and K a₂ to deriv (phiTransfer d a₂ a₁) y₁ and deriv (deriv (phiTransfer d a₂ a₁)) y₁
  have hJ_eq : J a₂ = deriv (phiTransfer d a₂ a₁) y₁ := by
    dsimp only [J]
    exact partial2_eq_deriv ((hF_cd a₂ y₁ hy₁).differentiableAt (by simp))
  have hK_eq : K a₂ = deriv (deriv (phiTransfer d a₂ a₁)) y₁ := by
    dsimp only [K]
    rw [partial2_eq_deriv ((contDiffAt_partial2_infty (hF_cd a₂ y₁ hy₁)).differentiableAt (by simp))]
    have hev : (fun t => partial2 F (a₂, t)) =ᶠ[𝓝 y₁] deriv (phiTransfer d a₂ a₁) := by
      filter_upwards [Ioi_mem_nhds hy₁] with t ht
      exact partial2_eq_deriv ((hF_cd a₂ t ht).differentiableAt (by simp))
    exact hev.deriv_eq
  rw [← hJ_eq, ← hK_eq]
  exact ⟨hJ_a2_gt, hK_a2_neg⟩

/-! ### Proof of Theorem 1(1) -/

/-- **Theorem 1(1):** For `‖μ₁‖² < ‖μ₂‖²`, the rearrangement transfer map `ψ_{μ₂, μ₁}` is
real-analytic (`ContDiffOn ℝ ⊤`), strictly increasing, and strictly convex with strictly positive
second derivative on `(0, r_{μ₁}^*)`. -/
theorem theorem_1_part1 {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    {μ₁ μ₂ : Fin d → ℝ} (hμ : normSq μ₁ < normSq μ₂) :
    ContDiffOn ℝ ⊤ (transferMap d σ ρ μ₂ μ₁) (Ioo 0 (densityPeak d σ ρ μ₁)) ∧
    StrictMonoOn (transferMap d σ ρ μ₂ μ₁) (Ioo 0 (densityPeak d σ ρ μ₁)) ∧
    StrictConvexOn ℝ (Ioo 0 (densityPeak d σ ρ μ₁)) (transferMap d σ ρ μ₂ μ₁) ∧
    ∀ x ∈ Ioo 0 (densityPeak d σ ρ μ₁),
      0 < deriv (deriv (transferMap d σ ρ μ₂ μ₁)) x := by
  let a₁ : ℝ := Real.sqrt (normSq μ₁) * proposalStd σ ρ / σ ^ 2
  let a₂ : ℝ := Real.sqrt (normSq μ₂) * proposalStd σ ρ / σ ^ 2
  have hsP : 0 < proposalStd σ ρ := proposalStd_pos hσ hρ
  have hlam : 0 < snrRatio σ ρ := snrRatio_pos hσ hρ
  have ha₁ : 0 ≤ a₁ := by dsimp [a₁]; positivity
  have ha : a₁ < a₂ := by
    dsimp only [a₁, a₂]
    have hsqrt : Real.sqrt (normSq μ₁) < Real.sqrt (normSq μ₂) :=
      Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _) hμ
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hsqrt hsP) (sq_pos_of_pos hσ)
  let α : ℝ := snrRatio σ ρ / 2
  have hα : 0 < α := half_pos hlam
  let r₁ : ℝ := densityPeak d σ ρ μ₁
  let r₂ : ℝ := densityPeak d σ ρ μ₂
  have hr₁ : 0 < r₁ := densityPeak_pos d hσ hρ μ₁
  have hr₂ : 0 < r₂ := densityPeak_pos d hσ hρ μ₂
  let y₁ : ℝ → ℝ := fun x => (2 / snrRatio σ ρ) * Real.log (r₁ / x)
  have hy₁_pos : ∀ x ∈ Ioo 0 r₁, 0 < y₁ x := by
    intro x hx
    dsimp only [y₁]
    have hgt : 1 < r₁ / x := (one_lt_div hx.1).mpr hx.2
    exact mul_pos (by positivity) (Real.log_pos hgt)
  have hpsi_eq : ∀ x ∈ Ioo 0 r₁,
      transferMap d σ ρ μ₂ μ₁ x = r₂ * Real.exp (-α * phiTransfer d a₂ a₁ (y₁ x)) := by
    intro x hx
    unfold transferMap rearrangement phiTransfer
    rw [radiusInv_eq_stdBallRadius hd hσ hρ μ₂,
      ballMass_eq_stdBallMass hd hσ hρ μ₁]
  -- Smoothness ContDiffOn ℝ ⊤ on Ioo 0 r₁
  have hcd : ContDiffOn ℝ ⊤ (transferMap d σ ρ μ₂ μ₁) (Ioo 0 r₁) := by
    intro x hx
    have hy_cd : ContDiffAt ℝ ⊤ y₁ x := by
      dsimp only [y₁]
      exact contDiffAt_const.mul ((Real.contDiffAt_log.mpr (div_pos hr₁ hx.1).ne').comp x
        (contDiffAt_const.div contDiffAt_id hx.1.ne'))
    have hphi_cd : ContDiffAt ℝ ⊤ (phiTransfer d a₂ a₁) (y₁ x) :=
      contDiffAt_phiTransfer hd a₂ a₁ (hy₁_pos x hx)
    have hcomp_cd : ContDiffAt ℝ ⊤ (fun t => r₂ * Real.exp (-α * phiTransfer d a₂ a₁ (y₁ t))) x :=
      contDiffAt_const.mul (Real.contDiff_exp.contDiffAt.comp x
        (contDiffAt_const.mul (hphi_cd.comp x hy_cd)))
    have hev : transferMap d σ ρ μ₂ μ₁ =ᶠ[𝓝 x]
        fun t => r₂ * Real.exp (-α * phiTransfer d a₂ a₁ (y₁ t)) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) hpsi_eq
    exact (hcomp_cd.congr_of_eventuallyEq hev).contDiffWithinAt
  -- Explicit first and second derivatives on Ioo 0 r₁
  have hy₁_deriv : ∀ x ∈ Ioo 0 r₁, HasDerivAt y₁ (-(1 / (α * x))) x := by
    intro x hx
    have hlog : HasDerivAt (fun t => Real.log (r₁ / t)) (-(1 / x)) x := by
      have hdiv0 := (hasDerivAt_const x r₁).div (hasDerivAt_id x) hx.1.ne'
      have hdiv : HasDerivAt (fun t => r₁ / t) (-(r₁ / x ^ 2)) x :=
        hdiv0.congr_deriv (by simp; ring)
      have h := hdiv.log (div_pos hr₁ hx.1).ne'
      exact h.congr_deriv (by field_simp [hr₁.ne', hx.1.ne'])
    have h := hlog.const_mul (2 / snrRatio σ ρ)
    exact h.congr_deriv (by dsimp only [α]; field_simp [hlam.ne', hx.1.ne'])
  have hpsi_deriv1 : ∀ x ∈ Ioo 0 r₁,
      HasDerivAt (transferMap d σ ρ μ₂ μ₁)
        (transferMap d σ ρ μ₂ μ₁ x * (deriv (phiTransfer d a₂ a₁) (y₁ x) / x)) x := by
    intro x hx
    have hphi_d : HasDerivAt (phiTransfer d a₂ a₁) (deriv (phiTransfer d a₂ a₁) (y₁ x)) (y₁ x) :=
      ((contDiffAt_phiTransfer hd a₂ a₁ (hy₁_pos x hx)).differentiableAt (by simp)).hasDerivAt
    have hexp_d0 := ((((hphi_d.comp x (hy₁_deriv x hx)).const_mul (-α)).exp).const_mul r₂)
    have hexp_d : HasDerivAt (fun t => r₂ * Real.exp (-α * phiTransfer d a₂ a₁ (y₁ t)))
        (r₂ * Real.exp (-α * phiTransfer d a₂ a₁ (y₁ x)) *
          (-α * (deriv (phiTransfer d a₂ a₁) (y₁ x) * (-(1 / (α * x)))))) x :=
      hexp_d0.congr_deriv (by dsimp only [Function.comp_apply]; ring)
    have hev : transferMap d σ ρ μ₂ μ₁ =ᶠ[𝓝 x]
        fun t => r₂ * Real.exp (-α * phiTransfer d a₂ a₁ (y₁ t)) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) hpsi_eq
    have h := hexp_d.congr_of_eventuallyEq hev
    rw [← hpsi_eq x hx] at h
    exact h.congr_deriv (by field_simp [hα.ne', hx.1.ne'])
  have hpsi_pos : ∀ x ∈ Ioo 0 r₁, 0 < transferMap d σ ρ μ₂ μ₁ x := by
    intro x hx
    rw [hpsi_eq x hx]; positivity
  have hderiv1_pos : ∀ x ∈ Ioo 0 r₁, 0 < deriv (transferMap d σ ρ μ₂ μ₁) x := by
    intro x hx
    rw [(hpsi_deriv1 x hx).deriv]
    have hb := (phiTransfer_deriv_bounds hd ha₁ ha (hy₁_pos x hx)).1
    exact mul_pos (hpsi_pos x hx) (div_pos (by linarith) hx.1)
  have hderiv2_pos : ∀ x ∈ Ioo 0 r₁, 0 < deriv (deriv (transferMap d σ ρ μ₂ μ₁)) x := by
    intro x hx
    have hphi_cd : ContDiffOn ℝ ⊤ (phiTransfer d a₂ a₁) (Ioi 0) :=
      fun t ht => (contDiffAt_phiTransfer hd a₂ a₁ ht).contDiffWithinAt
    have hphi'_cd : ContDiffOn ℝ ⊤ (deriv (phiTransfer d a₂ a₁)) (Ioi 0) :=
      hphi_cd.deriv_of_isOpen isOpen_Ioi le_top
    have hphi'_d : HasDerivAt (deriv (phiTransfer d a₂ a₁))
        (deriv (deriv (phiTransfer d a₂ a₁)) (y₁ x)) (y₁ x) :=
      ((hphi'_cd.contDiffAt (Ioi_mem_nhds (hy₁_pos x hx))).differentiableAt (by simp)).hasDerivAt
    have hcomp_d : HasDerivAt (fun t => deriv (phiTransfer d a₂ a₁) (y₁ t) / t)
        (((deriv (deriv (phiTransfer d a₂ a₁)) (y₁ x) * (-(1 / (α * x)))) * x -
          deriv (phiTransfer d a₂ a₁) (y₁ x) * 1) / x ^ 2) x :=
      (hphi'_d.comp x (hy₁_deriv x hx)).div (hasDerivAt_id x) hx.1.ne'
    have hmul := (hpsi_deriv1 x hx).mul hcomp_d
    have hev : deriv (transferMap d σ ρ μ₂ μ₁) =ᶠ[𝓝 x]
        fun t => transferMap d σ ρ μ₂ μ₁ t * (deriv (phiTransfer d a₂ a₁) (y₁ t) / t) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht => (hpsi_deriv1 t ht).deriv
    rw [(hmul.congr_of_eventuallyEq hev).deriv]
    have hb := phiTransfer_deriv_bounds hd ha₁ ha (hy₁_pos x hx)
    have hterm :
        transferMap d σ ρ μ₂ μ₁ x * (deriv (phiTransfer d a₂ a₁) (y₁ x) / x) *
          (deriv (phiTransfer d a₂ a₁) (y₁ x) / x) +
        transferMap d σ ρ μ₂ μ₁ x *
          ((deriv (deriv (phiTransfer d a₂ a₁)) (y₁ x) * -(1 / (α * x)) * x -
            deriv (phiTransfer d a₂ a₁) (y₁ x) * 1) / x ^ 2) =
        (transferMap d σ ρ μ₂ μ₁ x / x ^ 2) *
          (deriv (phiTransfer d a₂ a₁) (y₁ x) * (deriv (phiTransfer d a₂ a₁) (y₁ x) - 1) -
            (1 / α) * deriv (deriv (phiTransfer d a₂ a₁)) (y₁ x)) := by
      field_simp [hα.ne', hx.1.ne']
      ring
    rw [hterm]
    have hp1 : 0 < transferMap d σ ρ μ₂ μ₁ x / x ^ 2 := div_pos (hpsi_pos x hx) (sq_pos_of_pos hx.1)
    have hp2 : 0 < deriv (phiTransfer d a₂ a₁) (y₁ x) * (deriv (phiTransfer d a₂ a₁) (y₁ x) - 1) :=
      mul_pos (by linarith [hb.1]) (by linarith [hb.1])
    have hp3 : 0 < -(1 / α) * deriv (deriv (phiTransfer d a₂ a₁)) (y₁ x) :=
      mul_pos_of_neg_of_neg (neg_lt_zero.mpr (one_div_pos.mpr hα)) hb.2
    nlinarith
  have hmono : StrictMonoOn (transferMap d σ ρ μ₂ μ₁) (Ioo 0 r₁) :=
    strictMonoOn_of_deriv_pos (convex_Ioo 0 r₁) hcd.continuousOn fun x hx =>
      hderiv1_pos x (interior_subset hx)
  have hconv : StrictConvexOn ℝ (Ioo 0 r₁) (transferMap d σ ρ μ₂ μ₁) :=
    strictConvexOn_of_deriv2_pos' (convex_Ioo 0 r₁) hcd.continuousOn hderiv2_pos
  exact ⟨hcd, hmono, hconv, hderiv2_pos⟩

/-- **L5 (Lemma 5):** Complete assembly of the spherical MGF ODE and Riccati concavity. The formula
`M_d(z) = E[e^{zT}]` in L5 is `sphMGF_eq_average_sphere`. -/
theorem lemma_5_spherical_mgf_riccati_proved
    (d : ℕ) (hd : 1 ≤ d) :
    (∀ z : ℝ, 0 < z →
      deriv (deriv (sphMGF d)) z + ((d : ℝ) - 1) / z * deriv (sphMGF d) z = sphMGF d z) ∧
    (sphW d 0 = 0 ∧
      (∀ z : ℝ, sphW d (z ^ 2) = z * (deriv (sphMGF d) z / sphMGF d z)) ∧
      ContDiffOn ℝ ⊤ (fun x => sphF2 d x / sphF1 d x) (Set.Ici 0) ∧
      sphF2 d 0 / sphF1 d 0 = 1 / (d : ℝ) ∧
      deriv (sphW d) 0 = 1 / (d : ℝ) ∧
      deriv (deriv (sphW d)) 0 = -2 / ((d : ℝ) ^ 2 * ((d : ℝ) + 2)) ∧
      ∀ x : ℝ, 0 ≤ x →
        2 * x * deriv (sphW d) x = x - ((d : ℝ) - 2) * sphW d x - (sphW d x) ^ 2) ∧
    (∀ x : ℝ, 0 < x →
      0 < sphW d x ∧ 0 < deriv (sphW d) x ∧ deriv (deriv (sphW d)) x < 0) := by
  have hf20 : sphF2 d 0 = 1 / (d : ℝ) := by
    unfold sphF2
    rw [tsum_eq_single 0]
    · simp [sphCoeff_succ, sphCoeff_zero]
    · intro n hn; simp [zero_pow hn]
  refine ⟨fun z hz => sphMGF_ode hd hz.ne',
    ⟨sphW_zero d,
     sphW_sq hd,
     (contDiff_sphF2 hd).contDiffOn.div (contDiff_sphF1 hd).contDiffOn
       (fun _ hx => (sphF1_pos hd hx).ne'),
     by rw [hf20, sphF1_zero d, div_one],
     deriv_sphW_zero hd,
     deriv2_sphW_zero hd,
     fun _ hx => sphW_riccati hd hx⟩,
    fun _ hx => ⟨sphW_pos hd hx, deriv_sphW_pos hd hx.le, deriv2_sphW_neg hd hx.le⟩⟩

/-- **L6 (Lemma 6):** Complete assembly of the exact radius flow and squared-radius concavity. -/
theorem lemma_6_radius_flow_and_concavity_proved
    (d : ℕ) (hd : 1 ≤ d) :
    ((∀ a : ℝ,
        StrictMonoOn (stdBallMass d a) (Set.Ioi 0) ∧
        ContDiffOn ℝ ⊤ (stdBallMass d a) (Set.Ioi 0) ∧
        Set.BijOn (stdBallMass d a) (Set.Ioi 0) (Set.Ioo 0 1) ∧
        (∀ R : ℝ, 0 < R → stdBallRadius d a (stdBallMass d a R) = R) ∧
        (∀ u ∈ Set.Ioo (0 : ℝ) 1,
          0 < stdBallRadius d a u ∧ stdBallMass d a (stdBallRadius d a u) = u)) ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => stdBallRadius d p.1 p.2)
        (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) ∧
      ∀ (a : ℝ) (u : ℝ), u ∈ Set.Ioo (0 : ℝ) 1 →
        HasDerivAt (fun x => stdBallRadius d x u)
          (deriv (sphMGF d) (a * stdBallRadius d a u) / sphMGF d (a * stdBallRadius d a u)) a) ∧
    (∀ a₁ a₂ : ℝ, 0 ≤ a₁ → a₁ < a₂ →
      ContDiffOn ℝ ⊤ (phiTransfer d a₂ a₁) (Set.Ioi 0) ∧
      ∀ y₁ : ℝ, 0 < y₁ →
        1 < deriv (phiTransfer d a₂ a₁) y₁ ∧
        deriv (deriv (phiTransfer d a₂ a₁)) y₁ < 0) := by
  refine ⟨⟨fun a => ?_,
    fun p hp => (contDiffAt_stdBallRadius_twoVar hd p.1 hp.2).contDiffWithinAt,
    fun a _ hu => hasDerivAt_stdBallRadius_a hd a hu⟩,
    fun a₁ a₂ ha₁ ha =>
      ⟨fun _ hy₁ => (contDiffAt_phiTransfer hd a₂ a₁ hy₁).contDiffWithinAt,
       fun _ hy₁ => phiTransfer_deriv_bounds hd ha₁ ha hy₁⟩⟩
  have hmono : StrictMonoOn (stdBallMass d a) (Set.Ioi 0) :=
    (stdBallMass_strictMonoOn hd a).mono Set.Ioi_subset_Ici_self
  refine ⟨hmono,
    fun _ hR => (contDiffAt_stdBallMass_oneVar hd a hR).contDiffWithinAt,
    ⟨fun _ hR => stdBallMass_mem_Ioo hd a hR,
     hmono.injOn,
     fun _ hu => by
       rcases exists_stdBallMass_eq hd a hu with ⟨R, hR, rfl⟩
       exact ⟨R, hR, rfl⟩⟩,
    fun _ hR => stdBallRadius_stdBallMass hd a hR.le,
    fun _ hu => ⟨stdBallRadius_pos hd a hu, stdBallMass_stdBallRadius hd a hu⟩⟩

end GaussianAGRS
