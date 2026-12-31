/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GaussianAGRS.RadialIntegral
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The power series `sphMGF` is the moment generating function of a uniform point on the sphere

For `d ≥ 1`, let `T` be the first coordinate of a point of the unit sphere of `ℝ^d`, drawn from the
normalized surface measure. This file proves (1.2) of the written proof: `E[T^{2n}] = sphCoeff d n`,
the odd moments of `T` vanish, and `sphMGF d z = E[e^{zT}]` for every real `z`.

The moments come from the integral of `x₁^n e^{-‖x‖²/2}` over `ℝ^d`, taken once in polar coordinates
and once as a product of integrals over the coordinates.
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory Set Metric

namespace GaussianAGRS

/-- The radial integrals of the moment computation. -/
private noncomputable def halfMoment (k : ℕ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ k * Real.exp (-r ^ 2 / 2)

private lemma halfMoment_eq (k : ℕ) :
    halfMoment k = (1 / 2 : ℝ) ^ (-((k : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((k : ℝ) + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (k : ℝ)) (b := 1 / 2)
    (by norm_num) (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
                      linarith) (by norm_num)
  rw [← h, halfMoment]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  simp only [Real.rpow_natCast, Real.rpow_two]
  congr 2; ring

private lemma halfMoment_pos (k : ℕ) : 0 < halfMoment k := by
  rw [halfMoment_eq]
  have : 0 < Real.Gamma (((k : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

private lemma halfMoment_add_two (k : ℕ) : halfMoment (k + 2) = ((k : ℝ) + 1) * halfMoment k := by
  have hs : (0 : ℝ) < ((k : ℝ) + 1) / 2 := by positivity
  rw [halfMoment_eq, halfMoment_eq]
  have h1 : (((k + 2 : ℕ) : ℝ) + 1) / 2 = ((k : ℝ) + 1) / 2 + 1 := by push_cast; ring
  have h2 : -(((k + 2 : ℕ) : ℝ) + 1) / 2 = -((k : ℝ) + 1) / 2 + (-1) := by push_cast; ring
  rw [h1, h2, Real.Gamma_add_one hs.ne', Real.rpow_add (by norm_num), Real.rpow_neg_one]
  ring

/-- Polar coordinates for the Gaussian moments of one coordinate. -/
private lemma integral_coord_pow_polar {d : ℕ} (i : Fin d) (n : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin d), x i ^ n * Real.exp (-‖x‖ ^ 2 / 2) =
      (∫ s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, s.1 i ^ n
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) * halfMoment (d - 1 + n) := by
  have : Nonempty (Fin d) := ⟨i⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  set μ : Measure (EuclideanSpace ℝ (Fin d)) := volume
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  calc
    ∫ x, x i ^ n * Real.exp (-‖x‖ ^ 2 / 2) ∂μ
        = ∫ x : ({(0)}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
            x.1 i ^ n * Real.exp (-‖x.1‖ ^ 2 / 2) ∂(μ.comap (↑)) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl
        fun x : EuclideanSpace ℝ (Fin d) => x i ^ n * Real.exp (-‖x‖ ^ 2 / 2),
        restrict_compl_singleton]
    _ = ∫ p, p.1.1 i ^ n * (p.2.1 ^ n * Real.exp (-p.2.1 ^ 2 / 2))
          ∂μ.toSphere.prod (.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1)) := by
      rw [← μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
        (Homeomorph.measurableEmbedding _)
        (fun p => p.1.1 i ^ n * (p.2.1 ^ n * Real.exp (-p.2.1 ^ 2 / 2)))]
      refine integral_congr_ae (.of_forall fun x => ?_)
      have hx : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.mpr x.2
      simp only [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe,
        PiLp.smul_apply, smul_eq_mul]
      rw [mul_pow, inv_pow]
      field_simp
    _ = (∫ s, s.1 i ^ n ∂μ.toSphere) *
          ∫ r : Ioi (0 : ℝ), r.1 ^ n * Real.exp (-r.1 ^ 2 / 2)
            ∂.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1) :=
      integral_prod_mul (fun s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => s.1 i ^ n)
        (fun r : Ioi (0 : ℝ) => r.1 ^ n * Real.exp (-r.1 ^ 2 / 2))
    _ = _ := by
      congr 1
      rw [hdim, halfMoment]
      simp only [Measure.volumeIoiPow, ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul,
        integral_subtype_comap measurableSet_Ioi
          fun a : ℝ => Real.toNNReal (a ^ (d - 1)) • (a ^ n * Real.exp (-a ^ 2 / 2)),
        setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_]
      · simp only [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hx) _), smul_eq_mul]
        rw [pow_add, mul_assoc]
      · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-- The same integral as a product over the coordinates. -/
private lemma integral_coord_pow_prod {d : ℕ} (i : Fin d) (n : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin d), x i ^ n * Real.exp (-‖x‖ ^ 2 / 2) =
      (∫ y : ℝ, y ^ n * Real.exp (-y ^ 2 / 2)) *
        (∫ y : ℝ, Real.exp (-y ^ 2 / 2)) ^ (d - 1) := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have hpt : ∀ x : Fin d → ℝ,
      (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) i ^ n *
          Real.exp (-‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ ^ 2 / 2) =
        ∏ j, (if j = i then x j ^ n else 1) * Real.exp (-x j ^ 2 / 2) := by
    intro x
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i),
      ← Real.exp_sum, EuclideanSpace.real_norm_sq_eq]
    congr 2
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  simp_rw [hpt]
  rw [integral_fintype_prod_volume_eq_prod
    (fun j y => (if j = i then y ^ n else 1) * Real.exp (-y ^ 2 / 2)),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · have hj : ∀ j ∈ Finset.univ.erase i,
        ∫ y : ℝ, (if j = i then y ^ n else 1) * Real.exp (-y ^ 2 / 2) =
          ∫ y : ℝ, Real.exp (-y ^ 2 / 2) := fun j hj => by
      simp only [ite_eq_right (Finset.ne_of_mem_erase hj), one_mul]
    rw [Finset.prod_congr rfl hj, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]

private lemma integral_pow_even (n : ℕ) :
    ∫ y : ℝ, y ^ (2 * n) * Real.exp (-y ^ 2 / 2) = 2 * halfMoment (2 * n) := by
  rw [halfMoment, ← integral_comp_abs (f := fun y => y ^ (2 * n) * Real.exp (-y ^ 2 / 2))]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [pow_mul, sq_abs]

private lemma integral_pow_odd (n : ℕ) :
    ∫ y : ℝ, y ^ (2 * n + 1) * Real.exp (-y ^ 2 / 2) = 0 := by
  have h := integral_neg_eq_self (fun y : ℝ => y ^ (2 * n + 1) * Real.exp (-y ^ 2 / 2)) volume
  have h2 : ∀ y : ℝ, (-y) ^ (2 * n + 1) * Real.exp (-(-y) ^ 2 / 2) =
      -(y ^ (2 * n + 1) * Real.exp (-y ^ 2 / 2)) := fun y => by
    rw [Odd.neg_pow ⟨n, rfl⟩, neg_sq, neg_mul]
  simp_rw [h2, integral_neg] at h
  linarith

/-- The odd half of (1.2): it leaves only the even powers of `z` in `E[e^{zT}]`. -/
theorem integral_sphere_coord_pow_odd {d : ℕ} (i : Fin d) (n : ℕ) :
    ∫ s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, s.1 i ^ (2 * n + 1)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere = 0 := by
  have h := integral_coord_pow_polar i (2 * n + 1)
  rw [integral_coord_pow_prod, integral_pow_odd, zero_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (halfMoment_pos _).ne'

/-- The even moments in (1.2), before division by the area of the sphere. -/
theorem integral_sphere_coord_pow_even {d : ℕ} (hd : 1 ≤ d) (i : Fin d) (n : ℕ) :
    ∫ s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, s.1 i ^ (2 * n)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere =
      sphCoeff d n * (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ := by
  have key : ∀ m : ℕ, (∫ s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, s.1 i ^ (2 * m)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) * halfMoment (d - 1 + 2 * m) =
      2 * halfMoment (2 * m) * (∫ y : ℝ, Real.exp (-y ^ 2 / 2)) ^ (d - 1) := fun m => by
    rw [← integral_coord_pow_polar, integral_coord_pow_prod, integral_pow_even]
  induction n with
  | zero => simp [sphCoeff_zero]
  | succ n ih =>
    have h1 := key (n + 1)
    have h0 := key n
    rw [ih] at h0
    have e1 : d - 1 + 2 * (n + 1) = (d - 1 + 2 * n) + 2 := by ring
    have e2 : 2 * (n + 1) = 2 * n + 2 := by ring
    have hc : ((d - 1 + 2 * n : ℕ) : ℝ) + 1 = (d : ℝ) + 2 * n := by
      push_cast [Nat.cast_sub hd]; ring
    rw [e1, halfMoment_add_two, hc] at h1
    rw [show halfMoment (2 * (n + 1)) = ((2 * n : ℕ) + 1 : ℝ) * halfMoment (2 * n) by
      rw [e2, halfMoment_add_two]] at h1
    have hG := halfMoment_pos (d - 1 + 2 * n)
    have hdn : (0 : ℝ) < (d : ℝ) + 2 * n := by positivity
    rw [sphCoeff_succ]
    refine mul_right_cancel₀ (mul_pos hdn hG).ne' ?_
    set A := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ
    set G := halfMoment (d - 1 + 2 * n)
    have hcancel : sphCoeff d n * ((2 * (n : ℝ) + 1) / ((d : ℝ) + 2 * n)) * A *
        (((d : ℝ) + 2 * n) * G) = (2 * (n : ℝ) + 1) * (sphCoeff d n * A * G) := by
      field_simp
    rw [h1, hcancel, h0]
    push_cast
    ring

/-- The surface measure that normalizes `E[e^{zT}]` is not zero. -/
lemma toSphere_real_univ_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  have : NeZero (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere :=
    ⟨Measure.toSphere_ne_zero _⟩
  exact measureReal_univ_pos

/-- **Equation (1.2).** For `d ≥ 1` and every real `z`, `e^{zT}` is integrable for the surface
measure of the unit sphere, and the power series `sphMGF d z` is its mean `E[e^{zT}]`, where `T` is a
coordinate of a uniform point on the sphere. -/
theorem sphMGF_eq_average_sphere {d : ℕ} (hd : 1 ≤ d) (i : Fin d) (z : ℝ) :
    Integrable (fun s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => Real.exp (z * s.1 i))
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere ∧
      sphMGF d z = ⨍ s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, Real.exp (z * s.1 i)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  set σ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
  have hcoord : Continuous fun s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => s.1 i :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp
      continuous_subtype_val
  have habs : ∀ s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, |s.1 i| ≤ 1 := fun s => by
    have h := PiLp.norm_apply_le s.1 i
    rwa [norm_eq_of_mem_sphere s, Real.norm_eq_abs] at h
  have hint : Integrable (fun s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      Real.exp (z * s.1 i)) σ := by
    refine Integrable.of_bound (C := Real.exp |z|)
      (Real.continuous_exp.comp (continuous_const.mul hcoord)).aestronglyMeasurable
      (.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg z) (habs s)
  refine ⟨hint, ?_⟩
  have hsum : HasSum (fun k : ℕ => ∫ s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (z * s.1 i) ^ k / (k.factorial : ℝ) ∂σ) (∫ s, Real.exp (z * s.1 i) ∂σ) := by
    refine hasSum_integral_of_dominated_convergence (fun k _ => |z| ^ k / (k.factorial : ℝ))
      (fun k => (((continuous_const.mul hcoord).pow k).div_const _).aestronglyMeasurable)
      (fun k => .of_forall fun s => ?_) (.of_forall fun _ => Real.summable_pow_div_factorial |z|)
      (integrable_const _) (.of_forall fun s => ?_)
    · rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, Nat.abs_cast]
      gcongr
      exact mul_le_of_le_one_right (abs_nonneg z) (habs s)
    · rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (z * s.1 i)
  have hterm : ∀ k : ℕ, ∫ s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (z * s.1 i) ^ k / (k.factorial : ℝ) ∂σ =
        z ^ k / (k.factorial : ℝ) * ∫ s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          s.1 i ^ k ∂σ := fun k => by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [mul_pow]; ring
  have hinj : Function.Injective fun n : ℕ => 2 * n := fun a b h => by
    simpa using h
  rw [← hinj.hasSum_iff (fun k hk => by
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · exact absurd ⟨m, rfl⟩ hk
    · rw [hterm, integral_sphere_coord_pow_odd i m, mul_zero])] at hsum
  have hA : 0 < σ.real univ := toSphere_real_univ_pos hd
  have hev : ∀ n : ℕ, ∫ s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, s.1 i ^ (2 * n) ∂σ =
      sphCoeff d n * σ.real univ := integral_sphere_coord_pow_even hd i
  rw [average_eq, smul_eq_mul, ← hsum.tsum_eq, ← tsum_mul_left, sphMGF]
  refine tsum_congr fun n => ?_
  simp only [Function.comp_apply]
  rw [hterm, hev n]
  field_simp

end GaussianAGRS
