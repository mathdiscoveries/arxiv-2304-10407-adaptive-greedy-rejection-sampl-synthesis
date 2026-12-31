/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GaussianAGRS.IteratedLog

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: Bounded Marginal Index Entropy, Exact Excess Decomposition, and Ideal Bound-Mass Cost

Proves:
1. **Theorem 4(1):** 1D concentration of `K` around `J(t)`: `E[(J(t) - K)_+ | μ] < 6` and
   `E[(K - J(t))_+ | μ] < m²/ln 3 + 5.6` with `m² = μ²/(σ² + ρ²)`, and, averaged over the prior
   `μ ~ N(0, σ²)`, `E[|K - J(t)|] < 12.6` uniformly in `σ, ρ > 0`.
2. **Theorem 4(2):** Translation-invariant two-sided geometric Gibbs bound `H[K] < 4.3` in 1D and
   uniform `sSup < 4.3` over all `σ > 0, ρ > 0`.
3. **Theorem 4(3):** Exact pointwise 3-term and Gaussian-prior 4-term nonnegative excess
   decomposition in EVERY dimension `d ≥ 1`.
4. **Theorem 4(4):** Pointwise, prior-averaged, and sharpened combined ideal bound-mass bounds
   in 1D: `I < H[K] + E[-ln P(B_K)] < I + 9.8`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace GaussianAGRS

/-! ### Elementary Entropy and Divergence Helpers (Eq. 4.1) -/

/-- Gibbs cross-entropy inequality: `p ln(p / q) + q - p ≥ 0` for `p, q > 0`,
equivalently `-p ln p ≤ -p ln q + q - p`. -/
lemma neg_mul_log_le_cross {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    -p * Real.log p ≤ -p * Real.log q + q - p := by
  have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at h
  have hmul := mul_le_mul_of_nonneg_left h hp.le
  have hsimp : p * (q / p - 1) = q - p := by field_simp [hp.ne']
  linarith

/-- One-sided geometric Gibbs entropy bound (Eq. 4.1):
if `p : ℕ → ℝ` has `p j ≥ 0`, `∑' j, p j = 1`, and finite mean `M = ∑' j, (j + 1) * p j`,
then `Summable (fun j => -p j * log (p j))` and `∑' j, -p j * log (p j) ≤ log M + 1`. -/
lemma entropy_le_log_mean_add_one {p : ℕ → ℝ} (hp_nn : ∀ j, 0 ≤ p j)
    (hp_sum : HasSum p 1) (hp_mean : Summable fun j : ℕ => ((j + 1 : ℕ) : ℝ) * p j) :
    Summable (fun j : ℕ => if p j ≤ 0 then 0 else -p j * Real.log (p j)) ∧
    (∑' j : ℕ, if p j ≤ 0 then 0 else -p j * Real.log (p j)) ≤
      Real.log (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * p j) + 1 := by
  set M : ℝ := ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * p j
  have hp_le1 : ∀ j, p j ≤ 1 := fun j => by
    rw [← hp_sum.tsum_eq]
    exact hp_sum.summable.le_tsum j fun i _ => hp_nn i
  have hM_ge1 : 1 ≤ M := by
    rw [← hp_sum.tsum_eq]
    refine hp_sum.summable.tsum_le_tsum (fun j => ?_) hp_mean
    have h1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    nlinarith [hp_nn j]
  have hterm_nn : ∀ j, 0 ≤ (if p j ≤ 0 then 0 else -p j * Real.log (p j)) := fun j => by
    split_ifs with h
    · exact le_rfl
    · have hp : 0 < p j := not_le.mp h
      have hlog : Real.log (p j) ≤ 0 := Real.log_nonpos hp.le (hp_le1 j)
      nlinarith
  by_cases hM1 : M = 1
  · -- Degenerate at j = 0: p j = 0 for all j ≥ 1, p 0 = 1
    have hp_zero : ∀ j : ℕ, 1 ≤ j → p j = 0 := by
      intro j hj
      by_contra hne
      have hpj : 0 < p j := lt_of_le_of_ne (hp_nn j) (Ne.symm hne)
      have hdiff : Summable fun i : ℕ => (((i + 1 : ℕ) : ℝ) - 1) * p i :=
        (hp_mean.sub hp_sum.summable).congr fun i => by ring
      have hsum_diff : (∑' i : ℕ, (((i + 1 : ℕ) : ℝ) - 1) * p i) = M - 1 := by
        have hrew : (fun i : ℕ => (((i + 1 : ℕ) : ℝ) - 1) * p i) =
            fun i => ((i + 1 : ℕ) : ℝ) * p i - p i := by ext i; ring
        rw [hrew, hp_mean.tsum_sub hp_sum.summable, hp_sum.tsum_eq]
      have hge : (((j + 1 : ℕ) : ℝ) - 1) * p j ≤ M - 1 := by
        rw [← hsum_diff]
        exact hdiff.le_tsum j fun i _ => mul_nonneg (by
          have h1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
          linarith) (hp_nn i)
      have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) - 1 := by
        have : 2 ≤ j + 1 := by omega
        have : (2 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      nlinarith
    have hp0 : p 0 = 1 := by
      rw [← hp_sum.tsum_eq, tsum_eq_single 0 fun j hj => hp_zero j (Nat.pos_of_ne_zero hj)]
    have hall0 : ∀ j : ℕ, (if p j ≤ 0 then 0 else -p j * Real.log (p j)) = 0 := fun j => by
      cases j with
      | zero => simp [hp0]
      | succ m => simp [hp_zero (m + 1) (Nat.succ_pos m)]
    simp_rw [hall0, hM1, Real.log_one, zero_add]
    exact ⟨summable_zero, by norm_num⟩
  · have hM_gt1 : 1 < M := lt_of_le_of_ne hM_ge1 (Ne.symm hM1)
    set r : ℝ := 1 - 1 / M
    have hr0 : 0 < r := by dsimp [r]; rw [sub_pos, div_lt_one (by linarith)]; exact hM_gt1
    have hr1 : r < 1 := by dsimp [r]; linarith [div_pos one_pos (by linarith : 0 < M)]
    let q : ℕ → ℝ := fun j => (1 / M) * r ^ j
    have hq_pos : ∀ j, 0 < q j := fun j => mul_pos (div_pos one_pos (by linarith)) (pow_pos hr0 j)
    have hq_sum : HasSum q 1 := by
      have h := hasSum_geometric_of_lt_one hr0.le hr1
      have hmul := h.mul_left (1 / M)
      have hval : (1 / M) * (1 - r)⁻¹ = 1 := by
        dsimp [r]; field_simp [(by linarith : M ≠ 0)]; ring
      rwa [hval] at hmul
    have hcross_le : ∀ j : ℕ,
        (if p j ≤ 0 then 0 else -p j * Real.log (p j)) ≤
          Real.log M * p j + (-Real.log r) * ((j : ℝ) * p j) + q j - p j := by
      intro j
      have hlogq : -Real.log (q j) = Real.log M + (j : ℝ) * (-Real.log r) := by
        dsimp only [q]
        rw [Real.log_mul (div_pos one_pos (by linarith)).ne' (pow_pos hr0 j).ne',
          Real.log_div one_ne_zero (by linarith), Real.log_one, zero_sub, Real.log_pow]
        ring
      by_cases hp : p j ≤ 0
      · have hp0 : p j = 0 := le_antisymm hp (hp_nn j)
        simp only [hp, ↓reduceIte]
        simp only [hp0, mul_zero, zero_add, add_zero, sub_zero]
        exact (hq_pos j).le
      · simp only [hp, ↓reduceIte]
        have hgibbs := neg_mul_log_le_cross (not_le.mp hp) (hq_pos j)
        have hrew : -p j * Real.log (q j) = p j * (-Real.log (q j)) := by ring
        rw [hrew, hlogq] at hgibbs
        linarith
    have hj_summ : Summable fun j : ℕ => (j : ℝ) * p j := by
      have hsub : (fun j : ℕ => (j : ℝ) * p j) = fun j => ((j + 1 : ℕ) : ℝ) * p j - p j := by
        ext j; push_cast; ring
      rw [hsub]; exact hp_mean.sub hp_sum.summable
    have hrhs_summ : Summable fun j : ℕ =>
        Real.log M * p j + (-Real.log r) * ((j : ℝ) * p j) + q j - p j :=
      (((hp_sum.summable.mul_left _).add (hj_summ.mul_left _)).add hq_sum.summable).sub hp_sum.summable
    have hs_ent : Summable fun j : ℕ => if p j ≤ 0 then 0 else -p j * Real.log (p j) :=
      Summable.of_nonneg_of_le hterm_nn hcross_le hrhs_summ
    refine ⟨hs_ent, ?_⟩
    have htsum_le := hs_ent.tsum_le_tsum hcross_le hrhs_summ
    have hrhs_eq : (∑' j : ℕ, (Real.log M * p j + (-Real.log r) * ((j : ℝ) * p j) + q j - p j)) =
        Real.log M + (M - 1) * (-Real.log r) := by
      rw [(((hp_sum.summable.mul_left _).add (hj_summ.mul_left _)).add hq_sum.summable).tsum_sub hp_sum.summable,
        ((hp_sum.summable.mul_left _).add (hj_summ.mul_left _)).tsum_add hq_sum.summable,
        (hp_sum.summable.mul_left _).tsum_add (hj_summ.mul_left _),
        tsum_mul_left, tsum_mul_left, hp_sum.tsum_eq, hq_sum.tsum_eq]
      have hj_sum_val : (∑' j : ℕ, (j : ℝ) * p j) = M - 1 := by
        have hsub : (fun j : ℕ => (j : ℝ) * p j) = fun j => ((j + 1 : ℕ) : ℝ) * p j - p j := by
          ext j; push_cast; ring
        rw [hsub, hp_mean.tsum_sub hp_sum.summable, hp_sum.tsum_eq]
      rw [hj_sum_val]; ring
    have htail_le : (M - 1) * (-Real.log r) ≤ 1 := by
      have hinv : r⁻¹ = 1 + 1 / (M - 1) := by
        dsimp [r]; field_simp [(by linarith : M ≠ 0), (by linarith : M - 1 ≠ 0)]; ring
      have hlog : -Real.log r = Real.log (1 + 1 / (M - 1)) := by
        rw [← Real.log_inv, hinv]
      rw [hlog]
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (M - 1))
      have hmul := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ M - 1)
      have hsimp : (M - 1) * (1 + 1 / (M - 1) - 1) = 1 := by
        field_simp [(by linarith : M - 1 ≠ 0)]; ring
      linarith
    linarith

/-- Uniform positive lower bound `c_* = inf_{n ≥ 0} e^{γ_d n} w_n > 0` for `refMass`. -/
lemma exists_refMass_exp_lower {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    ∃ cstar : ℝ, 0 < cstar ∧ ∀ j : ℕ,
      -Real.log (refMass d σ ρ j) ≤ -Real.log cstar + gammaRate d * (j : ℝ) := by
  obtain ⟨Cstar, hCstar_pos, ht⟩ := refMass_asymptotic_limit hd hσ hρ
  rcases Filter.eventually_atTop.mp (ht (Ioi_mem_nhds (half_lt_self hCstar_pos))) with ⟨N, hN⟩
  have hpos_all : ∀ n : ℕ, 0 < Real.exp (gammaRate d * (n : ℝ)) * refMass d σ ρ n := fun n =>
    mul_pos (Real.exp_pos _) (refSeq_strict_mono hd hσ hρ n).2.2.2.1
  have hfin : ∀ k : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ n < k,
      c₀ ≤ Real.exp (gammaRate d * (n : ℝ)) * refMass d σ ρ n := by
    intro k
    induction k with
    | zero => exact ⟨1, zero_lt_one, fun n hn => (Nat.not_lt_zero n hn).elim⟩
    | succ k ih =>
      obtain ⟨c₀, hc₀, hle₀⟩ := ih
      refine ⟨min c₀ (Real.exp (gammaRate d * (k : ℝ)) * refMass d σ ρ k),
        lt_min hc₀ (hpos_all k), fun n hn => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
      · exact le_trans (min_le_left _ _) (hle₀ n hlt)
      · exact min_le_right _ _
  obtain ⟨c₀, hc₀, hle₀⟩ := hfin N
  set cstar : ℝ := min c₀ (Cstar / 2)
  have hcstar_pos : 0 < cstar := lt_min hc₀ (half_pos hCstar_pos)
  refine ⟨cstar, hcstar_pos, fun j => ?_⟩
  have hcstar_le : cstar ≤ Real.exp (gammaRate d * (j : ℝ)) * refMass d σ ρ j := by
    by_cases hj : j < N
    · exact le_trans (min_le_left _ _) (hle₀ j hj)
    · exact le_trans (min_le_right _ _) (hN j (not_lt.mp hj)).le
  have hw := (refSeq_strict_mono hd hσ hρ j).2.2.2.1
  have hlog := Real.log_le_log hcstar_pos hcstar_le
  rw [Real.log_mul (Real.exp_pos _).ne' hw.ne', Real.log_exp] at hlog
  linarith

/-- Reusable PMF sum-to-one, finite mean, and `stopTime` integrability helper. -/
lemma pmfK_hasSum_and_mean {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) {B : ℕ → Set (Fin d → ℝ)} (hB : IsCoveringEqualMass d σ ρ μ B) :
    HasSum (fun j : ℕ => pmfK d σ ρ μ B (j + 1)) 1 ∧
    Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * pmfK d σ ρ μ B (j + 1)) ∧
    Integrable (fun ω => ((stopTime d σ ρ μ B ω).toNat : ℝ)) (agrsLaw d σ ρ B) ∧
    (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * pmfK d σ ρ μ B (j + 1)) = expectedRuntime d σ ρ μ B := by
  have : IsProbabilityMeasure (agrsLaw d σ ρ B) := agrsLaw_isProb hd hσ hρ μ hB
  have hrt := expectedRuntime_eq_tsum_survival hd hσ hρ μ hB
  have hp_pos : ∀ j : ℕ, 0 < pmfK d σ ρ μ B (j + 1) := fun j => pmfK_pos hd hσ hρ μ hB j
  have hpmf_sum : HasSum (fun j : ℕ => pmfK d σ ρ μ B (j + 1)) 1 := by
    have hS_lim : Tendsto (fun N : ℕ => agrsSurvival d σ ρ μ (N + 1)) atTop (nhds 0) :=
      hrt.1.tendsto_atTop_zero
    have htele : ∀ N : ℕ, ∑ j ∈ Finset.range N, pmfK d σ ρ μ B (j + 1) =
        1 - agrsSurvival d σ ρ μ (N + 1) := by
      intro N; induction N with
      | zero => simp [agrsSurvival, agrsLevel, survivalAt, superlevelSet_zero d hσ hρ μ]
      | succ N ih => rw [Finset.sum_range_succ, ih, pmfK_eq_sub_survival hd hσ hρ μ hB N]; ring
    rw [hasSum_iff_tendsto_nat_of_nonneg fun j => (hp_pos j).le]
    simp_rw [htele]; simpa using tendsto_const_nhds.sub hS_lim
  have hpmf_mean : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * pmfK d σ ρ μ B (j + 1)) := by
    refine summable_of_sum_range_le (c := ∑' j : ℕ, agrsSurvival d σ ρ μ (j + 1))
      (fun j => mul_nonneg (Nat.cast_nonneg _) (hp_pos j).le) fun N => ?_
    have aux : ∀ n : ℕ, ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) * pmfK d σ ρ μ B (j + 1) =
        (∑ j ∈ Finset.range n, agrsSurvival d σ ρ μ (j + 1)) -
          (n : ℝ) * agrsSurvival d σ ρ μ (n + 1) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, pmfK_eq_sub_survival hd hσ hρ μ hB n]
        push_cast; ring
    rw [aux N]
    exact le_trans (by linarith [mul_nonneg (Nat.cast_nonneg N) (agrsSurvival_pos hd hσ hρ μ N).le])
      (hrt.1.sum_le_tsum (Finset.range N) fun j _ => (agrsSurvival_pos hd hσ hρ μ j).le)
  have hK_int : Integrable (fun ω => ((stopTime d σ ρ μ B ω).toNat : ℝ)) (agrsLaw d σ ρ B) := by
    have hlinK := lintegral_comp_stopTime_eq_couple hd hσ hρ μ hB (fun k => ENNReal.ofReal (k : ℝ))
    refine ⟨(measurable_comp_stopTime μ B fun k => (k : ℝ)).aestronglyMeasurable, ?_⟩
    have hen : ∀ ω, ‖((stopTime d σ ρ μ B ω).toNat : ℝ)‖ₑ =
        ENNReal.ofReal ((stopTime d σ ρ μ B ω).toNat : ℝ) :=
      fun _ => Real.enorm_eq_ofReal (Nat.cast_nonneg _)
    simp only [HasFiniteIntegral, hen, hlinK.1]
    have hrew : (fun j : ℕ => ENNReal.ofReal ((j + 1 : ℕ) : ℝ) * ENNReal.ofReal (pmfK d σ ρ μ B (j + 1))) =
        fun j => ENNReal.ofReal (((j + 1 : ℕ) : ℝ) * pmfK d σ ρ μ B (j + 1)) := by
      ext j; exact (ENNReal.ofReal_mul (Nat.cast_nonneg _)).symm
    rw [hrew, ← ENNReal.ofReal_tsum_of_nonneg
      (fun j => mul_nonneg (Nat.cast_nonneg _) (hp_pos j).le) hpmf_mean]
    exact ENNReal.ofReal_lt_top
  have hmean_eq : (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * pmfK d σ ρ μ B (j + 1)) = expectedRuntime d σ ρ μ B := by
    have htr := integral_comp_stopTime_eq_couple hd hσ hρ μ hB (fun k => (k : ℝ)) (fun _ => Nat.cast_nonneg _)
    exact (htr.2.2 hK_int).2.symm
  exact ⟨hpmf_sum, hpmf_mean, hK_int, hmean_eq⟩

/-- Integrability of `log (densityRatio σ ρ μ x)` under `targetMeasure d μ ρ`. -/
lemma integrable_log_densityRatio_target {d : ℕ} {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) :
    Integrable (fun x => Real.log (densityRatio σ ρ μ x)) (targetMeasure d μ ρ) := by
  have hmom := (second_central_moment_log_densityRatio hσ hρ μ).1
  have hcont : Continuous (fun x : Fin d → ℝ => Real.log (densityRatio σ ρ μ x) - klGauss d σ ρ μ) :=
    ((densityRatio_continuous σ ρ μ).log fun x => (densityRatio_pos hσ hρ μ x).ne').sub continuous_const
  have h1 : Integrable (fun x => Real.log (densityRatio σ ρ μ x) - klGauss d σ ρ μ) (targetMeasure d μ ρ) := by
    refine (hmom.add (integrable_const 1)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    nlinarith [sq_abs (Real.log (densityRatio σ ρ μ x) - klGauss d σ ρ μ),
      sq_nonneg (|Real.log (densityRatio σ ρ μ x) - klGauss d σ ρ μ| - 1)]
  exact (h1.add (integrable_const (klGauss d σ ρ μ))).congr (ae_of_all _ fun x => by simp)

/-- Joint continuity of `(μ, x) ↦ densityRatio σ ρ μ x`. -/
lemma continuous_densityRatio_joint {d : ℕ} (σ ρ : ℝ) :
    Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => densityRatio σ ρ p.1 p.2) := by
  have hnorm : Continuous (fun v : Fin d → ℝ => normSq v) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
  have hpeak : Continuous (fun μ : Fin d → ℝ => densityPeak d σ ρ μ) := by
    unfold densityPeak
    exact continuous_const.mul (Real.continuous_exp.comp (hnorm.div_const _))
  have hmode : Continuous (fun μ : Fin d → ℝ => modeCenter σ ρ μ) := by
    unfold modeCenter
    exact continuous_pi fun i => continuous_const.mul (continuous_apply i)
  unfold densityRatio
  exact (hpeak.comp continuous_fst).mul
    (Real.continuous_exp.comp
      (((hnorm.comp (continuous_snd.sub (hmode.comp continuous_fst))).neg).div_const _))

/-! ### Theorem 4(1) & 4(2): 1D Concentration and Bounded Marginal Index Entropy -/

/-- **Theorem 4(1):** 1D concentration of `K` around `J(t)`: one-sided bounds at each fixed mean, and
`E[|K - J(t)|] < 12.6` averaged over the prior `μ ~ N(0, σ²)`. -/
theorem theorem_4_part1 :
    (∀ (σ ρ : ℝ), 0 < σ → 0 < ρ → ∀ (μ : Fin 1 → ℝ) (B : ℕ → Set (Fin 1 → ℝ)),
      IsCoveringEqualMass 1 σ ρ μ B →
      MeasureTheory.Integrable
        (fun ω => max ((crossoverIndex σ ρ : ℝ) - ((stopTime 1 σ ρ μ B ω).toNat : ℝ)) 0)
        (agrsLaw 1 σ ρ B) ∧
      MeasureTheory.Integrable
        (fun ω => max (((stopTime 1 σ ρ μ B ω).toNat : ℝ) - (crossoverIndex σ ρ : ℝ)) 0)
        (agrsLaw 1 σ ρ B) ∧
      (∫ ω, max ((crossoverIndex σ ρ : ℝ) - ((stopTime 1 σ ρ μ B ω).toNat : ℝ)) 0
        ∂(agrsLaw 1 σ ρ B) < 6) ∧
      (∫ ω, max (((stopTime 1 σ ρ μ B ω).toNat : ℝ) - (crossoverIndex σ ρ : ℝ)) 0
        ∂(agrsLaw 1 σ ρ B) < normSq μ / ((σ ^ 2 + ρ ^ 2) * Real.log 3) + 56 / 10)) ∧
    (∀ (σ ρ : ℝ), 0 < σ → 0 < ρ → ∀ B : (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ),
      IsBorelFamily 1 B → (∀ μ, IsCoveringEqualMass 1 σ ρ μ (B μ)) →
      (∀ μ, MeasureTheory.Integrable
        (fun ω => |((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (crossoverIndex σ ρ : ℝ)|)
        (agrsLaw 1 σ ρ (B μ))) ∧
      MeasureTheory.Integrable
        (fun μ => ∫ ω, |((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (crossoverIndex σ ρ : ℝ)|
          ∂(agrsLaw 1 σ ρ (B μ)))
        (priorMeasure 1 σ) ∧
      (∫ μ, (∫ ω, |((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (crossoverIndex σ ρ : ℝ)|
        ∂(agrsLaw 1 σ ρ (B μ))) ∂(priorMeasure 1 σ)) < 126 / 10) := by
  refine ⟨fun σ ρ hσ hρ μ B hB => ?_,
    fun σ ρ hσ hρ B _ hB => ?_⟩
  · have : IsProbabilityMeasure (agrsLaw 1 σ ρ B) := agrsLaw_isProb le_rfl hσ hρ μ hB
    have hK_int : Integrable (fun ω => ((stopTime 1 σ ρ μ B ω).toNat : ℝ)) (agrsLaw 1 σ ρ B) :=
      (pmfK_hasSum_and_mean le_rfl hσ hρ μ hB).2.2.1
    exact ⟨((integrable_const (crossoverIndex σ ρ : ℝ)).sub hK_int).pos_part,
      (hK_int.sub (integrable_const (crossoverIndex σ ρ : ℝ))).pos_part,
      (lemma_3_3_concentration hσ hρ μ hB).1, (lemma_3_3_concentration hσ hρ μ hB).2.2.2⟩
  set J := crossoverIndex σ ρ
  -- For each μ, |K - J| = max(J - K, 0) + max(K - J, 0)
  have hpt_abs : ∀ μ : Fin 1 → ℝ,
      (∫ ω, |((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (J : ℝ)| ∂(agrsLaw 1 σ ρ (B μ))) =
        ∑' j : ℕ, |((j + 1 : ℕ) : ℝ) - (J : ℝ)| * pmfK 1 σ ρ μ (B μ) (j + 1) ∧
      (∫ ω, |((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (J : ℝ)| ∂(agrsLaw 1 σ ρ (B μ))) <
        normSq μ / ((σ ^ 2 + ρ ^ 2) * Real.log 3) + 116 / 10 := by
    intro μ
    have : IsProbabilityMeasure (agrsLaw 1 σ ρ (B μ)) := agrsLaw_isProb le_rfl hσ hρ μ (hB μ)
    have h3 := lemma_3_3_concentration hσ hρ μ (hB μ)
    -- Integrability of max(J - K, 0) and max(K - J, 0)
    have htr_abs := integral_comp_stopTime_eq_couple le_rfl hσ hρ μ (hB μ)
      (fun k => |(k : ℝ) - (J : ℝ)|) (fun _ => abs_nonneg _)
    have hK_int : Integrable (fun ω => ((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ)) (agrsLaw 1 σ ρ (B μ)) :=
      (pmfK_hasSum_and_mean le_rfl hσ hρ μ (hB μ)).2.2.1
    have habs_int : Integrable (fun ω => |((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (J : ℝ)|) (agrsLaw 1 σ ρ (B μ)) :=
      (hK_int.sub (integrable_const _)).abs
    have hsplit_fn : (fun ω => |((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (J : ℝ)|) =
        fun ω => max ((J : ℝ) - ((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ)) 0 +
          max (((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (J : ℝ)) 0 := by
      ext ω
      by_cases hle : (J : ℝ) ≤ ((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ)
      · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith), max_eq_left (by linarith), zero_add]
      · rw [abs_of_neg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith), add_zero]; ring
    have heq_sum := (htr_abs.2.2 habs_int).2
    have hlt_pt : (∫ ω, |((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (J : ℝ)| ∂(agrsLaw 1 σ ρ (B μ))) <
        normSq μ / ((σ ^ 2 + ρ ^ 2) * Real.log 3) + 116 / 10 := by
      have h1_int : Integrable (fun ω => max ((J : ℝ) - ((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ)) 0)
          (agrsLaw 1 σ ρ (B μ)) := ((integrable_const (J : ℝ)).sub hK_int).pos_part
      have h2_int : Integrable (fun ω => max (((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (J : ℝ)) 0)
          (agrsLaw 1 σ ρ (B μ)) := (hK_int.sub (integrable_const (J : ℝ))).pos_part
      rw [hsplit_fn, integral_add h1_int h2_int]
      linarith [h3.1, h3.2.2.2]
    exact ⟨heq_sum, hlt_pt⟩
  -- Measurability of μ ↦ E[|K - J| | μ] = ∑' j, |j + 1 - J| * (S_{j+1}^μ - S_{j+2}^μ)
  have hmeas_abs : Measurable (fun μ : Fin 1 → ℝ =>
      ∫ ω, |((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (J : ℝ)| ∂(agrsLaw 1 σ ρ (B μ))) := by
    have heq : (fun μ : Fin 1 → ℝ =>
        ∫ ω, |((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (J : ℝ)| ∂(agrsLaw 1 σ ρ (B μ))) =
        fun μ => ∑' j : ℕ, |((j + 1 : ℕ) : ℝ) - (J : ℝ)| *
          (agrsSurvival 1 σ ρ μ (j + 1) - agrsSurvival 1 σ ρ μ (j + 2)) := by
      ext μ
      rw [(hpt_abs μ).1]
      refine tsum_congr fun j => ?_
      rw [pmfK_eq_sub_survival le_rfl hσ hρ μ (hB μ) j]
    rw [heq]
    refine measurable_of_tendsto_metrizable
      (f := fun N μ => ∑ j ∈ Finset.range N, |((j + 1 : ℕ) : ℝ) - (J : ℝ)| *
        (agrsSurvival 1 σ ρ μ (j + 1) - agrsSurvival 1 σ ρ μ (j + 2)))
      (fun N => Finset.measurable_sum _ fun j _ => measurable_const.mul
        (((continuous_agrsLevel_and_survival le_rfl hσ hρ j).2.sub
          (continuous_agrsLevel_and_survival le_rfl hσ hρ (j + 1)).2).measurable))
      (tendsto_pi_nhds.mpr fun μ => ?_)
    have hsumm : Summable fun j : ℕ => |((j + 1 : ℕ) : ℝ) - (J : ℝ)| *
        (agrsSurvival 1 σ ρ μ (j + 1) - agrsSurvival 1 σ ρ μ (j + 2)) := by
      have : IsProbabilityMeasure (agrsLaw 1 σ ρ (B μ)) := agrsLaw_isProb le_rfl hσ hρ μ (hB μ)
      have htr := integral_comp_stopTime_eq_couple le_rfl hσ hρ μ (hB μ)
        (fun k => |(k : ℝ) - (J : ℝ)|) (fun _ => abs_nonneg _)
      have hK_int : Integrable (fun ω => ((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ)) (agrsLaw 1 σ ρ (B μ)) :=
        (pmfK_hasSum_and_mean le_rfl hσ hρ μ (hB μ)).2.2.1
      have hs := (htr.2.2 (hK_int.sub (integrable_const _)).abs).1
      exact hs.congr fun j => by rw [pmfK_eq_sub_survival le_rfl hσ hρ μ (hB μ) j]
    exact hsumm.hasSum.tendsto_sum_nat
  -- Integrate over priorMeasure 1 σ
  have hnorm_int : Integrable (fun μ : Fin 1 → ℝ => normSq μ) (priorMeasure 1 σ) ∧
      ∫ μ, normSq μ ∂(priorMeasure 1 σ) = σ ^ 2 :=
    ⟨integrable_normSq_priorMeasure 1 σ, by simpa using integral_normSq_priorMeasure 1 σ⟩
  have hhi_int : Integrable (fun μ : Fin 1 → ℝ =>
      normSq μ / ((σ ^ 2 + ρ ^ 2) * Real.log 3) + 116 / 10) (priorMeasure 1 σ) :=
    (hnorm_int.1.div_const _).add (integrable_const _)
  have habs_prior_int : Integrable (fun μ : Fin 1 → ℝ =>
      ∫ ω, |((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (J : ℝ)| ∂(agrsLaw 1 σ ρ (B μ))) (priorMeasure 1 σ) := by
    refine hhi_int.mono' hmeas_abs.aestronglyMeasurable (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    exact (hpt_abs μ).2.le
  have hlt_int : (∫ μ, (∫ ω, |((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (J : ℝ)| ∂(agrsLaw 1 σ ρ (B μ))) ∂(priorMeasure 1 σ)) <
      ∫ μ, (normSq μ / ((σ ^ 2 + ρ ^ 2) * Real.log 3) + 116 / 10) ∂(priorMeasure 1 σ) := by
    have hpos : 0 < ∫ μ, ((normSq μ / ((σ ^ 2 + ρ ^ 2) * Real.log 3) + 116 / 10) -
        (∫ ω, |((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (J : ℝ)| ∂(agrsLaw 1 σ ρ (B μ)))) ∂(priorMeasure 1 σ) := by
      rw [integral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ fun μ => (sub_pos.mpr (hpt_abs μ).2).le) (hhi_int.sub habs_prior_int)]
      have hsup : Function.support (fun μ => (normSq μ / ((σ ^ 2 + ρ ^ 2) * Real.log 3) + 116 / 10) -
          (∫ ω, |((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (J : ℝ)| ∂(agrsLaw 1 σ ρ (B μ)))) = Set.univ := by
        ext μ; simp [Function.mem_support, (sub_pos.mpr (hpt_abs μ).2).ne']
      rw [hsup, measure_univ]; exact zero_lt_one
    rw [integral_sub hhi_int habs_prior_int] at hpos; linarith
  have hhi_eval : ∫ μ, (normSq μ / ((σ ^ 2 + ρ ^ 2) * Real.log 3) + 116 / 10) ∂(priorMeasure 1 σ) =
      σ ^ 2 / ((σ ^ 2 + ρ ^ 2) * Real.log 3) + 116 / 10 := by
    rw [integral_add (hnorm_int.1.div_const _) (integrable_const _), integral_div, integral_const,
      probReal_univ, one_smul, hnorm_int.2]
  have hfrac_lt1 : σ ^ 2 / ((σ ^ 2 + ρ ^ 2) * Real.log 3) < 1 := by
    rw [div_lt_one (mul_pos (by positivity) (Real.log_pos (by norm_num)))]
    have : σ ^ 2 < σ ^ 2 + ρ ^ 2 := by nlinarith
    have : 1 < Real.log 3 := by linarith [log_three_gt]
    nlinarith
  refine ⟨fun μ => ?_, habs_prior_int, by linarith⟩
  have : IsProbabilityMeasure (agrsLaw 1 σ ρ (B μ)) := agrsLaw_isProb le_rfl hσ hρ μ (hB μ)
  exact ((pmfK_hasSum_and_mean le_rfl hσ hρ μ (hB μ)).2.2.1.sub (integrable_const _)).abs

/-- Uniform helper for `margPmfK` positivity and sum-to-one in every dimension `d ≥ 1`. -/
lemma margPmfK_props {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (B : (Fin d → ℝ) → ℕ → Set (Fin d → ℝ)) (hB : ∀ μ, IsCoveringEqualMass d σ ρ μ (B μ)) :
    (∀ j : ℕ, Continuous (fun μ => pmfK d σ ρ μ (B μ) (j + 1))) ∧
    (∀ j : ℕ, 0 < margPmfK d σ ρ B (j + 1)) ∧
    HasSum (fun j : ℕ => margPmfK d σ ρ B (j + 1)) 1 := by
  have hcont : ∀ j : ℕ, Continuous (fun μ => pmfK d σ ρ μ (B μ) (j + 1)) := fun j => by
    have heq : (fun μ => pmfK d σ ρ μ (B μ) (j + 1)) =
        fun μ => agrsSurvival d σ ρ μ (j + 1) - agrsSurvival d σ ρ μ (j + 2) := by
      ext μ; exact pmfK_eq_sub_survival hd hσ hρ μ (hB μ) j
    rw [heq]
    exact (continuous_agrsLevel_and_survival hd hσ hρ j).2.sub
      (continuous_agrsLevel_and_survival hd hσ hρ (j + 1)).2
  have hint_j : ∀ j : ℕ, Integrable (fun μ => pmfK d σ ρ μ (B μ) (j + 1)) (priorMeasure d σ) := fun j => by
    refine (integrable_const (1 : ℝ)).mono' (hcont j).aestronglyMeasurable (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pmfK_pos hd hσ hρ μ (hB μ) j).le]
    have h1 := pmfK_eq_sub_survival hd hσ hρ μ (hB μ) j
    have h2 := agrsSurvival_le_one hd hσ hρ μ j
    have h3 := agrsSurvival_pos hd hσ hρ μ (j + 1)
    linarith
  have hpos : ∀ j : ℕ, 0 < margPmfK d σ ρ B (j + 1) := fun j => by
    unfold margPmfK
    rw [integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun μ => (pmfK_pos hd hσ hρ μ (hB μ) j).le) (hint_j j)]
    have hsup : Function.support (fun μ => pmfK d σ ρ μ (B μ) (j + 1)) = Set.univ := by
      ext μ; simp [Function.mem_support, (pmfK_pos hd hσ hρ μ (hB μ) j).ne']
    rw [hsup, measure_univ]; exact zero_lt_one
  -- Tonelli: ∑' j, margPmfK (j + 1) = ∫ μ, (∑' j, pmfK μ (j + 1)) dπ = 1
  have hsum_pt : ∀ μ : Fin d → ℝ, HasSum (fun j : ℕ => pmfK d σ ρ μ (B μ) (j + 1)) 1 := by
    intro μ
    have hS_lim : Tendsto (fun N : ℕ => agrsSurvival d σ ρ μ (N + 1)) atTop (nhds 0) :=
      (expectedRuntime_eq_tsum_survival hd hσ hρ μ (hB μ)).1.tendsto_atTop_zero
    have htele : ∀ N : ℕ, ∑ j ∈ Finset.range N, pmfK d σ ρ μ (B μ) (j + 1) =
        1 - agrsSurvival d σ ρ μ (N + 1) := by
      intro N
      induction N with
      | zero =>
        simp [agrsSurvival, agrsLevel, survivalAt, superlevelSet_zero d hσ hρ μ]
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, pmfK_eq_sub_survival hd hσ hρ μ (hB μ) N]; ring
    rw [hasSum_iff_tendsto_nat_of_nonneg fun j => (pmfK_pos hd hσ hρ μ (hB μ) j).le]
    simp_rw [htele]
    simpa using tendsto_const_nhds.sub hS_lim
  have hlin_sum : (∑' j : ℕ, ENNReal.ofReal (margPmfK d σ ρ B (j + 1))) = 1 := by
    have heq_j : ∀ j : ℕ, ENNReal.ofReal (margPmfK d σ ρ B (j + 1)) =
        ∫⁻ μ, ENNReal.ofReal (pmfK d σ ρ μ (B μ) (j + 1)) ∂(priorMeasure d σ) := fun j =>
      ofReal_integral_eq_lintegral_ofReal (hint_j j)
        (ae_of_all _ fun μ => (pmfK_pos hd hσ hρ μ (hB μ) j).le)
    simp_rw [heq_j]
    rw [← lintegral_tsum fun j => (hcont j).measurable.ennreal_ofReal.aemeasurable]
    have hpt1 : ∀ μ : Fin d → ℝ, (∑' j : ℕ, ENNReal.ofReal (pmfK d σ ρ μ (B μ) (j + 1))) = 1 := fun μ => by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (pmfK_pos hd hσ hρ μ (hB μ) j).le) (hsum_pt μ).summable,
        (hsum_pt μ).tsum_eq, ENNReal.ofReal_one]
    simp_rw [hpt1, lintegral_one, measure_univ]
  have hs_marg : Summable (fun j : ℕ => margPmfK d σ ρ B (j + 1)) :=
    (ENNReal.summable_toReal (by rw [hlin_sum]; exact ENNReal.one_ne_top)).congr fun j =>
      ENNReal.toReal_ofReal (hpos j).le
  have htsum_eq : (∑' j : ℕ, margPmfK d σ ρ B (j + 1)) = 1 := by
    have h := ENNReal.ofReal_tsum_of_nonneg (fun j => (hpos j).le) hs_marg
    rw [hlin_sum, ← ENNReal.ofReal_one] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun j => (hpos j).le) zero_le_one).mp h
  exact ⟨hcont, hpos, htsum_eq ▸ hs_marg.hasSum⟩

/-- Main step for **Theorem 4(2):** 1D marginal index entropy bound `margEntropyK 1 σ ρ B ≤ log(26.2) + 1`.
`theorem_4_part2` deduces `< 4.3` and `sSup < 4.3` over all `(σ, ρ) ∈ (0, ∞)²`. -/
lemma margEntropyK_le_log_262 {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (B : (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ)) (hBFam : IsBorelFamily 1 B)
    (hB : ∀ μ, IsCoveringEqualMass 1 σ ρ μ (B μ)) :
    margEntropyK 1 σ ρ B ≤ Real.log (262 / 10) + 1 := by
  have hm := margPmfK_props le_rfl hσ hρ B hB
  set J := crossoverIndex σ ρ
  -- Compute M = ∑' j, |(j + 1) - J| * margPmfK (j + 1) < 126 / 10 via Tonelli
  have htonelli :
      Summable (fun j : ℕ => |((j + 1 : ℕ) : ℝ) - (J : ℝ)| * margPmfK 1 σ ρ B (j + 1)) ∧
      (∑' j : ℕ, |((j + 1 : ℕ) : ℝ) - (J : ℝ)| * margPmfK 1 σ ρ B (j + 1)) < 126 / 10 := by
    have h41 := (theorem_4_part1.2 σ ρ hσ hρ B hBFam hB).2.2
    have hlin_eq : (∑' j : ℕ, ENNReal.ofReal (|((j + 1 : ℕ) : ℝ) - (J : ℝ)| * margPmfK 1 σ ρ B (j + 1))) =
        ∫⁻ μ, ENNReal.ofReal (∫ ω, |((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (J : ℝ)| ∂(agrsLaw 1 σ ρ (B μ)))
          ∂(priorMeasure 1 σ) := by
      have heq_j : ∀ j : ℕ,
          ENNReal.ofReal (|((j + 1 : ℕ) : ℝ) - (J : ℝ)| * margPmfK 1 σ ρ B (j + 1)) =
          ∫⁻ μ, ENNReal.ofReal (|((j + 1 : ℕ) : ℝ) - (J : ℝ)| * pmfK 1 σ ρ μ (B μ) (j + 1)) ∂(priorMeasure 1 σ) := by
        intro j
        have hint : Integrable (fun μ => pmfK 1 σ ρ μ (B μ) (j + 1)) (priorMeasure 1 σ) := by
          refine (integrable_const (1 : ℝ)).mono' (hm.1 j).aestronglyMeasurable (ae_of_all _ fun μ => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (pmfK_pos le_rfl hσ hρ μ (hB μ) j).le]
          have h1 := pmfK_eq_sub_survival le_rfl hσ hρ μ (hB μ) j
          linarith [agrsSurvival_le_one le_rfl hσ hρ μ j, agrsSurvival_pos le_rfl hσ hρ μ (j + 1)]
        unfold margPmfK
        rw [← integral_const_mul]
        exact ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
          (ae_of_all _ fun μ => mul_nonneg (abs_nonneg _) (pmfK_pos le_rfl hσ hρ μ (hB μ) j).le)
      simp_rw [heq_j]
      rw [← lintegral_tsum fun j => ((hm.1 j).measurable.const_mul _).ennreal_ofReal.aemeasurable]
      refine lintegral_congr fun μ => ?_
      have : IsProbabilityMeasure (agrsLaw 1 σ ρ (B μ)) := agrsLaw_isProb le_rfl hσ hρ μ (hB μ)
      have hlin_pt := lintegral_comp_stopTime_eq_couple le_rfl hσ hρ μ (hB μ)
        (fun k => ENNReal.ofReal |(k : ℝ) - (J : ℝ)|)
      have hrew : (fun j : ℕ => ENNReal.ofReal (|((j + 1 : ℕ) : ℝ) - (J : ℝ)| * pmfK 1 σ ρ μ (B μ) (j + 1))) =
          fun j => ENNReal.ofReal |((j + 1 : ℕ) : ℝ) - (J : ℝ)| * ENNReal.ofReal (pmfK 1 σ ρ μ (B μ) (j + 1)) := by
        ext j; exact ENNReal.ofReal_mul (abs_nonneg _)
      rw [hrew, ← hlin_pt.1]
      have habs_int : Integrable (fun ω => |((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (J : ℝ)|) (agrsLaw 1 σ ρ (B μ)) :=
        ((pmfK_hasSum_and_mean le_rfl hσ hρ μ (hB μ)).2.2.1.sub (integrable_const _)).abs
      exact (ofReal_integral_eq_lintegral_ofReal habs_int (ae_of_all _ fun _ => abs_nonneg _)).symm
    have hprior_int : Integrable (fun μ => ∫ ω, |((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (J : ℝ)| ∂(agrsLaw 1 σ ρ (B μ)))
        (priorMeasure 1 σ) := by
      have hnorm_int : Integrable (fun μ : Fin 1 → ℝ => normSq μ) (priorMeasure 1 σ) :=
        integrable_normSq_priorMeasure 1 σ
      have hhi : Integrable (fun μ : Fin 1 → ℝ => normSq μ / ((σ ^ 2 + ρ ^ 2) * Real.log 3) + 116 / 10) (priorMeasure 1 σ) :=
        (hnorm_int.div_const _).add (integrable_const _)
      have hmeas : Measurable (fun μ : Fin 1 → ℝ =>
          ∫ ω, |((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (J : ℝ)| ∂(agrsLaw 1 σ ρ (B μ))) := by
        have heq_f : (fun μ => ∫ ω, |((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (J : ℝ)| ∂(agrsLaw 1 σ ρ (B μ))) =
            fun μ => (∑' j : ℕ, ENNReal.ofReal (|((j + 1 : ℕ) : ℝ) - (J : ℝ)| * pmfK 1 σ ρ μ (B μ) (j + 1))).toReal := by
          ext μ
          have : IsProbabilityMeasure (agrsLaw 1 σ ρ (B μ)) := agrsLaw_isProb le_rfl hσ hρ μ (hB μ)
          have hlin_pt := lintegral_comp_stopTime_eq_couple le_rfl hσ hρ μ (hB μ)
            (fun k => ENNReal.ofReal |(k : ℝ) - (J : ℝ)|)
          have hrew : (fun j : ℕ => ENNReal.ofReal (|((j + 1 : ℕ) : ℝ) - (J : ℝ)| * pmfK 1 σ ρ μ (B μ) (j + 1))) =
              fun j => ENNReal.ofReal |((j + 1 : ℕ) : ℝ) - (J : ℝ)| * ENNReal.ofReal (pmfK 1 σ ρ μ (B μ) (j + 1)) := by
            ext j; exact ENNReal.ofReal_mul (abs_nonneg _)
          rw [hrew, ← hlin_pt.1, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _)
            (measurable_comp_stopTime μ (B μ) fun k => |(k : ℝ) - (J : ℝ)|).aestronglyMeasurable]
        rw [heq_f]
        exact (Measurable.tsum fun j => ((hm.1 j).measurable.const_mul _).ennreal_ofReal).ennreal_toReal
      refine hhi.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun μ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
      have h3 := lemma_3_3_concentration hσ hρ μ (hB μ)
      have : IsProbabilityMeasure (agrsLaw 1 σ ρ (B μ)) := agrsLaw_isProb le_rfl hσ hρ μ (hB μ)
      have hK_int : Integrable (fun ω => ((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ)) (agrsLaw 1 σ ρ (B μ)) :=
        (pmfK_hasSum_and_mean le_rfl hσ hρ μ (hB μ)).2.2.1
      have hsplit_fn : (fun ω => |((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (J : ℝ)|) =
          fun ω => max ((J : ℝ) - ((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ)) 0 +
            max (((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (J : ℝ)) 0 := by
        ext ω
        by_cases hle : (J : ℝ) ≤ ((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ)
        · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith), max_eq_left (by linarith), zero_add]
        · rw [abs_of_neg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith), add_zero]; ring
      have h1_int : Integrable (fun ω => max ((J : ℝ) - ((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ)) 0)
          (agrsLaw 1 σ ρ (B μ)) := ((integrable_const (J : ℝ)).sub hK_int).pos_part
      have h2_int : Integrable (fun ω => max (((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (J : ℝ)) 0)
          (agrsLaw 1 σ ρ (B μ)) := (hK_int.sub (integrable_const (J : ℝ))).pos_part
      rw [hsplit_fn, integral_add h1_int h2_int]
      linarith [h3.1, h3.2.2.2]
    rw [← ofReal_integral_eq_lintegral_ofReal hprior_int (ae_of_all _ fun _ => integral_nonneg fun _ => abs_nonneg _)] at hlin_eq
    have hs : Summable (fun j : ℕ => |((j + 1 : ℕ) : ℝ) - (J : ℝ)| * margPmfK 1 σ ρ B (j + 1)) :=
      (ENNReal.summable_toReal (by rw [hlin_eq]; exact ENNReal.ofReal_ne_top)).congr fun j =>
        ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (hm.2.1 j).le)
    have hval : (∑' j : ℕ, |((j + 1 : ℕ) : ℝ) - (J : ℝ)| * margPmfK 1 σ ρ B (j + 1)) =
        ∫ μ, (∫ ω, |((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (J : ℝ)| ∂(agrsLaw 1 σ ρ (B μ))) ∂(priorMeasure 1 σ) := by
      have h := ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (abs_nonneg _) (hm.2.1 j).le) hs
      rw [hlin_eq] at h
      exact (ENNReal.ofReal_eq_ofReal_iff
        (tsum_nonneg fun j => mul_nonneg (abs_nonneg _) (hm.2.1 j).le)
        (integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _)).mp h
    exact ⟨hs, hval ▸ h41⟩
  -- Two-sided geometric Gibbs bound centered at J
  set M : ℝ := ∑' j : ℕ, |((j + 1 : ℕ) : ℝ) - (J : ℝ)| * margPmfK 1 σ ρ B (j + 1)
  have hM_pos : 0 < M := by
    have hne : |((J + 1 : ℕ) : ℝ) - (J : ℝ)| * margPmfK 1 σ ρ B (J + 1) ≤ M :=
      htonelli.1.le_tsum J fun j _ => mul_nonneg (abs_nonneg _) (hm.2.1 j).le
    have h1 : |((J + 1 : ℕ) : ℝ) - (J : ℝ)| = 1 := by push_cast; norm_num
    rw [h1, one_mul] at hne
    exact lt_of_lt_of_le (hm.2.1 J) hne
  set β : ℝ := M / (M + 1)
  have hβ0 : 0 < β := div_pos hM_pos (by linarith)
  have hβ1 : β < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let q : ℕ → ℝ := fun j => ((1 - β) / (1 + β)) * β ^ ((j + 1 : ℤ) - (J : ℤ)).natAbs
  have hq_pos : ∀ j : ℕ, 0 < q j := fun j =>
    mul_pos (div_pos (sub_pos.mpr hβ1) (by linarith)) (pow_pos hβ0 _)
  -- Show ∑' j, q j ≤ 1 (subset of full two-sided geometric distribution on ℤ!)
  have hq_sum_le1 : Summable q ∧ (∑' j : ℕ, q j) ≤ 1 := by
    -- Split at j + 1 < J (finite sum ≤ ∑_{m ≥ 1} β^m = β / (1 - β)) and j + 1 ≥ J (∑_{m ≥ 0} β^m = 1 / (1 - β))
    have hgeom : Summable (fun m : ℕ => ((1 - β) / (1 + β)) * β ^ m) :=
      (summable_geometric_of_lt_one hβ0.le hβ1).mul_left _
    have hq_summ' : Summable q := by
      rw [← summable_nat_add_iff J]
      refine (hgeom.comp_injective Nat.succ_injective).congr fun m => ?_
      dsimp only [q, Function.comp_apply]
      congr 2
      omega
    refine ⟨hq_summ', ?_⟩
    -- Partial sum bound: ∑_{j < N} q j ≤ ((1 - β)/(1 + β)) * (∑_{m=1}^{J} β^m + ∑_{m=0}^N β^m) ≤ 1
    refine hq_summ'.tsum_le_of_sum_range_le fun N => ?_
    have hsub_le : ∑ j ∈ Finset.range N, q j ≤
        ((1 - β) / (1 + β)) * (∑ m ∈ Finset.range J, β ^ (m + 1) + ∑ m ∈ Finset.range (N + 1), β ^ m) := by
      -- Map j < J - 1 to left sum (m = J - 1 - (j + 1) ∈ range J) and j ≥ J - 1 to right sum (m = j + 1 - J ∈ range (N + 1))
      have hJ1 : 1 ≤ J := (crossoverIndex_mem hσ hρ).1
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      have hsplit : ∑ j ∈ Finset.range N, q j =
          (∑ j ∈ (Finset.range N).filter (fun j => j + 1 < J), q j) +
          (∑ j ∈ (Finset.range N).filter (fun j => ¬(j + 1 < J)), q j) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [hsplit]
      have hc_nn : 0 ≤ (1 - β) / (1 + β) := div_nonneg (sub_pos.mpr hβ1).le (by linarith)
      refine add_le_add ?_ ?_
      · have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (s := ((Finset.range N).filter (fun j => j + 1 < J)).image (fun j => J - (j + 1) - 1))
          (t := Finset.range J)
          (f := fun m => (1 - β) / (1 + β) * β ^ (m + 1))
          (fun m hm => by
            rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
            have hjlt : j + 1 < J := (Finset.mem_filter.mp hj).2
            exact Finset.mem_range.mpr (by omega))
          (fun _ _ _ => mul_nonneg hc_nn (pow_nonneg hβ0.le _))
        rw [Finset.sum_image (fun a ha b hb hab => by
          have ha' : a + 1 < J := (Finset.mem_filter.mp ha).2
          have hb' : b + 1 < J := (Finset.mem_filter.mp hb).2
          omega)] at hle
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)) hle
        have hjlt : j + 1 < J := (Finset.mem_filter.mp hj).2
        dsimp only [q]
        congr 2; omega
      · have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (s := ((Finset.range N).filter (fun j => ¬(j + 1 < J))).image (fun j => j + 1 - J))
          (t := Finset.range (N + 1))
          (f := fun m => (1 - β) / (1 + β) * β ^ m)
          (fun m hm => by
            rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
            have hjN : j < N := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
            exact Finset.mem_range.mpr (by omega))
          (fun _ _ _ => mul_nonneg hc_nn (pow_nonneg hβ0.le _))
        rw [Finset.sum_image (fun a ha b hb hab => by
          have ha' : ¬(a + 1 < J) := (Finset.mem_filter.mp ha).2
          have hb' : ¬(b + 1 < J) := (Finset.mem_filter.mp hb).2
          omega)] at hle
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)) hle
        have hjge : ¬(j + 1 < J) := (Finset.mem_filter.mp hj).2
        dsimp only [q]
        congr 2; omega
    have hsum1 : ∑ m ∈ Finset.range J, β ^ (m + 1) ≤ β / (1 - β) := by
      have h1 : ∑ m ∈ Finset.range J, β ^ (m + 1) = β * ∑ m ∈ Finset.range J, β ^ m := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by rw [pow_succ']
      rw [h1, geom_sum_eq hβ1.ne]
      have hrew : (β ^ J - 1) / (β - 1) = (1 - β ^ J) / (1 - β) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [hrew]
      have hle : (1 - β ^ J) / (1 - β) ≤ 1 / (1 - β) :=
        div_le_div_of_nonneg_right (by linarith [pow_nonneg hβ0.le J]) (sub_pos.mpr hβ1).le
      have hmul := mul_le_mul_of_nonneg_left hle hβ0.le
      linarith [show β * (1 / (1 - β)) = β / (1 - β) by ring]
    have hsum2 : ∑ m ∈ Finset.range (N + 1), β ^ m ≤ 1 / (1 - β) := by
      rw [geom_sum_eq hβ1.ne]
      have hrew : (β ^ (N + 1) - 1) / (β - 1) = (1 - β ^ (N + 1)) / (1 - β) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hβ0.le (N + 1)]) (sub_pos.mpr hβ1).le
    have htot : ((1 - β) / (1 + β)) * (β / (1 - β) + 1 / (1 - β)) = 1 := by
      field_simp [(by linarith : 1 - β ≠ 0), (by linarith : 1 + β ≠ 0)]; ring
    have hc_nn : 0 ≤ (1 - β) / (1 + β) := div_nonneg (sub_pos.mpr hβ1).le (by linarith)
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) hc_nn
    linarith
  -- Gibbs inequality: H[K] ≤ log((1 + β)/(1 - β)) + M * log(1 / β) ≤ log(2 M + 1) + 1 ≤ log(26.2) + 1
  have hgibbs_pt : ∀ j : ℕ,
      (if margPmfK 1 σ ρ B (j + 1) ≤ 0 then 0 else -margPmfK 1 σ ρ B (j + 1) * Real.log (margPmfK 1 σ ρ B (j + 1))) ≤
        Real.log ((1 + β) / (1 - β)) * margPmfK 1 σ ρ B (j + 1) +
          (-Real.log β) * (|((j + 1 : ℕ) : ℝ) - (J : ℝ)| * margPmfK 1 σ ρ B (j + 1)) +
          q j - margPmfK 1 σ ρ B (j + 1) := by
    intro j
    simp only [not_le.mpr (hm.2.1 j), ↓reduceIte]
    have hg := neg_mul_log_le_cross (hm.2.1 j) (hq_pos j)
    have hnatAbs : ((((j + 1 : ℤ) - (J : ℤ)).natAbs : ℕ) : ℝ) = |((j + 1 : ℕ) : ℝ) - (J : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs]; push_cast; rfl
    have hlogq : -Real.log (q j) = Real.log ((1 + β) / (1 - β)) + |((j + 1 : ℕ) : ℝ) - (J : ℝ)| * (-Real.log β) := by
      dsimp only [q]
      rw [Real.log_mul (div_pos (sub_pos.mpr hβ1) (by linarith)).ne' (pow_pos hβ0 _).ne',
        Real.log_pow, hnatAbs, Real.log_div (sub_pos.mpr hβ1).ne' (by linarith),
        Real.log_div (by linarith) (sub_pos.mpr hβ1).ne']
      ring
    have hrew : -margPmfK 1 σ ρ B (j + 1) * Real.log (q j) =
        margPmfK 1 σ ρ B (j + 1) * (-Real.log (q j)) := by ring
    rw [hrew, hlogq] at hg
    linarith
  have hrhs_summ : Summable fun j : ℕ =>
      Real.log ((1 + β) / (1 - β)) * margPmfK 1 σ ρ B (j + 1) +
        (-Real.log β) * (|((j + 1 : ℕ) : ℝ) - (J : ℝ)| * margPmfK 1 σ ρ B (j + 1)) +
        q j - margPmfK 1 σ ρ B (j + 1) :=
    (((hm.2.2.summable.mul_left _).add (htonelli.1.mul_left _)).add hq_sum_le1.1).sub hm.2.2.summable
  have hent_nn : ∀ j : ℕ, 0 ≤ (if margPmfK 1 σ ρ B (j + 1) ≤ 0 then 0
      else -margPmfK 1 σ ρ B (j + 1) * Real.log (margPmfK 1 σ ρ B (j + 1))) := fun j => by
    simp only [not_le.mpr (hm.2.1 j), ↓reduceIte]
    have hle1 : margPmfK 1 σ ρ B (j + 1) ≤ 1 := by
      rw [← hm.2.2.tsum_eq]
      exact hm.2.2.summable.le_tsum j fun i _ => (hm.2.1 i).le
    have hlog := Real.log_nonpos (hm.2.1 j).le hle1
    nlinarith [hm.2.1 j]
  have hs_ent : Summable fun j : ℕ =>
      if margPmfK 1 σ ρ B (j + 1) ≤ 0 then 0
      else -margPmfK 1 σ ρ B (j + 1) * Real.log (margPmfK 1 σ ρ B (j + 1)) :=
    Summable.of_nonneg_of_le hent_nn hgibbs_pt hrhs_summ
  have htsum_le := hs_ent.tsum_le_tsum hgibbs_pt hrhs_summ
  have hrhs_val : (∑' j : ℕ, (Real.log ((1 + β) / (1 - β)) * margPmfK 1 σ ρ B (j + 1) +
      (-Real.log β) * (|((j + 1 : ℕ) : ℝ) - (J : ℝ)| * margPmfK 1 σ ρ B (j + 1)) +
      q j - margPmfK 1 σ ρ B (j + 1))) ≤
      Real.log ((1 + β) / (1 - β)) + M * (-Real.log β) := by
    rw [(((hm.2.2.summable.mul_left _).add (htonelli.1.mul_left _)).add hq_sum_le1.1).tsum_sub hm.2.2.summable,
      ((hm.2.2.summable.mul_left _).add (htonelli.1.mul_left _)).tsum_add hq_sum_le1.1,
      (hm.2.2.summable.mul_left _).tsum_add (htonelli.1.mul_left _),
      tsum_mul_left, tsum_mul_left, hm.2.2.tsum_eq]
    linarith [hq_sum_le1.2]
  have h1β : (1 + β) / (1 - β) = 2 * M + 1 := by
    dsimp [β]; field_simp [(by linarith : M + 1 ≠ 0)]; ring
  have hMlog : M * (-Real.log β) ≤ 1 := by
    have hinv : β⁻¹ = 1 + 1 / M := by dsimp [β]; field_simp [hM_pos.ne', (by linarith : M + 1 ≠ 0)]
    rw [← Real.log_inv, hinv]
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / M)
    have hmul := mul_le_mul_of_nonneg_left h1 hM_pos.le
    have hsimp : M * (1 + 1 / M - 1) = 1 := by field_simp [hM_pos.ne']; ring
    linarith
  have hlog_le : Real.log (2 * M + 1) ≤ Real.log (262 / 10) :=
    Real.log_le_log (by linarith) (by linarith [htonelli.2])
  unfold margEntropyK
  dsimp only
  rw [h1β] at hrhs_val htsum_le
  linarith

lemma log_262_add_one_lt : Real.log (262 / 10 : ℝ) + 1 < 43 / 10 := by
  have he3 : (20.079 : ℝ) < Real.exp 3 := by
    rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    calc (20.079 : ℝ) < (2.718 : ℝ) ^ 3 := by norm_num
      _ < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by norm_num)
  have he03 : (1.3495 : ℝ) ≤ Real.exp (3 / 10) := by
    have h := Real.sum_le_exp_of_nonneg (x := (3 / 10 : ℝ)) (by norm_num) 4
    have hval : ∑ i ∈ Finset.range 4, (3 / 10 : ℝ) ^ i / (Nat.factorial i : ℝ) = 1.3495 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    linarith
  have he33 : (262 / 10 : ℝ) < Real.exp (33 / 10) := by
    rw [show (33 / 10 : ℝ) = 3 + 3 / 10 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (3 / 10)]
  have hlog := Real.log_lt_log (by norm_num) he33
  rw [Real.log_exp] at hlog
  linarith

/-- **Theorem 4(2):** 1D marginal index entropy `< 4.3` and `sSup < 4.3`. -/
theorem theorem_4_part2 :
    (∀ (σ ρ : ℝ), 0 < σ → 0 < ρ → ∀ B : (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ),
      IsBorelFamily 1 B → (∀ μ, IsCoveringEqualMass 1 σ ρ μ (B μ)) →
      margEntropyK 1 σ ρ B < 43 / 10) ∧
    (∀ BFam : ℝ → ℝ → (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ),
      (∀ σ ρ : ℝ, 0 < σ → 0 < ρ →
        IsBorelFamily 1 (BFam σ ρ) ∧ ∀ μ, IsCoveringEqualMass 1 σ ρ μ (BFam σ ρ μ)) →
      sSup { h : ℝ | ∃ σ ρ : ℝ, 0 < σ ∧ 0 < ρ ∧ h = margEntropyK 1 σ ρ (BFam σ ρ) } < 43 / 10) := by
  refine ⟨fun σ ρ hσ hρ B hBFam hB =>
    lt_of_le_of_lt (margEntropyK_le_log_262 hσ hρ B hBFam hB) log_262_add_one_lt,
    fun BFam hFam => ?_⟩
  set S : Set ℝ := { h : ℝ | ∃ σ ρ : ℝ, 0 < σ ∧ 0 < ρ ∧ h = margEntropyK 1 σ ρ (BFam σ ρ) }
  have hne : S.Nonempty := ⟨margEntropyK 1 1 1 (BFam 1 1), 1, 1, zero_lt_one, zero_lt_one, rfl⟩
  have hle : sSup S ≤ Real.log (262 / 10) + 1 := by
    refine csSup_le hne fun h hh => ?_
    rcases hh with ⟨σ, ρ, hσ, hρ, rfl⟩
    exact margEntropyK_le_log_262 hσ hρ (BFam σ ρ) (hFam σ ρ hσ hρ).1 (hFam σ ρ hσ hρ).2
  exact lt_of_le_of_lt hle log_262_add_one_lt

/-! ### Theorem 4(3): Exact Pointwise & Prior-Averaged Excess Decomposition (All `d ≥ 1`) -/

lemma measurable_outputX {d : ℕ} {σ ρ : ℝ} (μ : Fin d → ℝ) (B : ℕ → Set (Fin d → ℝ)) :
    Measurable (outputX d σ ρ μ B) := by
  classical
  intro A hA
  have heq : outputX d σ ρ μ B ⁻¹' A =
      (⋃ j : ℕ, { ω | stopTime d σ ρ μ B ω = ((j + 1 : ℕ) : ℕ∞) } ∩ (fun ω => (ω j).1) ⁻¹' A) ∪
      (if (0 : Fin d → ℝ) ∈ A then (⋃ j : ℕ, { ω | stopTime d σ ρ μ B ω = ((j + 1 : ℕ) : ℕ∞) })ᶜ else ∅) := by
    ext ω
    simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, Set.mem_ofPred_eq]
    cases hk : stopTime d σ ρ μ B ω with
    | top =>
      have hout : outputX d σ ρ μ B ω = 0 := by unfold outputX; rw [hk]; rfl
      rw [hout]
      constructor
      · intro h0; right
        simp only [h0, ↓reduceIte, mem_compl_iff, mem_iUnion, Set.mem_ofPred_eq]
        rintro ⟨j, hj⟩
        rw [hk] at hj
        exact WithTop.coe_ne_top hj.symm
      · rintro (⟨j, hj, _⟩ | h)
        · exact absurd hj.symm WithTop.coe_ne_top
        · by_cases h0 : (0 : Fin d → ℝ) ∈ A
          · exact h0
          · simp only [h0, ↓reduceIte] at h; exact h.elim
    | coe k =>
      cases k with
      | zero =>
        exfalso
        have hge1 : ((1 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ B ω :=
          le_sInf fun m ⟨j, hm, _⟩ => by rw [hm]; exact_mod_cast Nat.succ_pos j
        rw [hk] at hge1; norm_cast at hge1
      | succ j0 =>
        have hout : outputX d σ ρ μ B ω = (ω j0).1 := by unfold outputX; rw [hk]
        rw [hout]
        constructor
        · intro hmem; left; exact ⟨j0, rfl, hmem⟩
        · rintro (⟨j, hj, hmem⟩ | h)
          · have : j0 = j := Nat.succ.inj (Nat.cast_inj.mp hj)
            subst this; exact hmem
          · exfalso
            by_cases h0 : (0 : Fin d → ℝ) ∈ A
            · simp only [h0, ↓reduceIte, mem_compl_iff, mem_iUnion, Set.mem_ofPred_eq] at h
              exact h ⟨j0, hk⟩
            · simp only [h0, ↓reduceIte] at h; exact h
  rw [heq]
  refine (MeasurableSet.iUnion fun j => (measurableSet_stopTime_eq μ B j).inter
    (hA.preimage (measurable_fst.comp (measurable_pi_apply j)))).union ?_
  split_ifs
  · exact (MeasurableSet.iUnion (measurableSet_stopTime_eq μ B)).compl
  · exact MeasurableSet.empty

/-- Measurability of `alphaDensity d σ ρ μ j x` in `x` (and jointly in `(μ, x)`). -/
lemma measurable_alphaDensity_joint {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (j : ℕ) :
    Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => alphaDensity d σ ρ p.1 j p.2) := by
  have hm_r : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => densityRatio σ ρ p.1 p.2) :=
    (continuous_densityRatio_joint σ ρ).measurable
  have hm_L : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => agrsLevel d σ ρ p.1 j) :=
    ((continuous_agrsLevel_and_survival hd hσ hρ j).1.measurable).comp measurable_fst
  have hm_S : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => agrsSurvival d σ ρ p.1 (j + 1)) :=
    ((continuous_agrsLevel_and_survival hd hσ hρ j).2.measurable).comp measurable_fst
  unfold alphaDensity
  exact Measurable.ite (measurableSet_le hm_L hm_r)
    ((hm_r.sub hm_L).min (hm_S.div_const _)) measurable_const

lemma measurable_alphaDensity {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) (j : ℕ) :
    Measurable (alphaDensity d σ ρ μ j) :=
  (measurable_alphaDensity_joint hd hσ hρ j).comp (measurable_const.prodMk measurable_id)

/-- Exact `withDensity` representation of `condOutputLaw d σ ρ μ₀ B (j + 1)` with respect to
both `proposalMeasure d σ ρ` and `targetMeasure d μ₀ ρ`. -/
lemma condOutputLaw_eq_withDensity {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ₀ : Fin d → ℝ) {B : ℕ → Set (Fin d → ℝ)} (hB : IsCoveringEqualMass d σ ρ μ₀ B) (j : ℕ) :
    condOutputLaw d σ ρ μ₀ B (j + 1) =
      (proposalMeasure d σ ρ).withDensity
        (fun x => ENNReal.ofReal (alphaDensity d σ ρ μ₀ j x / pmfK d σ ρ μ₀ B (j + 1))) ∧
    condOutputLaw d σ ρ μ₀ B (j + 1) =
      (targetMeasure d μ₀ ρ).withDensity
        (fun x => ENNReal.ofReal (alphaDensity d σ ρ μ₀ j x /
          (pmfK d σ ρ μ₀ B (j + 1) * densityRatio σ ρ μ₀ x))) := by
  have : IsProbabilityMeasure (agrsLaw d σ ρ B) := agrsLaw_isProb hd hσ hρ μ₀ hB
  have hlayer := agrsLaw_exact_layer hd hσ hρ μ₀ hB
  have hp_pos : 0 < pmfK d σ ρ μ₀ B (j + 1) := pmfK_pos hd hσ hρ μ₀ hB j
  have hmeas_out : Measurable (outputX d σ ρ μ₀ B) := measurable_outputX μ₀ B
  have h1 : condOutputLaw d σ ρ μ₀ B (j + 1) =
      (proposalMeasure d σ ρ).withDensity
        (fun x => ENNReal.ofReal (alphaDensity d σ ρ μ₀ j x / pmfK d σ ρ μ₀ B (j + 1))) := by
    ext A hA
    unfold condOutputLaw
    rw [Measure.map_apply hmeas_out hA, cond_apply (measurableSet_stopTime_eq μ₀ B j),
      withDensity_apply _ hA]
    have hinter : { ω | stopTime d σ ρ μ₀ B ω = ((j + 1 : ℕ) : ℕ∞) } ∩ outputX d σ ρ μ₀ B ⁻¹' A =
        { ω | stopTime d σ ρ μ₀ B ω = ((j + 1 : ℕ) : ℕ∞) ∧ outputX d σ ρ μ₀ B ω ∈ A } := rfl
    rw [hinter, hlayer.2 j A hA]
    have hpmf_enn : agrsLaw d σ ρ B { ω | stopTime d σ ρ μ₀ B ω = ((j + 1 : ℕ) : ℕ∞) } =
        ENNReal.ofReal (pmfK d σ ρ μ₀ B (j + 1)) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [hpmf_enn, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hp_pos).ne')]
    refine setLIntegral_congr_fun hA fun x _ => ?_
    rw [← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hp_pos.le),
      inv_mul_eq_div]
  have h2 : condOutputLaw d σ ρ μ₀ B (j + 1) =
      (targetMeasure d μ₀ ρ).withDensity
        (fun x => ENNReal.ofReal (alphaDensity d σ ρ μ₀ j x /
          (pmfK d σ ρ μ₀ B (j + 1) * densityRatio σ ρ μ₀ x))) := by
    ext A hA
    have hg_meas : Measurable (fun a : Fin d → ℝ =>
        A.indicator (fun a => ENNReal.ofReal (alphaDensity d σ ρ μ₀ j a /
          (pmfK d σ ρ μ₀ B (j + 1) * densityRatio σ ρ μ₀ a))) a) :=
      (((measurable_alphaDensity hd hσ hρ μ₀ j).div
        (measurable_const.mul (densityRatio_measurable σ ρ μ₀))).ennreal_ofReal).indicator hA
    rw [h1, withDensity_apply _ hA, targetMeasure_eq_withDensity_proposalMeasure d hσ hρ μ₀,
      withDensity_apply _ hA, ← lintegral_indicator hA, ← lintegral_indicator hA,
      lintegral_withDensity_eq_lintegral_mul (proposalMeasure d σ ρ)
        (densityRatio_measurable σ ρ μ₀).ennreal_ofReal hg_meas]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx, Pi.mul_apply]
      have hr := densityRatio_pos hσ hρ μ₀ x
      rw [← ENNReal.ofReal_mul hr.le]
      congr 1; field_simp [hr.ne', hp_pos.ne']
    · simp [hx]
  exact ⟨h1, h2⟩

/-- Canonical `B`-independent acceptance probability `β_{j+1}^{μ}(x) = min 1 (max 0 (w_j (r_μ(x) - L_j^μ) / S_{j+1}^μ))`. -/
noncomputable def canonBeta {d : ℕ} (σ ρ : ℝ) (μ : Fin d → ℝ) (j : ℕ) (x : Fin d → ℝ) : ℝ :=
  min 1 (max 0 (refMass d σ ρ j * (densityRatio σ ρ μ x - agrsLevel d σ ρ μ j) /
    agrsSurvival d σ ρ μ (j + 1)))

lemma canonBeta_eq_acceptProb_of_pos {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) {B : ℕ → Set (Fin d → ℝ)} (hB : IsCoveringEqualMass d σ ρ μ B)
    (j : ℕ) {x : Fin d → ℝ} (hx : agrsLevel d σ ρ μ j < densityRatio σ ρ μ x) :
    acceptProb d σ ρ μ B (j + 1) x = canonBeta σ ρ μ j x ∧
    canonBeta σ ρ μ j x ∈ Ioc (0 : ℝ) 1 ∧
    alphaDensity d σ ρ μ j x = (agrsSurvival d σ ρ μ (j + 1) / refMass d σ ρ j) * canonBeta σ ρ μ j x := by
  have hw : 0 < refMass d σ ρ j := (refSeq_strict_mono hd hσ hρ j).2.2.2.1
  have hS : 0 < agrsSurvival d σ ρ μ (j + 1) := agrsSurvival_pos hd hσ hρ μ j
  have hxH : x ∈ superlevelSet d σ ρ μ (agrsLevel d σ ρ μ j) := hx.le
  have hxB : x ∈ B (j + 1) := (hB j).2.2 hxH
  have h1 : acceptProb d σ ρ μ B (j + 1) x = canonBeta σ ρ μ j x := by
    simp only [acceptProb, canonBeta, algoSurvival_eq_agrsSurvival hB (j + 1),
      algoLevel_eq_agrsLevel hB j, (hB j).2.1, hS, ↓reduceIte, min_comm, max_comm]
  have hpos : 0 < refMass d σ ρ j * (densityRatio σ ρ μ x - agrsLevel d σ ρ μ j) /
      agrsSurvival d σ ρ μ (j + 1) := div_pos (mul_pos hw (sub_pos.mpr hx)) hS
  have hmem : canonBeta σ ρ μ j x ∈ Ioc (0 : ℝ) 1 := by
    unfold canonBeta
    rw [max_eq_right hpos.le]
    exact ⟨lt_min zero_lt_one hpos, min_le_left _ _⟩
  have hα : alphaDensity d σ ρ μ j x =
      (agrsSurvival d σ ρ μ (j + 1) / refMass d σ ρ j) * canonBeta σ ρ μ j x := by
    rw [← alphaDensity_eq_acceptProb hd hσ hρ μ hB j x, Set.indicator_of_mem hxB, h1]
  exact ⟨h1, hmem, hα⟩

/-- Sum of `alphaDensity` over all layers equals `densityRatio` `P`-a.e. -/
lemma tsum_alphaDensity_ae_eq {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) :
    (∀ N : ℕ, ∀ x : Fin d → ℝ,
      ∑ j ∈ Finset.range N, alphaDensity d σ ρ μ j x = min (densityRatio σ ρ μ x) (agrsLevel d σ ρ μ N)) ∧
    (∀ᵐ x ∂(proposalMeasure d σ ρ), ∑' j : ℕ, alphaDensity d σ ρ μ j x = densityRatio σ ρ μ x) := by
  have hpart : ∀ N : ℕ, ∀ x : Fin d → ℝ,
      ∑ j ∈ Finset.range N, alphaDensity d σ ρ μ j x = min (densityRatio σ ρ μ x) (agrsLevel d σ ρ μ N) := by
    intro N x
    induction N with
    | zero =>
      simp [agrsLevel, min_eq_right (densityRatio_pos hσ hρ μ x).le]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hL_next : agrsLevel d σ ρ μ (N + 1) =
          agrsLevel d σ ρ μ N + agrsSurvival d σ ρ μ (N + 1) / refMass d σ ρ N := rfl
      have hL_lt := agrsLevel_strictMono hd hσ hρ μ (Nat.lt_succ_self N)
      unfold alphaDensity
      by_cases h1 : agrsLevel d σ ρ μ N ≤ densityRatio σ ρ μ x
      · simp only [h1, ↓reduceIte, min_eq_right h1]
        by_cases h2 : agrsLevel d σ ρ μ (N + 1) ≤ densityRatio σ ρ μ x
        · rw [min_eq_right h2, min_eq_right (by linarith)]; linarith
        · have h2' : densityRatio σ ρ μ x < agrsLevel d σ ρ μ (N + 1) := not_le.mp h2
          rw [min_eq_left h2'.le, min_eq_left (by linarith)]; ring
      · have h1' : densityRatio σ ρ μ x < agrsLevel d σ ρ μ N := not_le.mp h1
        simp only [h1, ↓reduceIte, add_zero, min_eq_left h1'.le, min_eq_left (le_trans h1'.le hL_lt.le)]
  refine ⟨hpart, ?_⟩
  have hle_all : ∀ x : Fin d → ℝ, (∑' j : ℕ, ENNReal.ofReal (alphaDensity d σ ρ μ j x)) ≤
      ENNReal.ofReal (densityRatio σ ρ μ x) := by
    intro x
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
    calc ∑ j ∈ s, ENNReal.ofReal (alphaDensity d σ ρ μ j x)
        ≤ ∑ j ∈ Finset.range N, ENNReal.ofReal (alphaDensity d σ ρ μ j x) :=
          Finset.sum_le_sum_of_subset hN
      _ = ENNReal.ofReal (∑ j ∈ Finset.range N, alphaDensity d σ ρ μ j x) :=
          (ENNReal.ofReal_sum_of_nonneg fun j _ => alphaDensity_nonneg hd hσ hρ μ j x).symm
      _ ≤ ENNReal.ofReal (densityRatio σ ρ μ x) := by
          rw [hpart N x]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  -- Obtain canonical spherical covering family B_μ to use theorem_1_part5
  obtain ⟨_, Bball, _, _, hball⟩ := theorem_1_part3 hd hσ hρ
  have hB : IsCoveringEqualMass d σ ρ μ (Bball μ) := (hball μ).2.1
  have hlin_eq : (∫⁻ x, (∑' j : ℕ, ENNReal.ofReal (alphaDensity d σ ρ μ j x)) ∂(proposalMeasure d σ ρ)) =
      ∫⁻ x, ENNReal.ofReal (densityRatio σ ρ μ x) ∂(proposalMeasure d σ ρ) := by
    rw [lintegral_tsum fun j => (measurable_alphaDensity hd hσ hρ μ j).ennreal_ofReal.aemeasurable]
    have hlayer := agrsLaw_exact_layer hd hσ hρ μ hB
    have hlhs : (∑' j : ℕ, ∫⁻ x, ENNReal.ofReal (alphaDensity d σ ρ μ j x) ∂(proposalMeasure d σ ρ)) = 1 := by
      have heq_j : ∀ j : ℕ, (∫⁻ x, ENNReal.ofReal (alphaDensity d σ ρ μ j x) ∂(proposalMeasure d σ ρ)) =
          agrsLaw d σ ρ (Bball μ) { ω | stopTime d σ ρ μ (Bball μ) ω = ((j + 1 : ℕ) : ℕ∞) } := by
        intro j
        have h := hlayer.2 j Set.univ MeasurableSet.univ
        rw [Measure.restrict_univ] at h
        have hset : { ω | stopTime d σ ρ μ (Bball μ) ω = ((j + 1 : ℕ) : ℕ∞) ∧
            outputX d σ ρ μ (Bball μ) ω ∈ Set.univ } =
            { ω | stopTime d σ ρ μ (Bball μ) ω = ((j + 1 : ℕ) : ℕ∞) } := by ext ω; simp
        rw [hset] at h; exact h.symm
      simp_rw [heq_j]
      have hdisj : Pairwise (Function.onFun Disjoint fun j : ℕ =>
          { ω | stopTime d σ ρ μ (Bball μ) ω = ((j + 1 : ℕ) : ℕ∞) }) := by
        intro i j hij; refine Set.disjoint_left.mpr fun ω hi hj => ?_
        simp only [Set.mem_ofPred_eq] at hi hj; rw [hi] at hj
        exact hij (Nat.succ.inj (Nat.cast_inj.mp hj))
      have hunion : ⋃ j : ℕ, { ω | stopTime d σ ρ μ (Bball μ) ω = ((j + 1 : ℕ) : ℕ∞) } =
          { ω | stopTime d σ ρ μ (Bball μ) ω < ⊤ } := by
        ext ω; simp only [mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨j, hj⟩; rw [hj]; exact WithTop.coe_lt_top _
        · intro hlt
          obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
          cases k with
          | zero =>
            exfalso
            have hge1 : ((1 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ (Bball μ) ω :=
              le_sInf fun m ⟨j, hm, _⟩ => by rw [hm]; exact_mod_cast Nat.succ_pos j
            rw [← hk] at hge1; norm_cast at hge1
          | succ j => exact ⟨j, hk.symm⟩
      rw [← measure_iUnion hdisj (measurableSet_stopTime_eq μ (Bball μ)), hunion]
      exact (theorem_1_part5 hd hσ hρ μ hB).1
    have hrhs : (∫⁻ x, ENNReal.ofReal (densityRatio σ ρ μ x) ∂(proposalMeasure d σ ρ)) = 1 := by
      have h := targetMeasure_eq_withDensity_proposalMeasure d hσ hρ μ
      have h1 : targetMeasure d μ ρ Set.univ = 1 := measure_univ
      rw [h, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
      exact h1
    rw [hlhs, hrhs]
  have hae_enn : (fun x => ∑' j : ℕ, ENNReal.ofReal (alphaDensity d σ ρ μ j x)) =ᵐ[proposalMeasure d σ ρ]
      fun x => ENNReal.ofReal (densityRatio σ ρ μ x) := by
    refine ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ hle_all) ?_
      (densityRatio_measurable σ ρ μ).ennreal_ofReal.aemeasurable (le_of_eq hlin_eq.symm)
    rw [hlin_eq]
    have h := targetMeasure_eq_withDensity_proposalMeasure d hσ hρ μ
    have h1 : targetMeasure d μ ρ Set.univ = 1 := measure_univ
    rw [h, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    rw [h1]; exact ENNReal.one_ne_top
  filter_upwards [hae_enn] with x hx
  have hs : Summable (fun j : ℕ => alphaDensity d σ ρ μ j x) :=
    (ENNReal.summable_toReal (by rw [hx]; exact ENNReal.ofReal_ne_top)).congr fun j =>
      ENNReal.toReal_ofReal (alphaDensity_nonneg hd hσ hρ μ j x)
  have h1 := ENNReal.ofReal_tsum_of_nonneg (fun j => alphaDensity_nonneg hd hσ hρ μ j x) hs
  rw [hx] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg fun j => alphaDensity_nonneg hd hσ hρ μ j x)
    (densityRatio_pos hσ hρ μ x).le).mp h1

/-- Pointwise part of **Theorem 4(3)** in every dimension `d ≥ 1` (Eq. 4.5). -/
theorem theorem_4_part3_pointwise {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ₀ : Fin d → ℝ) {B : ℕ → Set (Fin d → ℝ)} (hB : IsCoveringEqualMass d σ ρ μ₀ B) :
    (∀ j : ℕ, 0 < pmfK d σ ρ μ₀ B (j + 1)) ∧
    (∀ᵐ ω ∂(agrsLaw d σ ρ B),
      ∃ j : ℕ, stopTime d σ ρ μ₀ B ω = ((j + 1 : ℕ) : ℕ∞) ∧
        algoLevel d σ ρ μ₀ B j < densityRatio σ ρ μ₀ (outputX d σ ρ μ₀ B ω) ∧
        outputX d σ ρ μ₀ B ω ∈ B (j + 1) ∧
        algoSurvival d σ ρ μ₀ B (j + 1) ∈ Ioc 0 1 ∧
        acceptProb d σ ρ μ₀ B (j + 1) (outputX d σ ρ μ₀ B ω) ∈ Ioc 0 1) ∧
    Summable (fun j : ℕ =>
      let p := pmfK d σ ρ μ₀ B (j + 1); if p ≤ 0 then 0 else -p * Real.log p) ∧
    Integrable
      (fun ω => -Real.log (proposalMeasure d σ ρ (B (stopTime d σ ρ μ₀ B ω).toNat)).toReal)
      (agrsLaw d σ ρ B) ∧
    Summable (fun j : ℕ => pmfK d σ ρ μ₀ B (j + 1) *
      klMeasures (condOutputLaw d σ ρ μ₀ B (j + 1)) (targetMeasure d μ₀ ρ)) ∧
    Integrable
      (fun ω => -Real.log (algoSurvival d σ ρ μ₀ B (stopTime d σ ρ μ₀ B ω).toNat))
      (agrsLaw d σ ρ B) ∧
    Integrable
      (fun ω => -Real.log (acceptProb d σ ρ μ₀ B (stopTime d σ ρ μ₀ B ω).toNat
        (outputX d σ ρ μ₀ B ω)))
      (agrsLaw d σ ρ B) ∧
    0 ≤ condMutualInfoXK d σ ρ μ₀ B ∧
    0 < expectedNegLogSurv d σ ρ μ₀ B ∧
    0 < expectedNegLogBeta d σ ρ μ₀ B ∧
    condEntropyK d σ ρ μ₀ B + expectedNegLogMass d σ ρ μ₀ B - klGauss d σ ρ μ₀ =
      condMutualInfoXK d σ ρ μ₀ B + expectedNegLogSurv d σ ρ μ₀ B +
        expectedNegLogBeta d σ ρ μ₀ B := by
  have : IsProbabilityMeasure (agrsLaw d σ ρ B) := agrsLaw_isProb hd hσ hρ μ₀ hB
  have hlayer := agrsLaw_exact_layer hd hσ hρ μ₀ hB
  have hp_pos : ∀ j : ℕ, 0 < pmfK d σ ρ μ₀ B (j + 1) := fun j => pmfK_pos hd hσ hρ μ₀ hB j
  have hrt := expectedRuntime_eq_tsum_survival hd hσ hρ μ₀ hB
  have hpmf_sum : HasSum (fun j : ℕ => pmfK d σ ρ μ₀ B (j + 1)) 1 :=
    (pmfK_hasSum_and_mean hd hσ hρ μ₀ hB).1
  have hpmf_mean : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * pmfK d σ ρ μ₀ B (j + 1)) :=
    (pmfK_hasSum_and_mean hd hσ hρ μ₀ hB).2.1
  -- 1. Almost-sure support property
  have hae_supp : ∀ᵐ ω ∂(agrsLaw d σ ρ B),
      ∃ j : ℕ, stopTime d σ ρ μ₀ B ω = ((j + 1 : ℕ) : ℕ∞) ∧
        algoLevel d σ ρ μ₀ B j < densityRatio σ ρ μ₀ (outputX d σ ρ μ₀ B ω) ∧
        outputX d σ ρ μ₀ B ω ∈ B (j + 1) ∧
        algoSurvival d σ ρ μ₀ B (j + 1) ∈ Ioc 0 1 ∧
        acceptProb d σ ρ μ₀ B (j + 1) (outputX d σ ρ μ₀ B ω) ∈ Ioc 0 1 := by
    have hae_fin : ∀ᵐ ω ∂(agrsLaw d σ ρ B), stopTime d σ ρ μ₀ B ω < ⊤ := by
      rw [ae_iff]
      have hunion : { ω | stopTime d σ ρ μ₀ B ω < ⊤ } =
          ⋃ j : ℕ, { ω | stopTime d σ ρ μ₀ B ω = ((j + 1 : ℕ) : ℕ∞) } := by
        ext ω; simp only [Set.mem_ofPred_eq, mem_iUnion]
        constructor
        · intro hlt
          obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
          cases k with
          | zero =>
            exfalso
            have hge1 : ((1 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ₀ B ω :=
              le_sInf fun m ⟨j, hm, _⟩ => by rw [hm]; exact_mod_cast Nat.succ_pos j
            rw [← hk] at hge1; norm_cast at hge1
          | succ j => exact ⟨j, hk.symm⟩
        · rintro ⟨j, hj⟩; rw [hj]; exact WithTop.coe_lt_top _
      have hmeas : MeasurableSet { ω | stopTime d σ ρ μ₀ B ω < ⊤ } := by
        rw [hunion]; exact MeasurableSet.iUnion (measurableSet_stopTime_eq μ₀ B)
      have hcomp : { ω | ¬stopTime d σ ρ μ₀ B ω < ⊤ } = ({ ω | stopTime d σ ρ μ₀ B ω < ⊤ })ᶜ := rfl
      rw [hcomp, prob_compl_eq_one_sub hmeas, (theorem_1_part5 hd hσ hρ μ₀ hB).1, tsub_self]
    have hae_pos_j : ∀ j : ℕ, ∀ᵐ ω ∂(agrsLaw d σ ρ B),
        stopTime d σ ρ μ₀ B ω = ((j + 1 : ℕ) : ℕ∞) →
          agrsLevel d σ ρ μ₀ j < densityRatio σ ρ μ₀ (outputX d σ ρ μ₀ B ω) := by
      intro j
      rw [ae_iff]
      let A : Set (Fin d → ℝ) := { x | densityRatio σ ρ μ₀ x ≤ agrsLevel d σ ρ μ₀ j }
      have hA : MeasurableSet A :=
        (isClosed_le (by unfold densityRatio normSq; fun_prop) continuous_const).measurableSet
      have hset : { ω | ¬(stopTime d σ ρ μ₀ B ω = ((j + 1 : ℕ) : ℕ∞) →
            agrsLevel d σ ρ μ₀ j < densityRatio σ ρ μ₀ (outputX d σ ρ μ₀ B ω)) } =
          { ω | stopTime d σ ρ μ₀ B ω = ((j + 1 : ℕ) : ℕ∞) ∧ outputX d σ ρ μ₀ B ω ∈ A } := by
        ext ω; simp [A]
      rw [hset, hlayer.2 j A hA]
      have hzero : ∀ x ∈ A, ENNReal.ofReal (alphaDensity d σ ρ μ₀ j x) = 0 := fun x hx => by
        unfold alphaDensity
        by_cases h1 : agrsLevel d σ ρ μ₀ j ≤ densityRatio σ ρ μ₀ x
        · have heq : densityRatio σ ρ μ₀ x = agrsLevel d σ ρ μ₀ j := le_antisymm hx h1
          simp only [h1, ↓reduceIte]
          rw [heq, sub_self, min_eq_left (div_nonneg (agrsSurvival_pos hd hσ hρ μ₀ j).le
            (refSeq_strict_mono hd hσ hρ j).2.2.2.1.le), ENNReal.ofReal_zero]
        · simp only [h1, ↓reduceIte, ENNReal.ofReal_zero]
      rw [setLIntegral_congr_fun hA hzero, lintegral_zero]
    filter_upwards [hae_fin, ae_all_iff.mpr hae_pos_j] with ω hfin hall
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
    cases k with
    | zero =>
      exfalso
      have hge1 : ((1 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ₀ B ω :=
        le_sInf fun m ⟨j, hm, _⟩ => by rw [hm]; exact_mod_cast Nat.succ_pos j
      rw [← hk] at hge1; norm_cast at hge1
    | succ j =>
      have hgt := hall j hk.symm
      have hcb := canonBeta_eq_acceptProb_of_pos hd hσ hρ μ₀ hB j hgt
      refine ⟨j, hk.symm, ?_, (hB j).2.2 hgt.le, ?_, ?_⟩
      · rwa [algoLevel_eq_agrsLevel hB j]
      · rw [algoSurvival_eq_agrsSurvival hB (j + 1)]
        exact ⟨agrsSurvival_pos hd hσ hρ μ₀ j, agrsSurvival_le_one hd hσ hρ μ₀ j⟩
      · rw [hcb.1]; exact hcb.2.1
  -- 2. Summability of H[K | μ₀] (Eq. 4.1)
  have hH_summ : Summable (fun j : ℕ =>
      let p := pmfK d σ ρ μ₀ B (j + 1); if p ≤ 0 then 0 else -p * Real.log p) :=
    (entropy_le_log_mean_add_one (fun j => (hp_pos j).le) hpmf_sum hpmf_mean).1
  -- 3. Integrability of -log P(B_K) and exact sum representation (Eq. 4.3)
  have hmass_int : Integrable
      (fun ω => -Real.log (proposalMeasure d σ ρ (B (stopTime d σ ρ μ₀ B ω).toNat)).toReal)
      (agrsLaw d σ ρ B) ∧
      expectedNegLogMass d σ ρ μ₀ B =
        ∑' j : ℕ, pmfK d σ ρ μ₀ B (j + 1) * (-Real.log (refMass d σ ρ j)) ∧
      Summable (fun j : ℕ => pmfK d σ ρ μ₀ B (j + 1) * (-Real.log (refMass d σ ρ j))) := by
    let fM : ℕ → ℝ := fun k => -Real.log (proposalMeasure d σ ρ (B k)).toReal
    have hfM_nn : ∀ k : ℕ, 0 ≤ fM k := fun k => by
      dsimp only [fM]
      have hle1 : (proposalMeasure d σ ρ (B k)).toReal ≤ 1 := by
        have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := proposalMeasure d σ ρ) (s := B k))
        simpa using this
      exact neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg hle1)
    obtain ⟨cstar, hcstar_pos, hcstar_le⟩ := exists_refMass_exp_lower hd hσ hρ
    have hs_mass : Summable (fun j : ℕ => pmfK d σ ρ μ₀ B (j + 1) * (-Real.log (refMass d σ ρ j))) := by
      have hdom : Summable (fun j : ℕ => (-Real.log cstar) * pmfK d σ ρ μ₀ B (j + 1) +
          gammaRate d * (((j + 1 : ℕ) : ℝ) * pmfK d σ ρ μ₀ B (j + 1))) :=
        (hpmf_sum.summable.mul_left _).add (hpmf_mean.mul_left _)
      refine Summable.of_nonneg_of_le (fun j => mul_nonneg (hp_pos j).le (by
        have hw1 := (refSeq_strict_mono hd hσ hρ j).2.2.2.1
        have hw_le1 : refMass d σ ρ j ≤ 1 := (refSeq_strict_mono hd hσ hρ j).2.2.2.2.1
        exact neg_nonneg.mpr (Real.log_nonpos hw1.le hw_le1))) (fun j => ?_) hdom
      have hle := hcstar_le j
      have hj_le : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hγj : gammaRate d * (j : ℝ) ≤ gammaRate d * ((j + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hj_le (gammaRate_pos hd).le
      have hmul := mul_le_mul_of_nonneg_left
        (show -Real.log (refMass d σ ρ j) ≤ -Real.log cstar + gammaRate d * ((j + 1 : ℕ) : ℝ) by linarith)
        (hp_pos j).le
      linarith
    have hlin := lintegral_comp_stopTime_eq_couple hd hσ hρ μ₀ hB (fun k => ENNReal.ofReal (fM k))
    have hfM_eq : ∀ j : ℕ, fM (j + 1) = -Real.log (refMass d σ ρ j) := fun j => by
      dsimp only [fM]; rw [(hB j).2.1]
    have hint : Integrable (fun ω => fM (stopTime d σ ρ μ₀ B ω).toNat) (agrsLaw d σ ρ B) := by
      refine ⟨(measurable_comp_stopTime μ₀ B fM).aestronglyMeasurable, ?_⟩
      have hen : ∀ ω, ‖fM (stopTime d σ ρ μ₀ B ω).toNat‖ₑ = ENNReal.ofReal (fM (stopTime d σ ρ μ₀ B ω).toNat) :=
        fun _ => Real.enorm_eq_ofReal (hfM_nn _)
      simp only [HasFiniteIntegral, hen, hlin.1]
      have hrew : (fun j : ℕ => ENNReal.ofReal (fM (j + 1)) * ENNReal.ofReal (pmfK d σ ρ μ₀ B (j + 1))) =
          fun j => ENNReal.ofReal (pmfK d σ ρ μ₀ B (j + 1) * (-Real.log (refMass d σ ρ j))) := by
        ext j; rw [hfM_eq j, mul_comm, ← ENNReal.ofReal_mul (hp_pos j).le]
      rw [hrew, ← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (hp_pos j).le (by
        rw [← hfM_eq j]; exact hfM_nn (j + 1))) hs_mass]
      exact ENNReal.ofReal_lt_top
    have htr := (integral_comp_stopTime_eq_couple hd hσ hρ μ₀ hB fM hfM_nn).2.2 hint
    refine ⟨hint, ?_, hs_mass⟩
    unfold expectedNegLogMass
    rw [htr.2]
    refine tsum_congr fun j => by rw [hfM_eq j, mul_comm]
  -- 4. Integrability, positivity, and exact sum of expectedNegLogSurv
  have hsurv_int : Integrable
      (fun ω => -Real.log (algoSurvival d σ ρ μ₀ B (stopTime d σ ρ μ₀ B ω).toNat))
      (agrsLaw d σ ρ B) ∧
      expectedNegLogSurv d σ ρ μ₀ B =
        ∑' j : ℕ, pmfK d σ ρ μ₀ B (j + 1) * (-Real.log (agrsSurvival d σ ρ μ₀ (j + 1))) ∧
      Summable (fun j : ℕ => pmfK d σ ρ μ₀ B (j + 1) * (-Real.log (agrsSurvival d σ ρ μ₀ (j + 1)))) ∧
      0 < expectedNegLogSurv d σ ρ μ₀ B := by
    let fS : ℕ → ℝ := fun k => -Real.log (algoSurvival d σ ρ μ₀ B k)
    have hfS_eq : ∀ j : ℕ, fS (j + 1) = -Real.log (agrsSurvival d σ ρ μ₀ (j + 1)) := fun j => by
      dsimp only [fS]; rw [algoSurvival_eq_agrsSurvival hB (j + 1)]
    have hfS_nn : ∀ k : ℕ, 0 ≤ fS k := fun k => by
      cases k with
      | zero => simp [fS, algoSurvival, survivalAt]
      | succ j =>
        rw [hfS_eq j]
        exact neg_nonneg.mpr (Real.log_nonpos (agrsSurvival_pos hd hσ hρ μ₀ j).le (agrsSurvival_le_one hd hσ hρ μ₀ j))
    have hs_surv : Summable (fun j : ℕ => pmfK d σ ρ μ₀ B (j + 1) * (-Real.log (agrsSurvival d σ ρ μ₀ (j + 1)))) :=
      summable_of_sum_range_le (c := 1)
        (fun j => mul_nonneg (hp_pos j).le (neg_nonneg.mpr (Real.log_nonpos (agrsSurvival_pos hd hσ hρ μ₀ j).le (agrsSurvival_le_one hd hσ hρ μ₀ j))))
        (fun N => neg_sum_pmf_mul_log_survival_le_one hd hσ hρ μ₀ hB N)
    have hlin := lintegral_comp_stopTime_eq_couple hd hσ hρ μ₀ hB (fun k => ENNReal.ofReal (fS k))
    have hint : Integrable (fun ω => fS (stopTime d σ ρ μ₀ B ω).toNat) (agrsLaw d σ ρ B) := by
      refine ⟨(measurable_comp_stopTime μ₀ B fS).aestronglyMeasurable, ?_⟩
      have hen : ∀ ω, ‖fS (stopTime d σ ρ μ₀ B ω).toNat‖ₑ = ENNReal.ofReal (fS (stopTime d σ ρ μ₀ B ω).toNat) :=
        fun _ => Real.enorm_eq_ofReal (hfS_nn _)
      simp only [HasFiniteIntegral, hen, hlin.1]
      have hrew : (fun j : ℕ => ENNReal.ofReal (fS (j + 1)) * ENNReal.ofReal (pmfK d σ ρ μ₀ B (j + 1))) =
          fun j => ENNReal.ofReal (pmfK d σ ρ μ₀ B (j + 1) * (-Real.log (agrsSurvival d σ ρ μ₀ (j + 1)))) := by
        ext j; rw [hfS_eq j, mul_comm, ← ENNReal.ofReal_mul (hp_pos j).le]
      rw [hrew, ← ENNReal.ofReal_tsum_of_nonneg
        (fun j => mul_nonneg (hp_pos j).le (by rw [← hfS_eq j]; exact hfS_nn (j + 1))) hs_surv]
      exact ENNReal.ofReal_lt_top
    have htr := (integral_comp_stopTime_eq_couple hd hσ hρ μ₀ hB fS hfS_nn).2.2 hint
    have heq_val : expectedNegLogSurv d σ ρ μ₀ B =
        ∑' j : ℕ, pmfK d σ ρ μ₀ B (j + 1) * (-Real.log (agrsSurvival d σ ρ μ₀ (j + 1))) := by
      unfold expectedNegLogSurv; rw [htr.2]; refine tsum_congr fun j => by rw [hfS_eq j, mul_comm]
    have hpos_val : 0 < expectedNegLogSurv d σ ρ μ₀ B := by
      rw [heq_val]
      have hle := hs_surv.le_tsum 1 fun j _ =>
        mul_nonneg (hp_pos j).le (by rw [← hfS_eq j]; exact hfS_nn (j + 1))
      have hS2_lt1 : agrsSurvival d σ ρ μ₀ 2 < 1 := by
        have hS1 : agrsSurvival d σ ρ μ₀ 1 = 1 := by
          simp [agrsSurvival, agrsLevel, survivalAt, superlevelSet_zero d hσ hρ μ₀]
        have hp1 := hp_pos 0
        have heq1 := pmfK_eq_sub_survival hd hσ hρ μ₀ hB 0
        linarith
      have hterm_pos : 0 < pmfK d σ ρ μ₀ B 2 * (-Real.log (agrsSurvival d σ ρ μ₀ 2)) :=
        mul_pos (hp_pos 1) (neg_pos.mpr (Real.log_neg (agrsSurvival_pos hd hσ hρ μ₀ 1) hS2_lt1))
      linarith
    exact ⟨hint, heq_val, hs_surv, hpos_val⟩
  -- 5. Per-layer KL and beta identities on proposalMeasure d σ ρ
  have hlogr_Q_int : Integrable (fun x => Real.log (densityRatio σ ρ μ₀ x)) (targetMeasure d μ₀ ρ) :=
    integrable_log_densityRatio_target hσ hρ μ₀
  have hlogr_P_int : Integrable (fun x => densityRatio σ ρ μ₀ x * Real.log (densityRatio σ ρ μ₀ x))
      (proposalMeasure d σ ρ) := by
    have h := (integrable_withDensity_iff
      (densityRatio_measurable σ ρ μ₀).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp
      (targetMeasure_eq_withDensity_proposalMeasure d hσ hρ μ₀ ▸ hlogr_Q_int)
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofReal (densityRatio_pos hσ hρ μ₀ x).le, mul_comm]
  have hlayer_ident : ∀ j : ℕ,
      let p := pmfK d σ ρ μ₀ B (j + 1)
      let βInt := ∫ x, alphaDensity d σ ρ μ₀ j x * (-Real.log (canonBeta σ ρ μ₀ j x)) ∂(proposalMeasure d σ ρ)
      0 ≤ klMeasures (condOutputLaw d σ ρ μ₀ B (j + 1)) (targetMeasure d μ₀ ρ) ∧
      Integrable (fun x => alphaDensity d σ ρ μ₀ j x * (-Real.log (canonBeta σ ρ μ₀ j x))) (proposalMeasure d σ ρ) ∧
      (∫⁻ x, ENNReal.ofReal (alphaDensity d σ ρ μ₀ j x * (-Real.log (acceptProb d σ ρ μ₀ B (j + 1) x)))
        ∂(proposalMeasure d σ ρ)) = ENNReal.ofReal βInt ∧
      p * klMeasures (condOutputLaw d σ ρ μ₀ B (j + 1)) (targetMeasure d μ₀ ρ) +
        p * (-Real.log (agrsSurvival d σ ρ μ₀ (j + 1))) + βInt =
        (-p * Real.log p) + p * (-Real.log (refMass d σ ρ j)) -
          ∫ x, alphaDensity d σ ρ μ₀ j x * Real.log (densityRatio σ ρ μ₀ x) ∂(proposalMeasure d σ ρ) := by
    intro j
    set p := pmfK d σ ρ μ₀ B (j + 1)
    have hp : 0 < p := hp_pos j
    have hw : 0 < refMass d σ ρ j := (refSeq_strict_mono hd hσ hρ j).2.2.2.1
    have hS : 0 < agrsSurvival d σ ρ μ₀ (j + 1) := agrsSurvival_pos hd hσ hρ μ₀ j
    have hwd := condOutputLaw_eq_withDensity hd hσ hρ μ₀ hB j
    let h_den : (Fin d → ℝ) → ℝ := fun x =>
      alphaDensity d σ ρ μ₀ j x / (p * densityRatio σ ρ μ₀ x)
    have hh_meas : Measurable h_den :=
      (measurable_alphaDensity hd hσ hρ μ₀ j).div
        (measurable_const.mul (densityRatio_measurable σ ρ μ₀))
    have hh_nn : ∀ x, 0 ≤ h_den x := fun x =>
      div_nonneg (alphaDensity_nonneg hd hσ hρ μ₀ j x) (mul_nonneg hp.le (densityRatio_pos hσ hρ μ₀ x).le)
    have hh_le : ∀ x, h_den x ≤ 1 / p := fun x => by
      dsimp only [h_den]
      have hα_le : alphaDensity d σ ρ μ₀ j x ≤ densityRatio σ ρ μ₀ x := by
        unfold alphaDensity
        by_cases h1 : agrsLevel d σ ρ μ₀ j ≤ densityRatio σ ρ μ₀ x
        · simp only [h1, ↓reduceIte]
          exact le_trans (min_le_left _ _) (by linarith [agrsLevel_nonneg hd hσ hρ μ₀ j])
        · simp only [h1, ↓reduceIte]; exact (densityRatio_pos hσ hρ μ₀ x).le
      have hr := densityRatio_pos hσ hρ μ₀ x
      rw [div_le_div_iff₀ (mul_pos hp hr) hp]
      nlinarith
    -- Compute rnDeriv (condOutputLaw (j + 1)) (targetMeasure d μ₀ ρ) =ᵐ h_den
    have hrn_ae_Q : (condOutputLaw d σ ρ μ₀ B (j + 1)).rnDeriv (targetMeasure d μ₀ ρ) =ᵐ[targetMeasure d μ₀ ρ]
        fun x => ENNReal.ofReal (h_den x) := by
      rw [hwd.2]
      exact Measure.rnDeriv_withDensity (targetMeasure d μ₀ ρ) hh_meas.ennreal_ofReal
    have hac : condOutputLaw d σ ρ μ₀ B (j + 1) ≪ targetMeasure d μ₀ ρ := by
      rw [hwd.2]; exact withDensity_absolutelyContinuous _ _
    have hrn_ae_cond : (condOutputLaw d σ ρ μ₀ B (j + 1)).rnDeriv (targetMeasure d μ₀ ρ) =ᵐ[condOutputLaw d σ ρ μ₀ B (j + 1)]
        fun x => ENNReal.ofReal (h_den x) := hac.ae_eq hrn_ae_Q
    -- Rewrite klMeasures as integral against proposalMeasure d σ ρ
    have hkl_eq : klMeasures (condOutputLaw d σ ρ μ₀ B (j + 1)) (targetMeasure d μ₀ ρ) =
        ∫ x, (alphaDensity d σ ρ μ₀ j x / p) * Real.log (h_den x) ∂(proposalMeasure d σ ρ) := by
      unfold klMeasures
      rw [integral_congr_ae (hrn_ae_cond.mono fun x hx => by rw [hx, ENNReal.toReal_ofReal (hh_nn x)]),
        hwd.1, integral_withDensity_eq_integral_toReal_smul
          ((measurable_alphaDensity hd hσ hρ μ₀ j).div_const p).ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (alphaDensity_nonneg hd hσ hρ μ₀ j x) hp.le)]
    -- Integrability of (α_j / p) * log(h_den) on P (bounded by e^{-1}/p + (1/p) |log(1/p)| on Q_μ₀!)
    have hα_int_P : Integrable (fun x => alphaDensity d σ ρ μ₀ j x) (proposalMeasure d σ ρ) ∧
        ∫ x, alphaDensity d σ ρ μ₀ j x ∂(proposalMeasure d σ ρ) = p := by
      have hlin_α : ∫⁻ x, ENNReal.ofReal (alphaDensity d σ ρ μ₀ j x) ∂(proposalMeasure d σ ρ) = ENNReal.ofReal p := by
        have h := hlayer.2 j Set.univ MeasurableSet.univ
        rw [Measure.restrict_univ] at h
        have hset : { ω | stopTime d σ ρ μ₀ B ω = ((j + 1 : ℕ) : ℕ∞) ∧ outputX d σ ρ μ₀ B ω ∈ Set.univ } =
            { ω | stopTime d σ ρ μ₀ B ω = ((j + 1 : ℕ) : ℕ∞) } := by ext ω; simp
        rw [hset] at h
        rw [← h]; exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      have hint : Integrable (fun x => alphaDensity d σ ρ μ₀ j x) (proposalMeasure d σ ρ) := by
        refine ⟨(measurable_alphaDensity hd hσ hρ μ₀ j).aestronglyMeasurable, ?_⟩
        have hen : ∀ x, ‖alphaDensity d σ ρ μ₀ j x‖ₑ = ENNReal.ofReal (alphaDensity d σ ρ μ₀ j x) :=
          fun x => Real.enorm_eq_ofReal (alphaDensity_nonneg hd hσ hρ μ₀ j x)
        simp only [HasFiniteIntegral, hen, hlin_α]; exact ENNReal.ofReal_lt_top
      refine ⟨hint, ?_⟩
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => alphaDensity_nonneg hd hσ hρ μ₀ j x)
        hint.aestronglyMeasurable, hlin_α, ENNReal.toReal_ofReal hp.le]
    have hkl_int : Integrable (fun x => (alphaDensity d σ ρ μ₀ j x / p) * Real.log (h_den x))
        (proposalMeasure d σ ρ) := by
      have hQ_r_int : Integrable (fun x => densityRatio σ ρ μ₀ x) (proposalMeasure d σ ρ) := by
        have h := (integrable_withDensity_iff
          (densityRatio_measurable σ ρ μ₀).ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp (integrable_const (1 : ℝ) (μ := targetMeasure d μ₀ ρ) |> fun h' =>
            targetMeasure_eq_withDensity_proposalMeasure d hσ hρ μ₀ ▸ h')
        refine h.congr (ae_of_all _ fun x => ?_)
        simp only [one_mul, ENNReal.toReal_ofReal (densityRatio_pos hσ hρ μ₀ x).le]
      refine (hQ_r_int.const_mul (Real.exp (-1) + (1 / p) * |Real.log (1 / p)|)).mono'
        (((measurable_alphaDensity hd hσ hρ μ₀ j).div_const p).mul (Real.measurable_log.comp hh_meas)).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      have hr := densityRatio_pos hσ hρ μ₀ x
      have hrew : (alphaDensity d σ ρ μ₀ j x / p) * Real.log (h_den x) =
          densityRatio σ ρ μ₀ x * (h_den x * Real.log (h_den x)) := by
        dsimp only [h_den]; field_simp [hp.ne', hr.ne']
      rw [hrew, Real.norm_eq_abs, abs_mul, abs_of_pos hr]
      have hb : |h_den x * Real.log (h_den x)| ≤ Real.exp (-1) + (1 / p) * |Real.log (1 / p)| := by
        by_cases h0 : h_den x = 0
        · rw [h0, zero_mul, abs_zero]; positivity
        · have hpos : 0 < h_den x := lt_of_le_of_ne (hh_nn x) (Ne.symm h0)
          by_cases h1 : h_den x ≤ 1
          · have hlog_np : Real.log (h_den x) ≤ 0 := Real.log_nonpos hpos.le h1
            have hprod_np : h_den x * Real.log (h_den x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos.le hlog_np
            rw [abs_of_nonpos hprod_np]
            have hge := mul_log_ge_neg_exp_neg_one hpos
            have hnn2 : 0 ≤ (1 / p) * |Real.log (1 / p)| := by positivity
            linarith
          · have hgt1 : 1 < h_den x := not_le.mp h1
            have hlog_pos : 0 < Real.log (h_den x) := Real.log_pos hgt1
            rw [abs_of_pos (mul_pos hpos hlog_pos)]
            have hle1 : h_den x ≤ 1 / p := hh_le x
            have hlog_le : Real.log (h_den x) ≤ Real.log (1 / p) := Real.log_le_log hpos hle1
            have hlog_abs : Real.log (1 / p) ≤ |Real.log (1 / p)| := le_abs_self _
            have hprod_le : h_den x * Real.log (h_den x) ≤ (1 / p) * |Real.log (1 / p)| :=
              mul_le_mul hle1 (le_trans hlog_le hlog_abs) hlog_pos.le (by positivity)
            linarith [Real.exp_pos (-1)]
      nlinarith
    -- Nonnegativity of klMeasures via s log s - s + 1 ≥ 0
    have hkl_nn : 0 ≤ klMeasures (condOutputLaw d σ ρ μ₀ B (j + 1)) (targetMeasure d μ₀ ρ) := by
      rw [hkl_eq]
      have hQ_r_int : Integrable (fun x => densityRatio σ ρ μ₀ x) (proposalMeasure d σ ρ) ∧
          ∫ x, densityRatio σ ρ μ₀ x ∂(proposalMeasure d σ ρ) = 1 := by
        have h := (integrable_withDensity_iff
          (densityRatio_measurable σ ρ μ₀).ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp (integrable_const (1 : ℝ) (μ := targetMeasure d μ₀ ρ) |> fun h' =>
            targetMeasure_eq_withDensity_proposalMeasure d hσ hρ μ₀ ▸ h')
        have hint : Integrable (fun x => densityRatio σ ρ μ₀ x) (proposalMeasure d σ ρ) :=
          h.congr (ae_of_all _ fun x => by simp only [one_mul, ENNReal.toReal_ofReal (densityRatio_pos hσ hρ μ₀ x).le])
        refine ⟨hint, ?_⟩
        have hlin : ∫⁻ x, ENNReal.ofReal (densityRatio σ ρ μ₀ x) ∂(proposalMeasure d σ ρ) = 1 := by
          have hm := targetMeasure_eq_withDensity_proposalMeasure d hσ hρ μ₀
          have hu : targetMeasure d μ₀ ρ Set.univ = 1 := measure_univ
          rw [hm, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
          exact hu
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (densityRatio_pos hσ hρ μ₀ x).le)
          hint.aestronglyMeasurable, hlin, ENNReal.toReal_one]
      have hdiff_nn : ∀ x : Fin d → ℝ,
          0 ≤ (alphaDensity d σ ρ μ₀ j x / p) * Real.log (h_den x) +
            densityRatio σ ρ μ₀ x - alphaDensity d σ ρ μ₀ j x / p := fun x => by
        have hr := densityRatio_pos hσ hρ μ₀ x
        by_cases h0 : alphaDensity d σ ρ μ₀ j x = 0
        · simp [h0, hr.le]
        · have hα_pos : 0 < alphaDensity d σ ρ μ₀ j x :=
            lt_of_le_of_ne (alphaDensity_nonneg hd hσ hρ μ₀ j x) (Ne.symm h0)
          have hh_pos : 0 < h_den x := div_pos hα_pos (mul_pos hp hr)
          have hgibbs := Real.log_le_sub_one_of_pos (inv_pos.mpr hh_pos)
          rw [Real.log_inv] at hgibbs
          have hmul := mul_le_mul_of_nonneg_left hgibbs hh_pos.le
          have hsimp : h_den x * ((h_den x)⁻¹ - 1) = 1 - h_den x := by field_simp [hh_pos.ne']
          have hge0 : 0 ≤ h_den x * Real.log (h_den x) + 1 - h_den x := by linarith
          have hmul_r := mul_nonneg hr.le hge0
          have hrew : densityRatio σ ρ μ₀ x * (h_den x * Real.log (h_den x) + 1 - h_den x) =
              (alphaDensity d σ ρ μ₀ j x / p) * Real.log (h_den x) +
                densityRatio σ ρ μ₀ x - alphaDensity d σ ρ μ₀ j x / p := by
            dsimp only [h_den]; field_simp [hp.ne', hr.ne']
          linarith
      have hint_diff : 0 ≤ ∫ x, ((alphaDensity d σ ρ μ₀ j x / p) * Real.log (h_den x) +
          densityRatio σ ρ μ₀ x - alphaDensity d σ ρ μ₀ j x / p) ∂(proposalMeasure d σ ρ) :=
        integral_nonneg hdiff_nn
      have hsum_int : Integrable (fun x => (alphaDensity d σ ρ μ₀ j x / p) * Real.log (h_den x) +
          densityRatio σ ρ μ₀ x) (proposalMeasure d σ ρ) := hkl_int.add hQ_r_int.1
      rw [integral_sub hsum_int (hα_int_P.1.div_const p),
        integral_add hkl_int hQ_r_int.1, integral_div, hQ_r_int.2, hα_int_P.2, div_self hp.ne'] at hint_diff
      linarith
    -- Integrability of α_j * log r_μ₀ on P (dominated by r_μ₀ * |log r_μ₀|)
    have hα_logr_int : Integrable (fun x => alphaDensity d σ ρ μ₀ j x * Real.log (densityRatio σ ρ μ₀ x))
        (proposalMeasure d σ ρ) := by
      refine hlogr_P_int.norm.mono'
        ((measurable_alphaDensity hd hσ hρ μ₀ j).mul
          (Real.measurable_log.comp (densityRatio_measurable σ ρ μ₀))).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      have hα_nn := alphaDensity_nonneg hd hσ hρ μ₀ j x
      have hα_le : alphaDensity d σ ρ μ₀ j x ≤ densityRatio σ ρ μ₀ x := by
        unfold alphaDensity
        by_cases h1 : agrsLevel d σ ρ μ₀ j ≤ densityRatio σ ρ μ₀ x
        · simp only [h1, ↓reduceIte]; exact le_trans (min_le_left _ _) (by linarith [agrsLevel_nonneg hd hσ hρ μ₀ j])
        · simp only [h1, ↓reduceIte]; exact (densityRatio_pos hσ hρ μ₀ x).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hα_nn,
        Real.norm_eq_abs, abs_mul, abs_of_pos (densityRatio_pos hσ hρ μ₀ x)]
      exact mul_le_mul_of_nonneg_right hα_le (abs_nonneg _)
    -- Exact pointwise identity on ALL x ∈ ℝ^d!
    have hpt_eq : ∀ x : Fin d → ℝ,
        alphaDensity d σ ρ μ₀ j x * (-Real.log (canonBeta σ ρ μ₀ j x)) =
          alphaDensity d σ ρ μ₀ j x * (-Real.log p + (-Real.log (refMass d σ ρ j)) -
            (-Real.log (agrsSurvival d σ ρ μ₀ (j + 1)))) -
          alphaDensity d σ ρ μ₀ j x * Real.log (densityRatio σ ρ μ₀ x) -
          p * ((alphaDensity d σ ρ μ₀ j x / p) * Real.log (h_den x)) := by
      intro x
      by_cases hx : agrsLevel d σ ρ μ₀ j < densityRatio σ ρ μ₀ x
      · have hcb := canonBeta_eq_acceptProb_of_pos hd hσ hρ μ₀ hB j hx
        have hβ_pos : 0 < canonBeta σ ρ μ₀ j x := hcb.2.1.1
        have hα_eq : alphaDensity d σ ρ μ₀ j x = (agrsSurvival d σ ρ μ₀ (j + 1) / refMass d σ ρ j) *
            canonBeta σ ρ μ₀ j x := hcb.2.2
        have hα_pos : 0 < alphaDensity d σ ρ μ₀ j x := by rw [hα_eq]; positivity
        have hr := densityRatio_pos hσ hρ μ₀ x
        have hlog_h : Real.log (h_den x) =
            Real.log (agrsSurvival d σ ρ μ₀ (j + 1)) - Real.log (refMass d σ ρ j) +
              Real.log (canonBeta σ ρ μ₀ j x) - Real.log p - Real.log (densityRatio σ ρ μ₀ x) := by
          dsimp only [h_den]
          rw [hα_eq, Real.log_div (by positivity) (mul_pos hp hr).ne',
            Real.log_mul (div_pos hS hw).ne' hβ_pos.ne',
            Real.log_div hS.ne' hw.ne', Real.log_mul hp.ne' hr.ne']
          ring
        rw [hlog_h]; field_simp [hp.ne']; ring
      · have hα0 : alphaDensity d σ ρ μ₀ j x = 0 := by
          unfold alphaDensity
          by_cases h1 : agrsLevel d σ ρ μ₀ j ≤ densityRatio σ ρ μ₀ x
          · have heq : densityRatio σ ρ μ₀ x = agrsLevel d σ ρ μ₀ j := le_antisymm (not_lt.mp hx) h1
            simp only [h1, ↓reduceIte]
            rw [heq, sub_self, min_eq_left (div_nonneg hS.le hw.le)]
          · simp only [h1, ↓reduceIte]
        simp [hα0]
    have hA_int : Integrable (fun x => alphaDensity d σ ρ μ₀ j x * (-Real.log p + (-Real.log (refMass d σ ρ j)) -
        (-Real.log (agrsSurvival d σ ρ μ₀ (j + 1))))) (proposalMeasure d σ ρ) := hα_int_P.1.mul_const _
    have hAB_int : Integrable (fun x => alphaDensity d σ ρ μ₀ j x * (-Real.log p + (-Real.log (refMass d σ ρ j)) -
        (-Real.log (agrsSurvival d σ ρ μ₀ (j + 1)))) -
        alphaDensity d σ ρ μ₀ j x * Real.log (densityRatio σ ρ μ₀ x)) (proposalMeasure d σ ρ) :=
      hA_int.sub hα_logr_int
    have hC_int : Integrable (fun x => p * ((alphaDensity d σ ρ μ₀ j x / p) * Real.log (h_den x)))
        (proposalMeasure d σ ρ) := hkl_int.const_mul p
    have hβ_int : Integrable (fun x => alphaDensity d σ ρ μ₀ j x * (-Real.log (canonBeta σ ρ μ₀ j x)))
        (proposalMeasure d σ ρ) := by
      rw [funext hpt_eq]
      exact hAB_int.sub hC_int
    have hβ_lin : (∫⁻ x, ENNReal.ofReal (alphaDensity d σ ρ μ₀ j x * (-Real.log (acceptProb d σ ρ μ₀ B (j + 1) x)))
        ∂(proposalMeasure d σ ρ)) =
        ENNReal.ofReal (∫ x, alphaDensity d σ ρ μ₀ j x * (-Real.log (canonBeta σ ρ μ₀ j x)) ∂(proposalMeasure d σ ρ)) := by
      have hcongr : ∀ x : Fin d → ℝ,
          alphaDensity d σ ρ μ₀ j x * (-Real.log (acceptProb d σ ρ μ₀ B (j + 1) x)) =
            alphaDensity d σ ρ μ₀ j x * (-Real.log (canonBeta σ ρ μ₀ j x)) := fun x => by
        by_cases hx : agrsLevel d σ ρ μ₀ j < densityRatio σ ρ μ₀ x
        · rw [(canonBeta_eq_acceptProb_of_pos hd hσ hρ μ₀ hB j hx).1]
        · have hα0 : alphaDensity d σ ρ μ₀ j x = 0 := by
            unfold alphaDensity
            by_cases h1 : agrsLevel d σ ρ μ₀ j ≤ densityRatio σ ρ μ₀ x
            · have heq : densityRatio σ ρ μ₀ x = agrsLevel d σ ρ μ₀ j := le_antisymm (not_lt.mp hx) h1
              simp only [h1, ↓reduceIte]
              rw [heq, sub_self, min_eq_left (div_nonneg hS.le hw.le)]
            · simp only [h1, ↓reduceIte]
          simp [hα0]
      simp_rw [hcongr]
      exact (ofReal_integral_eq_lintegral_ofReal hβ_int (ae_of_all _ fun x => by
        refine mul_nonneg (alphaDensity_nonneg hd hσ hρ μ₀ j x) ?_
        have hle1 : canonBeta σ ρ μ₀ j x ≤ 1 := min_le_left _ _
        have hnn : 0 ≤ canonBeta σ ρ μ₀ j x := le_min zero_le_one (le_max_left _ _)
        exact neg_nonneg.mpr (Real.log_nonpos hnn hle1))).symm
    have hint_eq : ∫ x, alphaDensity d σ ρ μ₀ j x * (-Real.log (canonBeta σ ρ μ₀ j x)) ∂(proposalMeasure d σ ρ) =
        ∫ x, (alphaDensity d σ ρ μ₀ j x * (-Real.log p + (-Real.log (refMass d σ ρ j)) -
            (-Real.log (agrsSurvival d σ ρ μ₀ (j + 1)))) -
          alphaDensity d σ ρ μ₀ j x * Real.log (densityRatio σ ρ μ₀ x) -
          p * ((alphaDensity d σ ρ μ₀ j x / p) * Real.log (h_den x))) ∂(proposalMeasure d σ ρ) :=
      integral_congr_ae (ae_of_all _ hpt_eq)
    rw [integral_sub hAB_int hC_int, integral_sub hA_int hα_logr_int,
      integral_mul_const, integral_const_mul, hα_int_P.2, ← hkl_eq] at hint_eq
    refine ⟨hkl_nn, hβ_int, hβ_lin, ?_⟩
    linarith
  -- 6. Sum ∫ α_j log r_μ₀ over j = klGauss d σ ρ μ₀ via Dominated Convergence
  have hsum_logr : Summable (fun j : ℕ => ∫ x, alphaDensity d σ ρ μ₀ j x * Real.log (densityRatio σ ρ μ₀ x) ∂(proposalMeasure d σ ρ)) ∧
      (∑' j : ℕ, ∫ x, alphaDensity d σ ρ μ₀ j x * Real.log (densityRatio σ ρ μ₀ x) ∂(proposalMeasure d σ ρ)) =
        klGauss d σ ρ μ₀ := by
    have htsum_α := tsum_alphaDensity_ae_eq hd hσ hρ μ₀
    have hkl_P : klGauss d σ ρ μ₀ = ∫ x, densityRatio σ ρ μ₀ x * Real.log (densityRatio σ ρ μ₀ x) ∂(proposalMeasure d σ ρ) := by
      unfold klGauss
      rw [targetMeasure_eq_withDensity_proposalMeasure d hσ hρ μ₀,
        integral_withDensity_eq_integral_toReal_smul
          (densityRatio_measurable σ ρ μ₀).ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [smul_eq_mul, ENNReal.toReal_ofReal (densityRatio_pos hσ hρ μ₀ x).le]
    -- Show summability of ∫ α_j |log r_μ₀| via Tonelli
    have hmeas_abslog : Measurable (fun x : Fin d → ℝ => |Real.log (densityRatio σ ρ μ₀ x)|) :=
      continuous_abs.measurable.comp (Real.measurable_log.comp (densityRatio_measurable σ ρ μ₀))
    have hm_abs_term : ∀ j : ℕ, Measurable (fun x : Fin d → ℝ =>
        ENNReal.ofReal (alphaDensity d σ ρ μ₀ j x * |Real.log (densityRatio σ ρ μ₀ x)|)) := fun j =>
      ((measurable_alphaDensity hd hσ hρ μ₀ j).mul hmeas_abslog).ennreal_ofReal
    have hlin_abs : (∑' j : ℕ, ∫⁻ x, ENNReal.ofReal (alphaDensity d σ ρ μ₀ j x * |Real.log (densityRatio σ ρ μ₀ x)|)
        ∂(proposalMeasure d σ ρ)) =
        ∫⁻ x, ENNReal.ofReal (densityRatio σ ρ μ₀ x * |Real.log (densityRatio σ ρ μ₀ x)|) ∂(proposalMeasure d σ ρ) := by
      rw [← lintegral_tsum fun j => (hm_abs_term j).aemeasurable]
      refine lintegral_congr_ae (htsum_α.2.mono fun x hx => ?_)
      dsimp only
      have hrew : (fun j : ℕ => ENNReal.ofReal (alphaDensity d σ ρ μ₀ j x * |Real.log (densityRatio σ ρ μ₀ x)|)) =
          fun j => ENNReal.ofReal (alphaDensity d σ ρ μ₀ j x) * ENNReal.ofReal |Real.log (densityRatio σ ρ μ₀ x)| := by
        ext j; exact ENNReal.ofReal_mul (alphaDensity_nonneg hd hσ hρ μ₀ j x)
      rw [hrew, ENNReal.tsum_mul_right, ENNReal.ofReal_mul (densityRatio_pos hσ hρ μ₀ x).le]
      congr 1
      have hs : Summable (fun j : ℕ => alphaDensity d σ ρ μ₀ j x) := by
        refine summable_of_sum_range_le (c := densityRatio σ ρ μ₀ x)
          (fun j => alphaDensity_nonneg hd hσ hρ μ₀ j x) fun N => ?_
        rw [htsum_α.1 N x]; exact min_le_left _ _
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => alphaDensity_nonneg hd hσ hρ μ₀ j x) hs, hx]
    have hsumm_abs : Summable (fun j : ℕ =>
        ∫ x, alphaDensity d σ ρ μ₀ j x * |Real.log (densityRatio σ ρ μ₀ x)| ∂(proposalMeasure d σ ρ)) := by
      have hfin_rhs : (∫⁻ x, ENNReal.ofReal (densityRatio σ ρ μ₀ x * |Real.log (densityRatio σ ρ μ₀ x)|)
          ∂(proposalMeasure d σ ρ)) < ∞ := by
        have h := hlogr_P_int.2
        have hen : ∀ x, ‖densityRatio σ ρ μ₀ x * Real.log (densityRatio σ ρ μ₀ x)‖ₑ =
            ENNReal.ofReal (densityRatio σ ρ μ₀ x * |Real.log (densityRatio σ ρ μ₀ x)|) := fun x => by
          rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_pos (densityRatio_pos hσ hρ μ₀ x)]
        simpa [HasFiniteIntegral, hen] using h
      have hterm_eq : ∀ j : ℕ, ENNReal.ofReal (∫ x, alphaDensity d σ ρ μ₀ j x * |Real.log (densityRatio σ ρ μ₀ x)| ∂(proposalMeasure d σ ρ)) =
          ∫⁻ x, ENNReal.ofReal (alphaDensity d σ ρ μ₀ j x * |Real.log (densityRatio σ ρ μ₀ x)|) ∂(proposalMeasure d σ ρ) := by
        intro j
        have hint : Integrable (fun x => alphaDensity d σ ρ μ₀ j x * |Real.log (densityRatio σ ρ μ₀ x)|) (proposalMeasure d σ ρ) := by
          refine hlogr_P_int.norm.mono' ((measurable_alphaDensity hd hσ hρ μ₀ j).mul hmeas_abslog).aestronglyMeasurable
            (ae_of_all _ fun x => ?_)
          have hα_le : alphaDensity d σ ρ μ₀ j x ≤ densityRatio σ ρ μ₀ x := by
            unfold alphaDensity
            by_cases h1 : agrsLevel d σ ρ μ₀ j ≤ densityRatio σ ρ μ₀ x
            · simp only [h1, ↓reduceIte]; exact le_trans (min_le_left _ _) (by linarith [agrsLevel_nonneg hd hσ hρ μ₀ j])
            · simp only [h1, ↓reduceIte]; exact (densityRatio_pos hσ hρ μ₀ x).le
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (alphaDensity_nonneg hd hσ hρ μ₀ j x), abs_abs,
            Real.norm_eq_abs, abs_mul, abs_of_pos (densityRatio_pos hσ hρ μ₀ x)]
          exact mul_le_mul_of_nonneg_right hα_le (abs_nonneg _)
        exact ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun x => mul_nonneg (alphaDensity_nonneg hd hσ hρ μ₀ j x) (abs_nonneg _))
      rw [← hlin_abs] at hfin_rhs
      simp_rw [← hterm_eq] at hfin_rhs
      exact (ENNReal.summable_toReal hfin_rhs.ne).congr fun j =>
        ENNReal.toReal_ofReal (integral_nonneg fun x => mul_nonneg (alphaDensity_nonneg hd hσ hρ μ₀ j x) (abs_nonneg _))
    have hsumm_logr : Summable (fun j : ℕ =>
        ∫ x, alphaDensity d σ ρ μ₀ j x * Real.log (densityRatio σ ρ μ₀ x) ∂(proposalMeasure d σ ρ)) := by
      refine Summable.of_norm_bounded hsumm_abs fun j => ?_
      calc ‖∫ x, alphaDensity d σ ρ μ₀ j x * Real.log (densityRatio σ ρ μ₀ x) ∂(proposalMeasure d σ ρ)‖
          ≤ ∫ x, ‖alphaDensity d σ ρ μ₀ j x * Real.log (densityRatio σ ρ μ₀ x)‖ ∂(proposalMeasure d σ ρ) :=
            norm_integral_le_integral_norm _
        _ = ∫ x, alphaDensity d σ ρ μ₀ j x * |Real.log (densityRatio σ ρ μ₀ x)| ∂(proposalMeasure d σ ρ) := by
            refine integral_congr_ae (ae_of_all _ fun x => ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (alphaDensity_nonneg hd hσ hρ μ₀ j x)]
    refine ⟨hsumm_logr, ?_⟩
    rw [hkl_P]
    have ht_lhs := hsumm_logr.hasSum.tendsto_sum_nat
    have ht_dom : Tendsto (fun N : ℕ =>
        ∫ x, (∑ j ∈ Finset.range N, alphaDensity d σ ρ μ₀ j x) * Real.log (densityRatio σ ρ μ₀ x)
          ∂(proposalMeasure d σ ρ)) atTop
        (nhds (∫ x, densityRatio σ ρ μ₀ x * Real.log (densityRatio σ ρ μ₀ x) ∂(proposalMeasure d σ ρ))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x => ‖densityRatio σ ρ μ₀ x * Real.log (densityRatio σ ρ μ₀ x)‖)
        (fun N => (Finset.measurable_sum _ fun j _ => measurable_alphaDensity hd hσ hρ μ₀ j).mul
          (Real.measurable_log.comp (densityRatio_measurable σ ρ μ₀)) |>.aestronglyMeasurable)
        hlogr_P_int.norm (fun N => ae_of_all _ fun x => ?_) ?_
      · rw [htsum_α.1 N x, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (le_min (densityRatio_pos hσ hρ μ₀ x).le (agrsLevel_nonneg hd hσ hρ μ₀ N)),
          abs_of_pos (densityRatio_pos hσ hρ μ₀ x)]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
      · filter_upwards [htsum_α.2] with x hx
        have hs : Summable (fun j : ℕ => alphaDensity d σ ρ μ₀ j x) := by
          refine summable_of_sum_range_le (c := densityRatio σ ρ μ₀ x)
            (fun j => alphaDensity_nonneg hd hσ hρ μ₀ j x) fun N => ?_
          rw [htsum_α.1 N x]; exact min_le_left _ _
        exact (hx ▸ hs.hasSum.tendsto_sum_nat).mul_const _
    have heq_part : ∀ N : ℕ,
        ∑ j ∈ Finset.range N, ∫ x, alphaDensity d σ ρ μ₀ j x * Real.log (densityRatio σ ρ μ₀ x) ∂(proposalMeasure d σ ρ) =
        ∫ x, (∑ j ∈ Finset.range N, alphaDensity d σ ρ μ₀ j x) * Real.log (densityRatio σ ρ μ₀ x) ∂(proposalMeasure d σ ρ) := by
      intro N
      have hfun : (fun x => (∑ j ∈ Finset.range N, alphaDensity d σ ρ μ₀ j x) * Real.log (densityRatio σ ρ μ₀ x)) =
          fun x => ∑ j ∈ Finset.range N, alphaDensity d σ ρ μ₀ j x * Real.log (densityRatio σ ρ μ₀ x) := by
        ext x; rw [Finset.sum_mul]
      rw [hfun, integral_finsetSum _ fun j _ => ?_]
      refine hlogr_P_int.norm.mono' ((measurable_alphaDensity hd hσ hρ μ₀ j).mul
        (Real.measurable_log.comp (densityRatio_measurable σ ρ μ₀))).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      have hα_le : alphaDensity d σ ρ μ₀ j x ≤ densityRatio σ ρ μ₀ x := by
        unfold alphaDensity
        by_cases h1 : agrsLevel d σ ρ μ₀ j ≤ densityRatio σ ρ μ₀ x
        · simp only [h1, ↓reduceIte]; exact le_trans (min_le_left _ _) (by linarith [agrsLevel_nonneg hd hσ hρ μ₀ j])
        · simp only [h1, ↓reduceIte]; exact (densityRatio_pos hσ hρ μ₀ x).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (alphaDensity_nonneg hd hσ hρ μ₀ j x),
        Real.norm_eq_abs, abs_mul, abs_of_pos (densityRatio_pos hσ hρ μ₀ x)]
      exact mul_le_mul_of_nonneg_right hα_le (abs_nonneg _)
    simp_rw [heq_part] at ht_lhs
    exact tendsto_nhds_unique ht_lhs ht_dom
  -- 7. Deduce summability of condMutualInfoXK and βInt, integrability/positivity of expectedNegLogBeta, and Eq. (4.5)
  have hrhs_summ_all : Summable (fun j : ℕ =>
      let p := pmfK d σ ρ μ₀ B (j + 1)
      (-p * Real.log p) + p * (-Real.log (refMass d σ ρ j)) -
        ∫ x, alphaDensity d σ ρ μ₀ j x * Real.log (densityRatio σ ρ μ₀ x) ∂(proposalMeasure d σ ρ)) := by
    have hH_clean : Summable (fun j : ℕ => -pmfK d σ ρ μ₀ B (j + 1) * Real.log (pmfK d σ ρ μ₀ B (j + 1))) :=
      hH_summ.congr fun j => by simp only [not_le.mpr (hp_pos j), ↓reduceIte]
    exact (hH_clean.add hmass_int.2.2).sub hsum_logr.1
  have hβ_nn_j : ∀ j : ℕ, 0 ≤ ∫ x, alphaDensity d σ ρ μ₀ j x * (-Real.log (canonBeta σ ρ μ₀ j x)) ∂(proposalMeasure d σ ρ) :=
    fun j => integral_nonneg fun x => mul_nonneg (alphaDensity_nonneg hd hσ hρ μ₀ j x)
      (neg_nonneg.mpr (Real.log_nonpos (le_min zero_le_one (le_max_left _ _)) (min_le_left _ _)))
  have hS_nn_j : ∀ j : ℕ, 0 ≤ pmfK d σ ρ μ₀ B (j + 1) * (-Real.log (agrsSurvival d σ ρ μ₀ (j + 1))) :=
    fun j => mul_nonneg (hp_pos j).le
      (neg_nonneg.mpr (Real.log_nonpos (agrsSurvival_pos hd hσ hρ μ₀ j).le (agrsSurvival_le_one hd hσ hρ μ₀ j)))
  have hKL_nn_j : ∀ j : ℕ, 0 ≤ pmfK d σ ρ μ₀ B (j + 1) *
      klMeasures (condOutputLaw d σ ρ μ₀ B (j + 1)) (targetMeasure d μ₀ ρ) :=
    fun j => mul_nonneg (hp_pos j).le (hlayer_ident j).1
  have hKL_summ : Summable (fun j : ℕ => pmfK d σ ρ μ₀ B (j + 1) *
      klMeasures (condOutputLaw d σ ρ μ₀ B (j + 1)) (targetMeasure d μ₀ ρ)) :=
    Summable.of_nonneg_of_le hKL_nn_j (fun j => by linarith [(hlayer_ident j).2.2.2, hS_nn_j j, hβ_nn_j j]) hrhs_summ_all
  have hβ_summ : Summable (fun j : ℕ =>
      ∫ x, alphaDensity d σ ρ μ₀ j x * (-Real.log (canonBeta σ ρ μ₀ j x)) ∂(proposalMeasure d σ ρ)) :=
    Summable.of_nonneg_of_le hβ_nn_j (fun j => by linarith [(hlayer_ident j).2.2.2, hS_nn_j j, hKL_nn_j j]) hrhs_summ_all
  -- Link expectedNegLogBeta on agrsLaw to ∑' j, βInt j via B-independent measurable gBeta
  let gBeta : (ℕ → (Fin d → ℝ) × ℝ) → ℝ := fun ω =>
    match stopTime d σ ρ μ₀ B ω with
    | ((k : ℕ) : ℕ∞) =>
      match k with
      | 0 => 0
      | j + 1 => -Real.log (canonBeta σ ρ μ₀ j (outputX d σ ρ μ₀ B ω))
    | ⊤ => 0
  have hcanon_meas : ∀ j : ℕ, Measurable (canonBeta σ ρ μ₀ j) := fun j => by
    unfold canonBeta
    exact measurable_const.min (measurable_const.max
      ((measurable_const.mul ((densityRatio_measurable σ ρ μ₀).sub measurable_const)).div_const _))
  have hgBeta_meas : Measurable gBeta := by
    have heq : gBeta = fun ω =>
        ∑' j : ℕ, ({ ω' | stopTime d σ ρ μ₀ B ω' = ((j + 1 : ℕ) : ℕ∞) }).indicator
          (fun ω' => -Real.log (canonBeta σ ρ μ₀ j (outputX d σ ρ μ₀ B ω'))) ω := by
      ext ω
      cases hk : stopTime d σ ρ μ₀ B ω with
      | top =>
        have h0 : gBeta ω = 0 := by simp only [gBeta, hk]; rfl
        rw [h0]
        have hterm0 : ∀ j : ℕ, ({ ω' | stopTime d σ ρ μ₀ B ω' = ((j + 1 : ℕ) : ℕ∞) }).indicator
            (fun ω' => -Real.log (canonBeta σ ρ μ₀ j (outputX d σ ρ μ₀ B ω'))) ω = 0 := fun j =>
          Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq, hk]; exact (WithTop.coe_ne_top).symm) _
        simp_rw [hterm0, tsum_zero]
      | coe k =>
        cases k with
        | zero =>
          have h0 : gBeta ω = 0 := by simp only [gBeta, hk]
          rw [h0]
          have hterm0 : ∀ j : ℕ, ({ ω' | stopTime d σ ρ μ₀ B ω' = ((j + 1 : ℕ) : ℕ∞) }).indicator
              (fun ω' => -Real.log (canonBeta σ ρ μ₀ j (outputX d σ ρ μ₀ B ω'))) ω = 0 := fun j =>
            Set.indicator_of_notMem (by
              simp only [Set.mem_ofPred_eq, hk]
              intro h; exact (Nat.succ_ne_zero j) (Nat.cast_inj.mp h).symm) _
          simp_rw [hterm0, tsum_zero]
        | succ j0 =>
          have hv : gBeta ω = -Real.log (canonBeta σ ρ μ₀ j0 (outputX d σ ρ μ₀ B ω)) := by
            simp only [gBeta, hk]
          rw [hv]
          symm; rw [tsum_eq_single j0]
          · exact Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq, hk]) _
          · intro j hj
            exact Set.indicator_of_notMem (by
              simp only [Set.mem_ofPred_eq, hk]
              intro h; exact hj (Nat.succ.inj (Nat.cast_inj.mp h)).symm) _
    rw [heq]
    refine measurable_of_tendsto_metrizable
      (f := fun N ω => ∑ j ∈ Finset.range N,
        ({ ω' | stopTime d σ ρ μ₀ B ω' = ((j + 1 : ℕ) : ℕ∞) }).indicator
          (fun ω' => -Real.log (canonBeta σ ρ μ₀ j (outputX d σ ρ μ₀ B ω'))) ω)
      (fun N => Finset.measurable_sum _ fun j _ =>
        ((Real.measurable_log.comp ((hcanon_meas j).comp (measurable_outputX μ₀ B))).neg).indicator
          (measurableSet_stopTime_eq μ₀ B j))
      (tendsto_pi_nhds.mpr fun ω => ?_)
    have hsumm : Summable fun j : ℕ =>
        ({ ω' | stopTime d σ ρ μ₀ B ω' = ((j + 1 : ℕ) : ℕ∞) }).indicator
          (fun ω' => -Real.log (canonBeta σ ρ μ₀ j (outputX d σ ρ μ₀ B ω'))) ω := by
      cases hk : stopTime d σ ρ μ₀ B ω with
      | top =>
        refine summable_of_ne_finset_zero (s := ∅) fun j _ =>
          Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq, hk]; exact (WithTop.coe_ne_top).symm) _
      | coe k =>
        cases k with
        | zero =>
          refine summable_of_ne_finset_zero (s := ∅) fun j _ =>
            Set.indicator_of_notMem (by
              simp only [Set.mem_ofPred_eq, hk]
              intro h; exact (Nat.succ_ne_zero j) (Nat.cast_inj.mp h).symm) _
        | succ j0 =>
          refine summable_of_ne_finset_zero (s := {j0}) fun j hj =>
            Set.indicator_of_notMem (by
              simp only [Set.mem_ofPred_eq, hk]
              intro h; exact (Finset.mem_singleton.not.mp hj) (Nat.succ.inj (Nat.cast_inj.mp h)).symm) _
    exact hsumm.hasSum.tendsto_sum_nat
  have hgBeta_nn : ∀ ω, 0 ≤ gBeta ω := fun ω => by
    dsimp only [gBeta]
    cases stopTime d σ ρ μ₀ B ω with
    | top => exact le_rfl
    | coe k =>
      cases k with
      | zero => exact le_rfl
      | succ j =>
        exact neg_nonneg.mpr (Real.log_nonpos (le_min zero_le_one (le_max_left _ _)) (min_le_left _ _))
  have hae_beta_eq : (fun ω => -Real.log (acceptProb d σ ρ μ₀ B (stopTime d σ ρ μ₀ B ω).toNat
      (outputX d σ ρ μ₀ B ω))) =ᵐ[agrsLaw d σ ρ B] gBeta := by
    filter_upwards [hae_supp] with ω ⟨j, hstop, hgt, _, _, _⟩
    have hgt' : agrsLevel d σ ρ μ₀ j < densityRatio σ ρ μ₀ (outputX d σ ρ μ₀ B ω) := by
      rwa [algoLevel_eq_agrsLevel hB j] at hgt
    have hcb := (canonBeta_eq_acceptProb_of_pos hd hσ hρ μ₀ hB j hgt').1
    dsimp only [gBeta]
    rw [hstop, ENat.toNat_natCast, hcb]
  -- Compute lintegral of gBeta as ∑' j, ENNReal.ofReal (βInt j)
  have hgBeta_lin : ∫⁻ ω, ENNReal.ofReal (gBeta ω) ∂(agrsLaw d σ ρ B) =
      ENNReal.ofReal (∑' j : ℕ, ∫ x, alphaDensity d σ ρ μ₀ j x * (-Real.log (canonBeta σ ρ μ₀ j x))
        ∂(proposalMeasure d σ ρ)) := by
    have hpart : ∀ ω, ENNReal.ofReal (gBeta ω) =
        ∑' j : ℕ, ({ ω' | stopTime d σ ρ μ₀ B ω' = ((j + 1 : ℕ) : ℕ∞) }).indicator
          (fun ω' => ENNReal.ofReal (-Real.log (canonBeta σ ρ μ₀ j (outputX d σ ρ μ₀ B ω')))) ω := by
      intro ω
      cases hk : stopTime d σ ρ μ₀ B ω with
      | top =>
        have h0 : gBeta ω = 0 := by simp only [gBeta, hk]; rfl
        rw [h0, ENNReal.ofReal_zero]; symm
        exact ENNReal.tsum_eq_zero.mpr fun j =>
          Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq, hk]; exact (WithTop.coe_ne_top).symm) _
      | coe k =>
        cases k with
        | zero =>
          have h0 : gBeta ω = 0 := by simp only [gBeta, hk]
          rw [h0, ENNReal.ofReal_zero]; symm
          exact ENNReal.tsum_eq_zero.mpr fun j =>
            Set.indicator_of_notMem (by
              simp only [Set.mem_ofPred_eq, hk]
              intro h; exact (Nat.succ_ne_zero j) (Nat.cast_inj.mp h).symm) _
        | succ j0 =>
          have hv : gBeta ω = -Real.log (canonBeta σ ρ μ₀ j0 (outputX d σ ρ μ₀ B ω)) := by
            simp only [gBeta, hk]
          rw [hv]; symm; rw [tsum_eq_single j0]
          · exact Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq, hk]) _
          · intro j hj
            exact Set.indicator_of_notMem (by
              simp only [Set.mem_ofPred_eq, hk]
              intro h; exact hj (Nat.succ.inj (Nat.cast_inj.mp h)).symm) _
    have hm_ind : ∀ j : ℕ, Measurable (fun ω =>
        ({ ω' | stopTime d σ ρ μ₀ B ω' = ((j + 1 : ℕ) : ℕ∞) }).indicator
          (fun ω' => ENNReal.ofReal (-Real.log (canonBeta σ ρ μ₀ j (outputX d σ ρ μ₀ B ω')))) ω) := fun j =>
      ((Real.measurable_log.comp ((hcanon_meas j).comp (measurable_outputX μ₀ B))).neg).ennreal_ofReal.indicator
        (measurableSet_stopTime_eq μ₀ B j)
    simp_rw [hpart]
    rw [lintegral_tsum fun j => (hm_ind j).aemeasurable]
    have hterm_j : ∀ j : ℕ,
        ∫⁻ ω, ({ ω' | stopTime d σ ρ μ₀ B ω' = ((j + 1 : ℕ) : ℕ∞) }).indicator
          (fun ω' => ENNReal.ofReal (-Real.log (canonBeta σ ρ μ₀ j (outputX d σ ρ μ₀ B ω')))) ω
          ∂(agrsLaw d σ ρ B) =
        ENNReal.ofReal (∫ x, alphaDensity d σ ρ μ₀ j x * (-Real.log (canonBeta σ ρ μ₀ j x))
          ∂(proposalMeasure d σ ρ)) := by
      intro j
      set p := pmfK d σ ρ μ₀ B (j + 1)
      have hp : 0 < p := hp_pos j
      have hpmf_enn : agrsLaw d σ ρ B { ω | stopTime d σ ρ μ₀ B ω = ((j + 1 : ℕ) : ℕ∞) } = ENNReal.ofReal p :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      rw [lintegral_indicator (measurableSet_stopTime_eq μ₀ B j)]
      have hm_f : Measurable (fun x : Fin d → ℝ => ENNReal.ofReal (-Real.log (canonBeta σ ρ μ₀ j x))) :=
        (Real.measurable_log.comp (hcanon_meas j)).neg.ennreal_ofReal
      have hm_d : Measurable (fun x : Fin d → ℝ => ENNReal.ofReal (alphaDensity d σ ρ μ₀ j x / pmfK d σ ρ μ₀ B (j + 1))) :=
        ((measurable_alphaDensity hd hσ hρ μ₀ j).div_const _).ennreal_ofReal
      -- Rewrite setLIntegral as p * ∫⁻ against cond = p * ∫⁻ against condOutputLaw
      have hcond_eq : ∫⁻ ω in { ω' | stopTime d σ ρ μ₀ B ω' = ((j + 1 : ℕ) : ℕ∞) },
            ENNReal.ofReal (-Real.log (canonBeta σ ρ μ₀ j (outputX d σ ρ μ₀ B ω))) ∂(agrsLaw d σ ρ B) =
          ENNReal.ofReal p * ∫⁻ x, ENNReal.ofReal (-Real.log (canonBeta σ ρ μ₀ j x))
            ∂(condOutputLaw d σ ρ μ₀ B (j + 1)) := by
        unfold condOutputLaw
        rw [lintegral_map hm_f (measurable_outputX μ₀ B)]
        unfold ProbabilityTheory.cond
        rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc, hpmf_enn,
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top, one_mul]
      rw [hcond_eq, (condOutputLaw_eq_withDensity hd hσ hρ μ₀ hB j).1,
        lintegral_withDensity_eq_lintegral_mul (proposalMeasure d σ ρ) hm_d hm_f,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hcongr : ∀ x : Fin d → ℝ,
          ENNReal.ofReal p *
            (ENNReal.ofReal (alphaDensity d σ ρ μ₀ j x / pmfK d σ ρ μ₀ B (j + 1)) *
              ENNReal.ofReal (-Real.log (canonBeta σ ρ μ₀ j x))) =
          ENNReal.ofReal (alphaDensity d σ ρ μ₀ j x * (-Real.log (canonBeta σ ρ μ₀ j x))) := fun x => by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hp.le, mul_div_cancel₀ _ hp.ne',
          ← ENNReal.ofReal_mul (alphaDensity_nonneg hd hσ hρ μ₀ j x)]
      simp_rw [Pi.mul_apply, hcongr]
      exact (ofReal_integral_eq_lintegral_ofReal (hlayer_ident j).2.1 (ae_of_all _ fun x =>
        mul_nonneg (alphaDensity_nonneg hd hσ hρ μ₀ j x)
          (neg_nonneg.mpr (Real.log_nonpos (le_min zero_le_one (le_max_left _ _)) (min_le_left _ _))))).symm
    simp_rw [hterm_j]
    exact (ENNReal.ofReal_tsum_of_nonneg hβ_nn_j hβ_summ).symm
  have hgBeta_int : Integrable gBeta (agrsLaw d σ ρ B) := by
    refine ⟨hgBeta_meas.aestronglyMeasurable, ?_⟩
    have hen : ∀ ω, ‖gBeta ω‖ₑ = ENNReal.ofReal (gBeta ω) := fun ω => Real.enorm_eq_ofReal (hgBeta_nn ω)
    simp only [HasFiniteIntegral, hen, hgBeta_lin]
    exact ENNReal.ofReal_lt_top
  have hbeta_int : Integrable (fun ω =>
      -Real.log (acceptProb d σ ρ μ₀ B (stopTime d σ ρ μ₀ B ω).toNat (outputX d σ ρ μ₀ B ω)))
      (agrsLaw d σ ρ B) :=
    hgBeta_int.congr hae_beta_eq.symm
  have hbeta_eq_sum : expectedNegLogBeta d σ ρ μ₀ B =
      ∑' j : ℕ, ∫ x, alphaDensity d σ ρ μ₀ j x * (-Real.log (canonBeta σ ρ μ₀ j x)) ∂(proposalMeasure d σ ρ) := by
    unfold expectedNegLogBeta
    rw [integral_congr_ae hae_beta_eq,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hgBeta_nn) hgBeta_meas.aestronglyMeasurable,
      hgBeta_lin, ENNReal.toReal_ofReal (tsum_nonneg hβ_nn_j)]
  -- Strict positivity of expectedNegLogBeta from j = 0 on {x | r_μ₀(x) < 1}
  have hbeta_pos : 0 < expectedNegLogBeta d σ ρ μ₀ B := by
    rw [hbeta_eq_sum]
    have hle := hβ_summ.le_tsum 0 fun j _ => hβ_nn_j j
    -- Show ∫ x, alphaDensity 0 x * (-log (canonBeta 0 x)) dP > 0
    have h0_pos : 0 < ∫ x, alphaDensity d σ ρ μ₀ 0 x * (-Real.log (canonBeta σ ρ μ₀ 0 x)) ∂(proposalMeasure d σ ρ) := by
      have h0_nn : 0 ≤ᵐ[proposalMeasure d σ ρ]
          fun x => alphaDensity d σ ρ μ₀ 0 x * (-Real.log (canonBeta σ ρ μ₀ 0 x)) :=
        ae_of_all _ fun x => mul_nonneg (alphaDensity_nonneg hd hσ hρ μ₀ 0 x)
          (neg_nonneg.mpr (Real.log_nonpos (le_min zero_le_one (le_max_left _ _)) (min_le_left _ _)))
      rw [integral_pos_iff_support_of_nonneg_ae h0_nn (hlayer_ident 0).2.1]
      -- Find x₀ with densityRatio σ ρ μ₀ x₀ < 1/2, so an open box around x₀ lies in {r_μ₀ < 1} ⊆ support
      have hopen : IsOpen { x : Fin d → ℝ | densityRatio σ ρ μ₀ x < 1 } :=
        isOpen_lt (densityRatio_continuous σ ρ μ₀) continuous_const
      have hne : { x : Fin d → ℝ | densityRatio σ ρ μ₀ x < 1 }.Nonempty := by
        set c : ℝ := 2 * (ρ ^ 2 * (σ ^ 2 + ρ ^ 2) / σ ^ 2)
        have hc : 0 < c := by dsimp [c]; positivity
        set R : ℝ := Real.sqrt (c * (max (Real.log (densityPeak d σ ρ μ₀)) 0 + 1))
        refine ⟨fun i => modeCenter σ ρ μ₀ i + if i.1 = 0 then R else 0, ?_⟩
        simp only [Set.mem_ofPred_eq]
        have hnsq : normSq ((fun i : Fin d => modeCenter σ ρ μ₀ i + if i.1 = 0 then R else 0) - modeCenter σ ρ μ₀) = R ^ 2 := by
          unfold normSq
          rw [Finset.sum_eq_single ⟨0, hd⟩]
          · simp
          · intro i _ hi
            have h0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
            simp [h0]
          · intro h; exact absurd (Finset.mem_univ _) h
        unfold densityRatio
        rw [hnsq, Real.sq_sqrt (mul_nonneg hc.le (by linarith [le_max_right (Real.log (densityPeak d σ ρ μ₀)) 0]))]
        have harg : -(c * (max (Real.log (densityPeak d σ ρ μ₀)) 0 + 1)) / c =
            -(max (Real.log (densityPeak d σ ρ μ₀)) 0 + 1) := by field_simp [hc.ne']
        change densityPeak d σ ρ μ₀ * Real.exp (-(c * (max (Real.log (densityPeak d σ ρ μ₀)) 0 + 1)) / c) < 1
        rw [harg]
        have hcomb : densityPeak d σ ρ μ₀ * Real.exp (-(max (Real.log (densityPeak d σ ρ μ₀)) 0 + 1)) =
            Real.exp (Real.log (densityPeak d σ ρ μ₀) + -(max (Real.log (densityPeak d σ ρ μ₀)) 0 + 1)) := by
          rw [Real.exp_add, Real.exp_log (densityPeak_pos d hσ hρ μ₀)]
        rw [hcomb, Real.exp_lt_one_iff]
        linarith [le_max_left (Real.log (densityPeak d σ ρ μ₀)) 0]
      rcases hne with ⟨x₀, hx₀⟩
      rcases Metric.isOpen_iff.mp hopen x₀ hx₀ with ⟨δ, hδ, hball⟩
      let box : Set (Fin d → ℝ) := Set.univ.pi fun i => Ioo (x₀ i - δ / 2) (x₀ i + δ / 2)
      have hbox_sub : box ⊆ Function.support (fun x => alphaDensity d σ ρ μ₀ 0 x * (-Real.log (canonBeta σ ρ μ₀ 0 x))) := by
        intro x hx
        have hdist : dist x x₀ < δ := by
          rw [dist_pi_lt_iff hδ]
          intro i
          have hi := hx i (mem_univ i)
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hi.1, hi.2]
        have hrx_lt1 : densityRatio σ ρ μ₀ x < 1 := hball hdist
        have hrx_pos : 0 < densityRatio σ ρ μ₀ x := densityRatio_pos hσ hρ μ₀ x
        have hL0 : agrsLevel d σ ρ μ₀ 0 = 0 := rfl
        have hS1 : agrsSurvival d σ ρ μ₀ 1 = 1 := by
          simp [agrsSurvival, agrsLevel, survivalAt, superlevelSet_zero d hσ hρ μ₀]
        have hw0 : refMass d σ ρ 0 = 1 := refMass_zero d hσ hρ
        have hα0 : alphaDensity d σ ρ μ₀ 0 x = densityRatio σ ρ μ₀ x := by
          unfold alphaDensity; simp only [hL0, hrx_pos.le, ↓reduceIte, sub_zero, hS1, hw0, div_one, min_eq_left hrx_lt1.le]
        have hβ0 : canonBeta σ ρ μ₀ 0 x = densityRatio σ ρ μ₀ x := by
          unfold canonBeta; rw [hL0, hw0, hS1, sub_zero, one_mul, div_one, max_eq_right hrx_pos.le, min_eq_right hrx_lt1.le]
        simp only [Function.mem_support, hα0, hβ0]
        exact (mul_pos hrx_pos (neg_pos.mpr (Real.log_neg hrx_pos hrx_lt1))).ne'
      have hbox_pos : 0 < proposalMeasure d σ ρ box := by
        let v : ℝ≥0 := ⟨σ ^ 2 + ρ ^ 2, add_nonneg (sq_nonneg σ) (sq_nonneg ρ)⟩
        change 0 < (Measure.pi fun _ : Fin d => gaussianReal 0 v)
          (Set.univ.pi fun i => Ioo (x₀ i - δ / 2) (x₀ i + δ / 2))
        rw [Measure.pi_pi]
        refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
        have hv : v ≠ 0 := by
          intro h; have h0 : σ ^ 2 + ρ ^ 2 = 0 := congrArg NNReal.toReal h; nlinarith
        rw [gaussianReal_of_var_ne_zero 0 hv, withDensity_apply _ measurableSet_Ioo]
        intro h0
        have hae := (lintegral_eq_zero_iff (measurable_gaussianPDF _ _)).mp h0
        have hae' : ∀ᵐ t ∂volume, t ∈ Ioo (x₀ i - δ / 2) (x₀ i + δ / 2) → False := by
          have h1 : ∀ᵐ t ∂volume, t ∈ Ioo (x₀ i - δ / 2) (x₀ i + δ / 2) → gaussianPDF 0 v t = 0 :=
            (ae_restrict_iff' measurableSet_Ioo).mp hae
          filter_upwards [h1] with t ht hmem
          exact (gaussianPDF_pos 0 hv t).ne' (ht hmem)
        have hnull : volume (Ioo (x₀ i - δ / 2) (x₀ i + δ / 2)) = 0 := by
          have hset : Ioo (x₀ i - δ / 2) (x₀ i + δ / 2) =
              { t : ℝ | ¬(t ∈ Ioo (x₀ i - δ / 2) (x₀ i + δ / 2) → False) } := by
            ext t; simp
          rw [hset]; exact ae_iff.mp hae'
        rw [Real.volume_Ioo] at hnull
        have hpos_len : 0 < (x₀ i + δ / 2) - (x₀ i - δ / 2) := by linarith
        exact (ENNReal.ofReal_pos.mpr hpos_len).ne' hnull
      exact lt_of_lt_of_le hbox_pos (measure_mono hbox_sub)
    linarith
  -- 8. Exact Eq. (4.5) equality by summing hlayer_ident over j : ℕ
  have heq_45 : condEntropyK d σ ρ μ₀ B + expectedNegLogMass d σ ρ μ₀ B - klGauss d σ ρ μ₀ =
      condMutualInfoXK d σ ρ μ₀ B + expectedNegLogSurv d σ ρ μ₀ B + expectedNegLogBeta d σ ρ μ₀ B := by
    have hH_clean : condEntropyK d σ ρ μ₀ B =
        ∑' j : ℕ, -pmfK d σ ρ μ₀ B (j + 1) * Real.log (pmfK d σ ρ μ₀ B (j + 1)) := by
      unfold condEntropyK; refine tsum_congr fun j => by simp only [not_le.mpr (hp_pos j), ↓reduceIte]
    have hH_s : Summable (fun j : ℕ => -pmfK d σ ρ μ₀ B (j + 1) * Real.log (pmfK d σ ρ μ₀ B (j + 1))) :=
      hH_summ.congr fun j => by simp only [not_le.mpr (hp_pos j), ↓reduceIte]
    rw [hH_clean, hmass_int.2.1, ← hsum_logr.2, ← hH_s.tsum_add hmass_int.2.2,
      ← (hH_s.add hmass_int.2.2).tsum_sub hsum_logr.1]
    unfold condMutualInfoXK
    rw [hsurv_int.2.1, hbeta_eq_sum, ← hKL_summ.tsum_add hsurv_int.2.2.1,
      ← (hKL_summ.add hsurv_int.2.2.1).tsum_add hβ_summ]
    exact tsum_congr fun j => (hlayer_ident j).2.2.2.symm
  exact ⟨hp_pos, hae_supp, hH_summ, hmass_int.1, hKL_summ, hsurv_int.1, hbeta_int,
    tsum_nonneg hKL_nn_j, hsurv_int.2.2.2, hbeta_pos, heq_45⟩

/-- Prior expectation of `klGauss d σ ρ μ` under `μ ~ N(0, σ² I_d)` equals `mutualInfo d σ ρ`. -/
lemma integral_klGauss_prior {d : ℕ} (_hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    Integrable (fun μ : Fin d → ℝ => klGauss d σ ρ μ) (priorMeasure d σ) ∧
    ∫ μ, klGauss d σ ρ μ ∂(priorMeasure d σ) = mutualInfo d σ ρ := by
  have hnorm_int : Integrable (fun μ : Fin d → ℝ => normSq μ) (priorMeasure d σ) ∧
      ∫ μ, normSq μ ∂(priorMeasure d σ) = (d : ℝ) * σ ^ 2 :=
    ⟨integrable_normSq_priorMeasure d σ, integral_normSq_priorMeasure d σ⟩
  have hkl_eq : (fun μ : Fin d → ℝ => klGauss d σ ρ μ) = fun μ =>
      mutualInfo d σ ρ + normSq μ / (2 * (σ ^ 2 + ρ ^ 2)) +
        ((d : ℝ) * ρ ^ 2 / (2 * (σ ^ 2 + ρ ^ 2)) - (d : ℝ) / 2) := by
    ext μ
    rw [klGauss_eq d hσ hρ μ]
    unfold mutualInfo snrRatio
    have hv : σ ^ 2 + ρ ^ 2 ≠ 0 := by positivity
    field_simp [hρ.ne', hv]; ring
  rw [hkl_eq]
  have hf1 : Integrable (fun μ : Fin d → ℝ => mutualInfo d σ ρ + normSq μ / (2 * (σ ^ 2 + ρ ^ 2)))
      (priorMeasure d σ) := (integrable_const _).add (hnorm_int.1.div_const _)
  refine ⟨hf1.add (integrable_const _), ?_⟩
  rw [integral_add hf1 (integrable_const _),
    integral_add (integrable_const _) (hnorm_int.1.div_const _),
    integral_div, integral_const, integral_const, probReal_univ, one_smul, one_smul, hnorm_int.2]
  have hv : σ ^ 2 + ρ ^ 2 ≠ 0 := by positivity
  field_simp [hv]; ring

/-- Factored helper for `theorem_4_part3_prior`: mutual information identity `I(K; μ) = H[K] - ∫ H[K|μ] dπ`. -/
lemma mutualInfoKMu_eq_sub {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (B : (Fin d → ℝ) → ℕ → Set (Fin d → ℝ)) (hB : ∀ μ, IsCoveringEqualMass d σ ρ μ (B μ))
    (hmargH_summ : Summable (fun j : ℕ =>
      let p := margPmfK d σ ρ B (j + 1); if p ≤ 0 then 0 else -p * Real.log p))
    (hcondH_int : Integrable (fun μ => condEntropyK d σ ρ μ (B μ)) (priorMeasure d σ)) :
    Integrable
      (fun μ => ∑' j : ℕ,
        let p := pmfK d σ ρ μ (B μ) (j + 1)
        let q := margPmfK d σ ρ B (j + 1)
        if p ≤ 0 ∨ q ≤ 0 then 0 else p * Real.log (p / q))
      (priorMeasure d σ) ∧
    0 ≤ mutualInfoKMu d σ ρ B ∧
    mutualInfoKMu d σ ρ B = margEntropyK d σ ρ B - ∫ μ, condEntropyK d σ ρ μ (B μ) ∂(priorMeasure d σ) := by
  have hm := margPmfK_props hd hσ hρ B hB
  have hpt := fun μ => theorem_4_part3_pointwise hd hσ hρ μ (hB μ)
  let f : ℕ → (Fin d → ℝ) → ℝ := fun j μ =>
    let p := pmfK d σ ρ μ (B μ) (j + 1)
    let q := margPmfK d σ ρ B (j + 1)
    p * Real.log (p / q) + q - p
  have hf_nn : ∀ j μ, 0 ≤ f j μ := fun j μ => by
    dsimp only [f]
    have hp := pmfK_pos hd hσ hρ μ (hB μ) j
    have hq := hm.2.1 j
    have hg := neg_mul_log_le_cross hp hq
    rw [Real.log_div hp.ne' hq.ne']; linarith
  have hf_meas : ∀ j, Measurable (f j) := fun j =>
    (((hm.1 j).measurable.mul (Real.measurable_log.comp ((hm.1 j).measurable.div_const _))).add measurable_const).sub
      (hm.1 j).measurable
  have hf_int_j : ∀ j, Integrable (f j) (priorMeasure d σ) ∧
      ∫ μ, f j μ ∂(priorMeasure d σ) =
        (-margPmfK d σ ρ B (j + 1) * Real.log (margPmfK d σ ρ B (j + 1))) -
        ∫ μ, (-pmfK d σ ρ μ (B μ) (j + 1) * Real.log (pmfK d σ ρ μ (B μ) (j + 1))) ∂(priorMeasure d σ) := by
    intro j
    set q := margPmfK d σ ρ B (j + 1)
    have hq : 0 < q := hm.2.1 j
    have hp_int : Integrable (fun μ => pmfK d σ ρ μ (B μ) (j + 1)) (priorMeasure d σ) := by
      refine (integrable_const (1 : ℝ)).mono' (hm.1 j).aestronglyMeasurable (ae_of_all _ fun μ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (pmfK_pos hd hσ hρ μ (hB μ) j).le]
      have h1 := pmfK_eq_sub_survival hd hσ hρ μ (hB μ) j
      linarith [agrsSurvival_le_one hd hσ hρ μ j, agrsSurvival_pos hd hσ hρ μ (j + 1)]
    have hplogp_int : Integrable (fun μ => -pmfK d σ ρ μ (B μ) (j + 1) * Real.log (pmfK d σ ρ μ (B μ) (j + 1)))
        (priorMeasure d σ) := by
      refine (integrable_const (Real.exp (-1))).mono'
        (((hm.1 j).measurable.neg).mul (Real.measurable_log.comp (hm.1 j).measurable)).aestronglyMeasurable
        (ae_of_all _ fun μ => ?_)
      have hp := pmfK_pos hd hσ hρ μ (hB μ) j
      have hle1 : pmfK d σ ρ μ (B μ) (j + 1) ≤ 1 := by
        have h1 := pmfK_eq_sub_survival hd hσ hρ μ (hB μ) j
        linarith [agrsSurvival_le_one hd hσ hρ μ j, agrsSurvival_pos hd hσ hρ μ (j + 1)]
      have hnn : 0 ≤ -pmfK d σ ρ μ (B μ) (j + 1) * Real.log (pmfK d σ ρ μ (B μ) (j + 1)) := by
        nlinarith [Real.log_nonpos hp.le hle1]
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      linarith [mul_log_ge_neg_exp_neg_one hp]
    have hrew : f j = fun μ =>
        (-Real.log q * pmfK d σ ρ μ (B μ) (j + 1) + q - pmfK d σ ρ μ (B μ) (j + 1)) -
          (-pmfK d σ ρ μ (B μ) (j + 1) * Real.log (pmfK d σ ρ μ (B μ) (j + 1))) := by
      ext μ; dsimp only [f]
      rw [Real.log_div (pmfK_pos hd hσ hρ μ (hB μ) j).ne' hq.ne']; ring
    rw [hrew]
    have h1 : Integrable (fun μ => -Real.log q * pmfK d σ ρ μ (B μ) (j + 1) + q) (priorMeasure d σ) :=
      (hp_int.const_mul _).add (integrable_const _)
    have h2 : Integrable (fun μ => -Real.log q * pmfK d σ ρ μ (B μ) (j + 1) + q -
        pmfK d σ ρ μ (B μ) (j + 1)) (priorMeasure d σ) := h1.sub hp_int
    refine ⟨h2.sub hplogp_int, ?_⟩
    rw [integral_sub h2 hplogp_int, integral_sub h1 hp_int,
      integral_add (hp_int.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    change (-Real.log q * q + q - q) - _ = _
    ring
  have hH_clean_marg : Summable (fun j : ℕ => -margPmfK d σ ρ B (j + 1) * Real.log (margPmfK d σ ρ B (j + 1))) :=
    hmargH_summ.congr fun j => by simp only [not_le.mpr (hm.2.1 j), ↓reduceIte]
  have hf_summ_int : Summable (fun j : ℕ => ∫ μ, f j μ ∂(priorMeasure d σ)) := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg (hf_nn j)) (fun j => ?_) hH_clean_marg
    rw [(hf_int_j j).2]
    have hnn : 0 ≤ ∫ μ, (-pmfK d σ ρ μ (B μ) (j + 1) * Real.log (pmfK d σ ρ μ (B μ) (j + 1))) ∂(priorMeasure d σ) := by
      refine integral_nonneg fun μ => ?_
      dsimp only [Pi.zero_apply]
      have hp := pmfK_pos hd hσ hρ μ (hB μ) j
      have hle1 : pmfK d σ ρ μ (B μ) (j + 1) ≤ 1 := by
        have h1 := pmfK_eq_sub_survival hd hσ hρ μ (hB μ) j
        linarith [agrsSurvival_le_one hd hσ hρ μ j, agrsSurvival_pos hd hσ hρ μ (j + 1)]
      nlinarith [Real.log_nonpos hp.le hle1]
    linarith
  have hlin_tonelli : (∫⁻ μ, (∑' j : ℕ, ENNReal.ofReal (f j μ)) ∂(priorMeasure d σ)) =
      ENNReal.ofReal (∑' j : ℕ, ∫ μ, f j μ ∂(priorMeasure d σ)) := by
    rw [lintegral_tsum fun j => (hf_meas j).ennreal_ofReal.aemeasurable]
    have heq_j : ∀ j : ℕ, (∫⁻ μ, ENNReal.ofReal (f j μ) ∂(priorMeasure d σ)) =
        ENNReal.ofReal (∫ μ, f j μ ∂(priorMeasure d σ)) := fun j =>
      (ofReal_integral_eq_lintegral_ofReal (hf_int_j j).1 (ae_of_all _ (hf_nn j))).symm
    simp_rw [heq_j]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun j => integral_nonneg (hf_nn j)) hf_summ_int).symm
  have hae_fin_f : ∀ᵐ μ ∂(priorMeasure d σ), (∑' j : ℕ, ENNReal.ofReal (f j μ)) < ∞ :=
    ae_lt_top (Measurable.tsum fun j => (hf_meas j).ennreal_ofReal)
      (by rw [hlin_tonelli]; exact ENNReal.ofReal_ne_top)
  let Fsum : (Fin d → ℝ) → ℝ := fun μ => (∑' j : ℕ, ENNReal.ofReal (f j μ)).toReal
  have hFsum_int : Integrable Fsum (priorMeasure d σ) ∧
      ∫ μ, Fsum μ ∂(priorMeasure d σ) = ∑' j : ℕ, ∫ μ, f j μ ∂(priorMeasure d σ) := by
    have hmeas_F : Measurable Fsum := (Measurable.tsum fun j => (hf_meas j).ennreal_ofReal).ennreal_toReal
    have hint : Integrable Fsum (priorMeasure d σ) := by
      refine ⟨hmeas_F.aestronglyMeasurable, ?_⟩
      have hen : ∀ᵐ μ ∂(priorMeasure d σ), ‖Fsum μ‖ₑ = ∑' j : ℕ, ENNReal.ofReal (f j μ) := by
        filter_upwards [hae_fin_f] with μ hlt
        rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hlt.ne]
      simp only [HasFiniteIntegral, lintegral_congr_ae hen, hlin_tonelli]
      exact ENNReal.ofReal_lt_top
    refine ⟨hint, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => ENNReal.toReal_nonneg) hmeas_F.aestronglyMeasurable]
    have hcongr : ∀ᵐ μ ∂(priorMeasure d σ), ENNReal.ofReal (Fsum μ) = ∑' j : ℕ, ENNReal.ofReal (f j μ) := by
      filter_upwards [hae_fin_f] with μ hlt
      exact ENNReal.ofReal_toReal hlt.ne
    rw [lintegral_congr_ae hcongr, hlin_tonelli,
      ENNReal.toReal_ofReal (tsum_nonneg fun j => integral_nonneg (hf_nn j))]
  have hae_mi_eq : (fun μ => ∑' j : ℕ,
      let p := pmfK d σ ρ μ (B μ) (j + 1)
      let q := margPmfK d σ ρ B (j + 1)
      if p ≤ 0 ∨ q ≤ 0 then 0 else p * Real.log (p / q)) =ᵐ[priorMeasure d σ] Fsum := by
    filter_upwards [hae_fin_f] with μ hlt
    have hs_f : Summable (fun j : ℕ => f j μ) :=
      (ENNReal.summable_toReal hlt.ne).congr fun j => ENNReal.toReal_ofReal (hf_nn j μ)
    have hF_eq : Fsum μ = ∑' j : ℕ, f j μ := by
      dsimp only [Fsum]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => hf_nn j μ) hs_f,
        ENNReal.toReal_ofReal (tsum_nonneg fun j => hf_nn j μ)]
    rw [hF_eq]
    have hp_sum_μ : HasSum (fun j : ℕ => pmfK d σ ρ μ (B μ) (j + 1)) 1 :=
      (pmfK_hasSum_and_mean hd hσ hρ μ (hB μ)).1
    have hclean : (∑' j : ℕ,
        let p := pmfK d σ ρ μ (B μ) (j + 1)
        let q := margPmfK d σ ρ B (j + 1)
        if p ≤ 0 ∨ q ≤ 0 then 0 else p * Real.log (p / q)) =
        ∑' j : ℕ, pmfK d σ ρ μ (B μ) (j + 1) * Real.log (pmfK d σ ρ μ (B μ) (j + 1) / margPmfK d σ ρ B (j + 1)) := by
      refine tsum_congr fun j => ?_
      have hnot : ¬(pmfK d σ ρ μ (B μ) (j + 1) ≤ 0 ∨ margPmfK d σ ρ B (j + 1) ≤ 0) :=
        not_or.mpr ⟨not_le.mpr (pmfK_pos hd hσ hρ μ (hB μ) j), not_le.mpr (hm.2.1 j)⟩
      simp only [hnot, ↓reduceIte]
    rw [hclean]
    have hrew : (fun j : ℕ => pmfK d σ ρ μ (B μ) (j + 1) * Real.log (pmfK d σ ρ μ (B μ) (j + 1) / margPmfK d σ ρ B (j + 1))) =
        fun j => f j μ + pmfK d σ ρ μ (B μ) (j + 1) - margPmfK d σ ρ B (j + 1) := by
      ext j; dsimp only [f]; ring
    rw [hrew, (hs_f.add hp_sum_μ.summable).tsum_sub hm.2.2.summable, hs_f.tsum_add hp_sum_μ.summable,
      hp_sum_μ.tsum_eq, hm.2.2.tsum_eq]
    ring
  have hcondH_tonelli : Summable (fun j : ℕ =>
        ∫ μ, (-pmfK d σ ρ μ (B μ) (j + 1) * Real.log (pmfK d σ ρ μ (B μ) (j + 1))) ∂(priorMeasure d σ)) ∧
      (∑' j : ℕ, ∫ μ, (-pmfK d σ ρ μ (B μ) (j + 1) * Real.log (pmfK d σ ρ μ (B μ) (j + 1))) ∂(priorMeasure d σ)) =
        ∫ μ, condEntropyK d σ ρ μ (B μ) ∂(priorMeasure d σ) := by
    have hlin_H : (∑' j : ℕ, ENNReal.ofReal (∫ μ, (-pmfK d σ ρ μ (B μ) (j + 1) * Real.log (pmfK d σ ρ μ (B μ) (j + 1))) ∂(priorMeasure d σ))) =
        ENNReal.ofReal (∫ μ, condEntropyK d σ ρ μ (B μ) ∂(priorMeasure d σ)) := by
      have heq_j : ∀ j : ℕ, ENNReal.ofReal (∫ μ, (-pmfK d σ ρ μ (B μ) (j + 1) * Real.log (pmfK d σ ρ μ (B μ) (j + 1))) ∂(priorMeasure d σ)) =
          ∫⁻ μ, ENNReal.ofReal (-pmfK d σ ρ μ (B μ) (j + 1) * Real.log (pmfK d σ ρ μ (B μ) (j + 1))) ∂(priorMeasure d σ) := by
        intro j
        have hint : Integrable (fun μ => -pmfK d σ ρ μ (B μ) (j + 1) * Real.log (pmfK d σ ρ μ (B μ) (j + 1))) (priorMeasure d σ) := by
          refine (integrable_const (Real.exp (-1))).mono'
            (((hm.1 j).measurable.neg).mul (Real.measurable_log.comp (hm.1 j).measurable)).aestronglyMeasurable
            (ae_of_all _ fun μ => ?_)
          have hp := pmfK_pos hd hσ hρ μ (hB μ) j
          have hle1 : pmfK d σ ρ μ (B μ) (j + 1) ≤ 1 := by
            have h1 := pmfK_eq_sub_survival hd hσ hρ μ (hB μ) j
            linarith [agrsSurvival_le_one hd hσ hρ μ j, agrsSurvival_pos hd hσ hρ μ (j + 1)]
          have hnn : 0 ≤ -pmfK d σ ρ μ (B μ) (j + 1) * Real.log (pmfK d σ ρ μ (B μ) (j + 1)) := by
            nlinarith [Real.log_nonpos hp.le hle1]
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          linarith [mul_log_ge_neg_exp_neg_one hp]
        exact ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun μ => by
          dsimp only [Pi.zero_apply]
          have hp := pmfK_pos hd hσ hρ μ (hB μ) j
          have hle1 : pmfK d σ ρ μ (B μ) (j + 1) ≤ 1 := by
            have h1 := pmfK_eq_sub_survival hd hσ hρ μ (hB μ) j
            linarith [agrsSurvival_le_one hd hσ hρ μ j, agrsSurvival_pos hd hσ hρ μ (j + 1)]
          nlinarith [Real.log_nonpos hp.le hle1])
      have hm_H : ∀ j : ℕ, Measurable (fun μ : Fin d → ℝ =>
          ENNReal.ofReal (-pmfK d σ ρ μ (B μ) (j + 1) * Real.log (pmfK d σ ρ μ (B μ) (j + 1)))) := fun j =>
        (((hm.1 j).measurable.neg).mul (Real.measurable_log.comp (hm.1 j).measurable)).ennreal_ofReal
      simp_rw [heq_j]
      rw [← lintegral_tsum fun j => (hm_H j).aemeasurable,
        ofReal_integral_eq_lintegral_ofReal hcondH_int (ae_of_all _ fun μ => by
          dsimp only [Pi.zero_apply]
          unfold condEntropyK
          refine tsum_nonneg fun j => ?_
          simp only [not_le.mpr (pmfK_pos hd hσ hρ μ (hB μ) j), ↓reduceIte]
          have hp := pmfK_pos hd hσ hρ μ (hB μ) j
          have hle1 : pmfK d σ ρ μ (B μ) (j + 1) ≤ 1 := by
            have h1 := pmfK_eq_sub_survival hd hσ hρ μ (hB μ) j
            linarith [agrsSurvival_le_one hd hσ hρ μ j, agrsSurvival_pos hd hσ hρ μ (j + 1)]
          nlinarith [Real.log_nonpos hp.le hle1])]
      refine lintegral_congr fun μ => ?_
      have hs_μ : Summable (fun j : ℕ => -pmfK d σ ρ μ (B μ) (j + 1) * Real.log (pmfK d σ ρ μ (B μ) (j + 1))) :=
        (hpt μ).2.2.1.congr fun j => by dsimp only; simp only [not_le.mpr (pmfK_pos hd hσ hρ μ (hB μ) j), ↓reduceIte]
      have hcond_eq : condEntropyK d σ ρ μ (B μ) =
          ∑' j : ℕ, -pmfK d σ ρ μ (B μ) (j + 1) * Real.log (pmfK d σ ρ μ (B μ) (j + 1)) := by
        unfold condEntropyK; refine tsum_congr fun j => by simp only [not_le.mpr (pmfK_pos hd hσ hρ μ (hB μ) j), ↓reduceIte]
      rw [hcond_eq, ENNReal.ofReal_tsum_of_nonneg (fun j => by
        have hp := pmfK_pos hd hσ hρ μ (hB μ) j
        have hle1 : pmfK d σ ρ μ (B μ) (j + 1) ≤ 1 := by
          have h1 := pmfK_eq_sub_survival hd hσ hρ μ (hB μ) j
          linarith [agrsSurvival_le_one hd hσ hρ μ j, agrsSurvival_pos hd hσ hρ μ (j + 1)]
        nlinarith [Real.log_nonpos hp.le hle1]) hs_μ]
    have hterm_nn : ∀ j, 0 ≤ ∫ μ, (-pmfK d σ ρ μ (B μ) (j + 1) * Real.log (pmfK d σ ρ μ (B μ) (j + 1))) ∂(priorMeasure d σ) := fun j =>
      integral_nonneg fun μ => by
        dsimp only [Pi.zero_apply]
        have hp := pmfK_pos hd hσ hρ μ (hB μ) j
        have hle1 : pmfK d σ ρ μ (B μ) (j + 1) ≤ 1 := by
          have h1 := pmfK_eq_sub_survival hd hσ hρ μ (hB μ) j
          linarith [agrsSurvival_le_one hd hσ hρ μ j, agrsSurvival_pos hd hσ hρ μ (j + 1)]
        nlinarith [Real.log_nonpos hp.le hle1]
    have hs : Summable (fun j : ℕ => ∫ μ, (-pmfK d σ ρ μ (B μ) (j + 1) * Real.log (pmfK d σ ρ μ (B μ) (j + 1))) ∂(priorMeasure d σ)) :=
      (ENNReal.summable_toReal (by rw [hlin_H]; exact ENNReal.ofReal_ne_top)).congr fun j =>
        ENNReal.toReal_ofReal (hterm_nn j)
    have heq : (∑' j : ℕ, ∫ μ, (-pmfK d σ ρ μ (B μ) (j + 1) * Real.log (pmfK d σ ρ μ (B μ) (j + 1))) ∂(priorMeasure d σ)) =
        ∫ μ, condEntropyK d σ ρ μ (B μ) ∂(priorMeasure d σ) := by
      have h := ENNReal.ofReal_tsum_of_nonneg hterm_nn hs
      rw [hlin_H] at h
      exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hterm_nn)
        (integral_nonneg fun μ => by
          unfold condEntropyK
          refine tsum_nonneg fun j => ?_
          simp only [not_le.mpr (pmfK_pos hd hσ hρ μ (hB μ) j), ↓reduceIte]
          have hp := pmfK_pos hd hσ hρ μ (hB μ) j
          have hle1 : pmfK d σ ρ μ (B μ) (j + 1) ≤ 1 := by
            have h1 := pmfK_eq_sub_survival hd hσ hρ μ (hB μ) j
            linarith [agrsSurvival_le_one hd hσ hρ μ j, agrsSurvival_pos hd hσ hρ μ (j + 1)]
          nlinarith [Real.log_nonpos hp.le hle1])).mp h
    exact ⟨hs, heq⟩
  have hmi_int := hFsum_int.1.congr hae_mi_eq.symm
  have hmi_eq : mutualInfoKMu d σ ρ B = ∑' j : ℕ, ∫ μ, f j μ ∂(priorMeasure d σ) := by
    unfold mutualInfoKMu
    rw [integral_congr_ae hae_mi_eq, hFsum_int.2]
  have hmargH_clean : margEntropyK d σ ρ B =
      ∑' j : ℕ, -margPmfK d σ ρ B (j + 1) * Real.log (margPmfK d σ ρ B (j + 1)) := by
    unfold margEntropyK; refine tsum_congr fun j => by simp only [not_le.mpr (hm.2.1 j), ↓reduceIte]
  refine ⟨hmi_int, hmi_eq ▸ tsum_nonneg fun j => integral_nonneg (hf_nn j), ?_⟩
  rw [hmi_eq, hmargH_clean, ← hcondH_tonelli.2, ← hH_clean_marg.tsum_sub hcondH_tonelli.1]
  exact tsum_congr fun j => (hf_int_j j).2

/-- Factored helper for `theorem_4_part3_prior`: measurability of `μ ↦ expectedNegLogBeta d σ ρ μ (B μ)`. -/
lemma measurable_expectedNegLogBeta {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (B : (Fin d → ℝ) → ℕ → Set (Fin d → ℝ)) (hB : ∀ μ, IsCoveringEqualMass d σ ρ μ (B μ)) :
    Measurable (fun μ : Fin d → ℝ => expectedNegLogBeta d σ ρ μ (B μ)) := by
  have hpt := fun μ => theorem_4_part3_pointwise hd hσ hρ μ (hB μ)
  have heq : (fun μ : Fin d → ℝ => expectedNegLogBeta d σ ρ μ (B μ)) =
      fun μ => (∑' j : ℕ, ∫⁻ x, ENNReal.ofReal (alphaDensity d σ ρ μ j x * (-Real.log (canonBeta σ ρ μ j x)))
        ∂(proposalMeasure d σ ρ)).toReal := by
    ext μ
    have : IsProbabilityMeasure (agrsLaw d σ ρ (B μ)) := agrsLaw_isProb hd hσ hρ μ (hB μ)
    have hbeta_int_μ := (hpt μ).2.2.2.2.2.2.1
    have hae_supp_μ := (hpt μ).2.1
    let gB : (ℕ → (Fin d → ℝ) × ℝ) → ℝ := fun ω =>
      match stopTime d σ ρ μ (B μ) ω with
      | ((k : ℕ) : ℕ∞) => match k with | 0 => 0 | j + 1 => -Real.log (canonBeta σ ρ μ j (outputX d σ ρ μ (B μ) ω))
      | ⊤ => 0
    have hgB_nn : ∀ ω, 0 ≤ gB ω := fun ω => by
      dsimp only [gB]; cases stopTime d σ ρ μ (B μ) ω with
      | top => exact le_rfl
      | coe k => cases k with | zero => exact le_rfl | succ j =>
          exact neg_nonneg.mpr (Real.log_nonpos (le_min zero_le_one (le_max_left _ _)) (min_le_left _ _))
    have hae_eq : (fun ω => -Real.log (acceptProb d σ ρ μ (B μ) (stopTime d σ ρ μ (B μ) ω).toNat
        (outputX d σ ρ μ (B μ) ω))) =ᵐ[agrsLaw d σ ρ (B μ)] gB := by
      filter_upwards [hae_supp_μ] with ω ⟨j, hstop, hgt, _, _, _⟩
      have hgt' : agrsLevel d σ ρ μ j < densityRatio σ ρ μ (outputX d σ ρ μ (B μ) ω) := by
        rwa [algoLevel_eq_agrsLevel (hB μ) j] at hgt
      dsimp only [gB]; rw [hstop, ENat.toNat_natCast, (canonBeta_eq_acceptProb_of_pos hd hσ hρ μ (hB μ) j hgt').1]
    unfold expectedNegLogBeta
    rw [integral_congr_ae hae_eq,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hgB_nn) (hbeta_int_μ.aestronglyMeasurable.congr hae_eq)]
    congr 1
    have hpart : ∀ ω, ENNReal.ofReal (gB ω) =
        ∑' j : ℕ, ({ ω' | stopTime d σ ρ μ (B μ) ω' = ((j + 1 : ℕ) : ℕ∞) }).indicator
          (fun ω' => ENNReal.ofReal (-Real.log (canonBeta σ ρ μ j (outputX d σ ρ μ (B μ) ω')))) ω := by
      intro ω; cases hk : stopTime d σ ρ μ (B μ) ω with
      | top =>
        have h0 : gB ω = 0 := by simp only [gB, hk]; rfl
        rw [h0, ENNReal.ofReal_zero]; symm
        exact ENNReal.tsum_eq_zero.mpr fun j =>
          Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq, hk]; exact (WithTop.coe_ne_top).symm) _
      | coe k => cases k with
        | zero =>
          have h0 : gB ω = 0 := by simp only [gB, hk]
          rw [h0, ENNReal.ofReal_zero]; symm
          exact ENNReal.tsum_eq_zero.mpr fun j =>
            Set.indicator_of_notMem (by
              simp only [Set.mem_ofPred_eq, hk]
              intro h; exact (Nat.succ_ne_zero j) (Nat.cast_inj.mp h).symm) _
        | succ j0 =>
          have hv : gB ω = -Real.log (canonBeta σ ρ μ j0 (outputX d σ ρ μ (B μ) ω)) := by
            simp only [gB, hk]
          rw [hv]; symm; rw [tsum_eq_single j0]
          · exact Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq, hk]) _
          · intro j hj
            exact Set.indicator_of_notMem (by
              simp only [Set.mem_ofPred_eq, hk]
              intro h; exact hj (Nat.succ.inj (Nat.cast_inj.mp h)).symm) _
    have hcm : ∀ j : ℕ, Measurable (canonBeta σ ρ μ j) := fun j => by
      unfold canonBeta
      exact measurable_const.min (measurable_const.max
        ((measurable_const.mul ((densityRatio_measurable σ ρ μ).sub measurable_const)).div_const _))
    have hm_ind : ∀ j : ℕ, Measurable (fun ω =>
        ({ ω' | stopTime d σ ρ μ (B μ) ω' = ((j + 1 : ℕ) : ℕ∞) }).indicator
          (fun ω' => ENNReal.ofReal (-Real.log (canonBeta σ ρ μ j (outputX d σ ρ μ (B μ) ω')))) ω) := fun j =>
      ((Real.measurable_log.comp ((hcm j).comp (measurable_outputX μ (B μ)))).neg).ennreal_ofReal.indicator
        (measurableSet_stopTime_eq μ (B μ) j)
    simp_rw [hpart]
    rw [lintegral_tsum fun j => (hm_ind j).aemeasurable]
    refine tsum_congr fun j => ?_
    set p := pmfK d σ ρ μ (B μ) (j + 1)
    have hp : 0 < p := pmfK_pos hd hσ hρ μ (hB μ) j
    have hpmf_enn : agrsLaw d σ ρ (B μ) { ω | stopTime d σ ρ μ (B μ) ω = ((j + 1 : ℕ) : ℕ∞) } = ENNReal.ofReal p :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [lintegral_indicator (measurableSet_stopTime_eq μ (B μ) j)]
    have hm_f : Measurable (fun x : Fin d → ℝ => ENNReal.ofReal (-Real.log (canonBeta σ ρ μ j x))) :=
      (Real.measurable_log.comp (hcm j)).neg.ennreal_ofReal
    have hm_d : Measurable (fun x : Fin d → ℝ => ENNReal.ofReal (alphaDensity d σ ρ μ j x / pmfK d σ ρ μ (B μ) (j + 1))) :=
      ((measurable_alphaDensity hd hσ hρ μ j).div_const _).ennreal_ofReal
    have hcond_eq : ∫⁻ ω in { ω' | stopTime d σ ρ μ (B μ) ω' = ((j + 1 : ℕ) : ℕ∞) },
          ENNReal.ofReal (-Real.log (canonBeta σ ρ μ j (outputX d σ ρ μ (B μ) ω))) ∂(agrsLaw d σ ρ (B μ)) =
        ENNReal.ofReal p * ∫⁻ x, ENNReal.ofReal (-Real.log (canonBeta σ ρ μ j x))
          ∂(condOutputLaw d σ ρ μ (B μ) (j + 1)) := by
      unfold condOutputLaw
      rw [lintegral_map hm_f (measurable_outputX μ (B μ))]
      unfold ProbabilityTheory.cond
      rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc, hpmf_enn,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top, one_mul]
    rw [hcond_eq, (condOutputLaw_eq_withDensity hd hσ hρ μ (hB μ) j).1,
      lintegral_withDensity_eq_lintegral_mul (proposalMeasure d σ ρ) hm_d hm_f,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← ENNReal.ofReal_mul hp.le, mul_div_cancel₀ _ hp.ne',
      ← ENNReal.ofReal_mul (alphaDensity_nonneg hd hσ hρ μ j x)]
  rw [heq]
  have hcm_joint : ∀ j : ℕ, Measurable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => canonBeta σ ρ q.1 j q.2) := fun j => by
    unfold canonBeta
    have hm_r : Measurable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => densityRatio σ ρ q.1 q.2) :=
      (continuous_densityRatio_joint σ ρ).measurable
    have hm_L : Measurable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => agrsLevel d σ ρ q.1 j) :=
      ((continuous_agrsLevel_and_survival hd hσ hρ j).1.measurable).comp measurable_fst
    have hm_S : Measurable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => agrsSurvival d σ ρ q.1 (j + 1)) :=
      ((continuous_agrsLevel_and_survival hd hσ hρ j).2.measurable).comp measurable_fst
    exact measurable_const.min (measurable_const.max ((measurable_const.mul (hm_r.sub hm_L)).div hm_S))
  refine (Measurable.tsum fun j => ?_).ennreal_toReal
  exact (((measurable_alphaDensity_joint hd hσ hρ j).mul
    ((Real.measurable_log.comp (hcm_joint j)).neg)).ennreal_ofReal).lintegral_prod_right'

/-- Gaussian-prior marginal part of **Theorem 4(3)** in every dimension `d ≥ 1`. -/
theorem theorem_4_part3_prior {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (B : (Fin d → ℝ) → ℕ → Set (Fin d → ℝ)) (hB : ∀ μ, IsCoveringEqualMass d σ ρ μ (B μ)) :
    Summable (fun j : ℕ =>
      let p := margPmfK d σ ρ B (j + 1); if p ≤ 0 then 0 else -p * Real.log p) ∧
    Integrable (fun μ => expectedNegLogMass d σ ρ μ (B μ)) (priorMeasure d σ) ∧
    Integrable
      (fun μ => ∑' j : ℕ,
        let p := pmfK d σ ρ μ (B μ) (j + 1)
        let q := margPmfK d σ ρ B (j + 1)
        if p ≤ 0 ∨ q ≤ 0 then 0 else p * Real.log (p / q))
      (priorMeasure d σ) ∧
    Integrable (fun μ => condMutualInfoXK d σ ρ μ (B μ)) (priorMeasure d σ) ∧
    Integrable (fun μ => expectedNegLogSurv d σ ρ μ (B μ)) (priorMeasure d σ) ∧
    Integrable (fun μ => expectedNegLogBeta d σ ρ μ (B μ)) (priorMeasure d σ) ∧
    0 ≤ mutualInfoKMu d σ ρ B ∧
    0 ≤ ∫ μ, condMutualInfoXK d σ ρ μ (B μ) ∂(priorMeasure d σ) ∧
    0 < ∫ μ, expectedNegLogSurv d σ ρ μ (B μ) ∂(priorMeasure d σ) ∧
    0 < ∫ μ, expectedNegLogBeta d σ ρ μ (B μ) ∂(priorMeasure d σ) ∧
    margEntropyK d σ ρ B +
      (∫ μ, expectedNegLogMass d σ ρ μ (B μ) ∂(priorMeasure d σ)) - mutualInfo d σ ρ =
      mutualInfoKMu d σ ρ B +
        (∫ μ, condMutualInfoXK d σ ρ μ (B μ) ∂(priorMeasure d σ)) +
        (∫ μ, expectedNegLogSurv d σ ρ μ (B μ) ∂(priorMeasure d σ)) +
        (∫ μ, expectedNegLogBeta d σ ρ μ (B μ) ∂(priorMeasure d σ)) := by
  have hm := margPmfK_props hd hσ hρ B hB
  have hkl_prior := integral_klGauss_prior hd hσ hρ
  have hpt := fun μ => theorem_4_part3_pointwise hd hσ hρ μ (hB μ)
  -- 1. Prior integrability of expectedRuntime and summability of margEntropyK via Eq. (4.1)
  set C_aff : ℝ := 3 + (1 + Real.exp (-1) + max (Real.log (ballConst d)) 0) / gammaRate d
  have hrt_le : ∀ μ, expectedRuntime d σ ρ μ (B μ) ≤ (1 / gammaRate d) * klGauss d σ ρ μ + C_aff := by
    intro μ; linarith [(theorem_2_part2 hd hσ hρ).1 μ (B μ) (hB μ)]
  have hrt_meas : Measurable (fun μ : Fin d → ℝ => expectedRuntime d σ ρ μ (B μ)) := by
    have heq : (fun μ => expectedRuntime d σ ρ μ (B μ)) = fun μ => ∑' j : ℕ, agrsSurvival d σ ρ μ (j + 1) := by
      ext μ; exact (expectedRuntime_eq_tsum_survival hd hσ hρ μ (hB μ)).2
    rw [heq]
    refine measurable_of_tendsto_metrizable
      (f := fun N μ => ∑ j ∈ Finset.range N, agrsSurvival d σ ρ μ (j + 1))
      (fun N => Finset.measurable_sum _ fun j _ => ((continuous_agrsLevel_and_survival hd hσ hρ j).2).measurable)
      (tendsto_pi_nhds.mpr fun μ => (expectedRuntime_eq_tsum_survival hd hσ hρ μ (hB μ)).1.hasSum.tendsto_sum_nat)
  have hrt_int : Integrable (fun μ => expectedRuntime d σ ρ μ (B μ)) (priorMeasure d σ) := by
    refine ((hkl_prior.1.const_mul (1 / gammaRate d)).add (integrable_const C_aff)).mono'
      hrt_meas.aestronglyMeasurable (ae_of_all _ fun μ => ?_)
    have hnn : 0 ≤ expectedRuntime d σ ρ μ (B μ) := by
      rw [(expectedRuntime_eq_tsum_survival hd hσ hρ μ (hB μ)).2]
      exact tsum_nonneg fun j => (agrsSurvival_pos hd hσ hρ μ j).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hrt_le μ
  -- Tonelli: ∑' j, (j + 1) * margPmfK (j + 1) = ∫ μ, expectedRuntime μ dπ < ∞
  have hmarg_mean : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * margPmfK d σ ρ B (j + 1)) := by
    have hlin : (∑' j : ℕ, ENNReal.ofReal (((j + 1 : ℕ) : ℝ) * margPmfK d σ ρ B (j + 1))) =
        ENNReal.ofReal (∫ μ, expectedRuntime d σ ρ μ (B μ) ∂(priorMeasure d σ)) := by
      have heq_j : ∀ j : ℕ, ENNReal.ofReal (((j + 1 : ℕ) : ℝ) * margPmfK d σ ρ B (j + 1)) =
          ∫⁻ μ, ENNReal.ofReal (((j + 1 : ℕ) : ℝ) * pmfK d σ ρ μ (B μ) (j + 1)) ∂(priorMeasure d σ) := by
        intro j
        have hint : Integrable (fun μ => pmfK d σ ρ μ (B μ) (j + 1)) (priorMeasure d σ) := by
          refine (integrable_const (1 : ℝ)).mono' (hm.1 j).aestronglyMeasurable (ae_of_all _ fun μ => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (pmfK_pos hd hσ hρ μ (hB μ) j).le]
          have h1 := pmfK_eq_sub_survival hd hσ hρ μ (hB μ) j
          linarith [agrsSurvival_le_one hd hσ hρ μ j, agrsSurvival_pos hd hσ hρ μ (j + 1)]
        unfold margPmfK
        rw [← integral_const_mul]
        exact ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
          (ae_of_all _ fun μ => mul_nonneg (Nat.cast_nonneg _) (pmfK_pos hd hσ hρ μ (hB μ) j).le)
      simp_rw [heq_j]
      rw [← lintegral_tsum fun j => ((hm.1 j).measurable.const_mul _).ennreal_ofReal.aemeasurable,
        ofReal_integral_eq_lintegral_ofReal hrt_int (ae_of_all _ fun μ => by
          dsimp only [Pi.zero_apply]
          rw [(expectedRuntime_eq_tsum_survival hd hσ hρ μ (hB μ)).2]
          exact tsum_nonneg fun j => (agrsSurvival_pos hd hσ hρ μ j).le)]
      refine lintegral_congr fun μ => ?_
      have : IsProbabilityMeasure (agrsLaw d σ ρ (B μ)) := agrsLaw_isProb hd hσ hρ μ (hB μ)
      have hlinK := lintegral_comp_stopTime_eq_couple hd hσ hρ μ (hB μ) (fun k => ENNReal.ofReal (k : ℝ))
      have hrew : (fun j : ℕ => ENNReal.ofReal (((j + 1 : ℕ) : ℝ) * pmfK d σ ρ μ (B μ) (j + 1))) =
          fun j => ENNReal.ofReal ((j + 1 : ℕ) : ℝ) * ENNReal.ofReal (pmfK d σ ρ μ (B μ) (j + 1)) := by
        ext j; exact ENNReal.ofReal_mul (Nat.cast_nonneg _)
      rw [hrew, ← hlinK.1]
      exact (ofReal_integral_eq_lintegral_ofReal (pmfK_hasSum_and_mean hd hσ hρ μ (hB μ)).2.2.1
        (ae_of_all _ fun _ => Nat.cast_nonneg _)).symm
    exact (ENNReal.summable_toReal (by rw [hlin]; exact ENNReal.ofReal_ne_top)).congr fun j =>
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (hm.2.1 j).le)
  have hmargH_summ : Summable (fun j : ℕ =>
      let p := margPmfK d σ ρ B (j + 1); if p ≤ 0 then 0 else -p * Real.log p) :=
    (entropy_le_log_mean_add_one (fun j => (hm.2.1 j).le) hm.2.2 hmarg_mean).1
  -- 2. Prior integrability of condEntropyK and expectedNegLogMass
  have hcondH_int : Integrable (fun μ => condEntropyK d σ ρ μ (B μ)) (priorMeasure d σ) := by
    have hmeas : Measurable (fun μ => condEntropyK d σ ρ μ (B μ)) := by
      have heq : (fun μ => condEntropyK d σ ρ μ (B μ)) =
          fun μ => ∑' j : ℕ, -pmfK d σ ρ μ (B μ) (j + 1) * Real.log (pmfK d σ ρ μ (B μ) (j + 1)) := by
        ext μ; unfold condEntropyK
        refine tsum_congr fun j => by simp only [not_le.mpr (pmfK_pos hd hσ hρ μ (hB μ) j), ↓reduceIte]
      rw [heq]
      refine measurable_of_tendsto_metrizable
        (f := fun N μ => ∑ j ∈ Finset.range N, -pmfK d σ ρ μ (B μ) (j + 1) * Real.log (pmfK d σ ρ μ (B μ) (j + 1)))
        (fun N => Finset.measurable_sum _ fun j _ =>
          ((hm.1 j).measurable.neg).mul (Real.measurable_log.comp (hm.1 j).measurable))
        (tendsto_pi_nhds.mpr fun μ => ?_)
      have hs : Summable (fun j : ℕ => -pmfK d σ ρ μ (B μ) (j + 1) * Real.log (pmfK d σ ρ μ (B μ) (j + 1))) :=
        (hpt μ).2.2.1.congr fun j => by dsimp only; simp only [not_le.mpr (pmfK_pos hd hσ hρ μ (hB μ) j), ↓reduceIte]
      exact hs.hasSum.tendsto_sum_nat
    refine hrt_int.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun μ => ?_)
    have hnn : 0 ≤ condEntropyK d σ ρ μ (B μ) := by
      unfold condEntropyK
      refine tsum_nonneg fun j => ?_
      simp only [not_le.mpr (pmfK_pos hd hσ hρ μ (hB μ) j), ↓reduceIte]
      have hle1 : pmfK d σ ρ μ (B μ) (j + 1) ≤ 1 := by
        have h1 := pmfK_eq_sub_survival hd hσ hρ μ (hB μ) j
        linarith [agrsSurvival_le_one hd hσ hρ μ j, agrsSurvival_pos hd hσ hρ μ (j + 1)]
      nlinarith [pmfK_pos hd hσ hρ μ (hB μ) j, Real.log_nonpos (pmfK_pos hd hσ hρ μ (hB μ) j).le hle1]
    have hle_rt : condEntropyK d σ ρ μ (B μ) ≤ expectedRuntime d σ ρ μ (B μ) := by
      have hpmf := pmfK_hasSum_and_mean hd hσ hρ μ (hB μ)
      have hent := (entropy_le_log_mean_add_one (fun j => (pmfK_pos hd hσ hρ μ (hB μ) j).le) hpmf.1 hpmf.2.1).2
      rw [hpmf.2.2.2] at hent
      have hrt := expectedRuntime_eq_tsum_survival hd hσ hρ μ (hB μ)
      have hrt_pos : 0 < expectedRuntime d σ ρ μ (B μ) := by
        rw [hrt.2]
        have hle := hrt.1.le_tsum 0 fun j _ => (agrsSurvival_pos hd hσ hρ μ j).le
        exact lt_of_lt_of_le (agrsSurvival_pos hd hσ hρ μ 0) hle
      have hlog := Real.log_le_sub_one_of_pos hrt_pos
      unfold condEntropyK; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact hle_rt
  have hmass_prior_int : Integrable (fun μ => expectedNegLogMass d σ ρ μ (B μ)) (priorMeasure d σ) := by
    obtain ⟨cstar, hcstar_pos, hcstar_le⟩ := exists_refMass_exp_lower hd hσ hρ
    have hpt_sum : ∀ μ, expectedNegLogMass d σ ρ μ (B μ) =
        ∑' j : ℕ, pmfK d σ ρ μ (B μ) (j + 1) * (-Real.log (refMass d σ ρ j)) ∧
        Summable (fun j : ℕ => pmfK d σ ρ μ (B μ) (j + 1) * (-Real.log (refMass d σ ρ j))) := by
      intro μ
      let fM : ℕ → ℝ := fun k => -Real.log (proposalMeasure d σ ρ (B μ k)).toReal
      have hfM_nn : ∀ k, 0 ≤ fM k := fun k => by
        dsimp [fM]
        have hle1 : (proposalMeasure d σ ρ (B μ k)).toReal ≤ 1 := by
          have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := proposalMeasure d σ ρ) (s := B μ k))
          simpa using this
        exact neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg hle1)
      have htr := (integral_comp_stopTime_eq_couple hd hσ hρ μ (hB μ) fM hfM_nn).2.2 (hpt μ).2.2.2.1
      have hrew : ∀ j, fM (j + 1) * pmfK d σ ρ μ (B μ) (j + 1) =
          pmfK d σ ρ μ (B μ) (j + 1) * (-Real.log (refMass d σ ρ j)) := fun j => by
        dsimp [fM]; rw [(hB μ j).2.1, mul_comm]
      exact ⟨by unfold expectedNegLogMass; rw [htr.2]; exact tsum_congr hrew, htr.1.congr hrew⟩
    have hmeas : Measurable (fun μ => expectedNegLogMass d σ ρ μ (B μ)) := by
      have heq : (fun μ => expectedNegLogMass d σ ρ μ (B μ)) =
          fun μ => ∑' j : ℕ, pmfK d σ ρ μ (B μ) (j + 1) * (-Real.log (refMass d σ ρ j)) := by
        ext μ; exact (hpt_sum μ).1
      rw [heq]
      refine measurable_of_tendsto_metrizable
        (f := fun N μ => ∑ j ∈ Finset.range N, pmfK d σ ρ μ (B μ) (j + 1) * (-Real.log (refMass d σ ρ j)))
        (fun N => Finset.measurable_sum _ fun j _ => (hm.1 j).measurable.mul_const _)
        (tendsto_pi_nhds.mpr fun μ => (hpt_sum μ).2.hasSum.tendsto_sum_nat)
    refine ((integrable_const (-Real.log cstar)).add (hrt_int.const_mul (gammaRate d))).mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun μ => ?_)
    have hnn : 0 ≤ expectedNegLogMass d σ ρ μ (B μ) := by
      rw [(hpt_sum μ).1]
      refine tsum_nonneg fun j => mul_nonneg (pmfK_pos hd hσ hρ μ (hB μ) j).le ?_
      have hw1 := (refSeq_strict_mono hd hσ hρ j).2.2.2.1
      have hw_le1 : refMass d σ ρ j ≤ 1 := (refSeq_strict_mono hd hσ hρ j).2.2.2.2.1
      exact neg_nonneg.mpr (Real.log_nonpos hw1.le hw_le1)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, (hpt_sum μ).1]
    have hpmf := pmfK_hasSum_and_mean hd hσ hρ μ (hB μ)
    have hdom_summ : Summable (fun j : ℕ => (-Real.log cstar) * pmfK d σ ρ μ (B μ) (j + 1) +
        gammaRate d * (((j + 1 : ℕ) : ℝ) * pmfK d σ ρ μ (B μ) (j + 1))) :=
      (hpmf.1.summable.mul_left _).add (hpmf.2.1.mul_left _)
    have hle := (hpt_sum μ).2.tsum_le_tsum (fun j => by
      have hc := hcstar_le j
      have hj : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hγj : gammaRate d * (j : ℝ) ≤ gammaRate d * ((j + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hj (gammaRate_pos hd).le
      have hmul := mul_le_mul_of_nonneg_left
        (show -Real.log (refMass d σ ρ j) ≤ -Real.log cstar + gammaRate d * ((j + 1 : ℕ) : ℝ) by linarith)
        (pmfK_pos hd hσ hρ μ (hB μ) j).le
      linarith) hdom_summ
    rw [(hpmf.1.summable.mul_left _).tsum_add (hpmf.2.1.mul_left _), tsum_mul_left, tsum_mul_left,
      hpmf.1.tsum_eq, mul_one, hpmf.2.2.2] at hle
    exact hle
  -- 3. Exact mutual information identity H[K] - ∫ H[K|μ] dπ = I(K; μ) ≥ 0 via factored helper
  have hMI_all := mutualInfoKMu_eq_sub hd hσ hρ B hB hmargH_summ hcondH_int
  -- 4. Measurability and integrability of condMutualInfoXK, expectedNegLogSurv, expectedNegLogBeta
  have hdom_int : Integrable (fun μ =>
      condEntropyK d σ ρ μ (B μ) + expectedNegLogMass d σ ρ μ (B μ) - klGauss d σ ρ μ) (priorMeasure d σ) :=
    (hcondH_int.add hmass_prior_int).sub hkl_prior.1
  have hsurv_meas : Measurable (fun μ : Fin d → ℝ => expectedNegLogSurv d σ ρ μ (B μ)) := by
    have heq : (fun μ => expectedNegLogSurv d σ ρ μ (B μ)) =
        fun μ => ∑' j : ℕ, pmfK d σ ρ μ (B μ) (j + 1) * (-Real.log (agrsSurvival d σ ρ μ (j + 1))) := by
      ext μ
      let fS : ℕ → ℝ := fun k => -Real.log (algoSurvival d σ ρ μ (B μ) k)
      have hfS_nn : ∀ k, 0 ≤ fS k := fun k => by
        cases k with
        | zero => simp [fS, algoSurvival, survivalAt]
        | succ j =>
          dsimp [fS]; rw [algoSurvival_eq_agrsSurvival (hB μ) (j + 1)]
          exact neg_nonneg.mpr (Real.log_nonpos (agrsSurvival_pos hd hσ hρ μ j).le (agrsSurvival_le_one hd hσ hρ μ j))
      have htr := (integral_comp_stopTime_eq_couple hd hσ hρ μ (hB μ) fS hfS_nn).2.2 (hpt μ).2.2.2.2.2.1
      unfold expectedNegLogSurv; rw [htr.2]
      refine tsum_congr fun j => by dsimp [fS]; rw [algoSurvival_eq_agrsSurvival (hB μ) (j + 1), mul_comm]
    rw [heq]
    have hsumm : ∀ μ, Summable (fun j : ℕ => pmfK d σ ρ μ (B μ) (j + 1) * (-Real.log (agrsSurvival d σ ρ μ (j + 1)))) := by
      intro μ
      refine summable_of_sum_range_le (c := 1) (fun j => mul_nonneg (pmfK_pos hd hσ hρ μ (hB μ) j).le
        (neg_nonneg.mpr (Real.log_nonpos (agrsSurvival_pos hd hσ hρ μ j).le (agrsSurvival_le_one hd hσ hρ μ j))))
        (fun N => neg_sum_pmf_mul_log_survival_le_one hd hσ hρ μ (hB μ) N)
    refine measurable_of_tendsto_metrizable
      (f := fun N μ => ∑ j ∈ Finset.range N, pmfK d σ ρ μ (B μ) (j + 1) * (-Real.log (agrsSurvival d σ ρ μ (j + 1))))
      (fun N => Finset.measurable_sum _ fun j _ =>
        (hm.1 j).measurable.mul (Real.measurable_log.comp ((continuous_agrsLevel_and_survival hd hσ hρ j).2.measurable)).neg)
      (tendsto_pi_nhds.mpr fun μ => (hsumm μ).hasSum.tendsto_sum_nat)
  have hsurv_prior_int : Integrable (fun μ => expectedNegLogSurv d σ ρ μ (B μ)) (priorMeasure d σ) := by
    refine hdom_int.mono' hsurv_meas.aestronglyMeasurable (ae_of_all _ fun μ => ?_)
    have h := hpt μ
    rw [Real.norm_eq_abs, abs_of_nonneg h.2.2.2.2.2.2.2.2.1.le]
    linarith [h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2]
  have hbeta_meas_prior : Measurable (fun μ : Fin d → ℝ => expectedNegLogBeta d σ ρ μ (B μ)) :=
    measurable_expectedNegLogBeta hd hσ hρ B hB
  have hbeta_prior_int : Integrable (fun μ => expectedNegLogBeta d σ ρ μ (B μ)) (priorMeasure d σ) := by
    refine hdom_int.mono' hbeta_meas_prior.aestronglyMeasurable (ae_of_all _ fun μ => ?_)
    have h := hpt μ
    rw [Real.norm_eq_abs, abs_of_nonneg h.2.2.2.2.2.2.2.2.2.1.le]
    linarith [h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2]
  have hcmi_prior_int : Integrable (fun μ => condMutualInfoXK d σ ρ μ (B μ)) (priorMeasure d σ) := by
    have heq : (fun μ => condMutualInfoXK d σ ρ μ (B μ)) =
        fun μ => (condEntropyK d σ ρ μ (B μ) + expectedNegLogMass d σ ρ μ (B μ) - klGauss d σ ρ μ) -
          expectedNegLogSurv d σ ρ μ (B μ) - expectedNegLogBeta d σ ρ μ (B μ) := by
      ext μ; linarith [(hpt μ).2.2.2.2.2.2.2.2.2.2]
    rw [heq]; exact (hdom_int.sub hsurv_prior_int).sub hbeta_prior_int
  -- 5. Positivity and exact marginal decomposition
  have hcmi_nn : 0 ≤ ∫ μ, condMutualInfoXK d σ ρ μ (B μ) ∂(priorMeasure d σ) :=
    integral_nonneg fun μ => (hpt μ).2.2.2.2.2.2.2.1
  have hsurv_pos : 0 < ∫ μ, expectedNegLogSurv d σ ρ μ (B μ) ∂(priorMeasure d σ) := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun μ => (hpt μ).2.2.2.2.2.2.2.2.1.le) hsurv_prior_int]
    have hsup : Function.support (fun μ => expectedNegLogSurv d σ ρ μ (B μ)) = Set.univ := by
      ext μ; simp [Function.mem_support, (hpt μ).2.2.2.2.2.2.2.2.1.ne']
    rw [hsup, measure_univ]; exact zero_lt_one
  have hbeta_pos : 0 < ∫ μ, expectedNegLogBeta d σ ρ μ (B μ) ∂(priorMeasure d σ) := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun μ => (hpt μ).2.2.2.2.2.2.2.2.2.1.le) hbeta_prior_int]
    have hsup : Function.support (fun μ => expectedNegLogBeta d σ ρ μ (B μ)) = Set.univ := by
      ext μ; simp [Function.mem_support, (hpt μ).2.2.2.2.2.2.2.2.2.1.ne']
    rw [hsup, measure_univ]; exact zero_lt_one
  have hprior_eq : margEntropyK d σ ρ B +
      (∫ μ, expectedNegLogMass d σ ρ μ (B μ) ∂(priorMeasure d σ)) - mutualInfo d σ ρ =
      mutualInfoKMu d σ ρ B +
        (∫ μ, condMutualInfoXK d σ ρ μ (B μ) ∂(priorMeasure d σ)) +
        (∫ μ, expectedNegLogSurv d σ ρ μ (B μ) ∂(priorMeasure d σ)) +
        (∫ μ, expectedNegLogBeta d σ ρ μ (B μ) ∂(priorMeasure d σ)) := by
    have hint_pt : ∫ μ, (condEntropyK d σ ρ μ (B μ) + expectedNegLogMass d σ ρ μ (B μ) - klGauss d σ ρ μ)
          ∂(priorMeasure d σ) =
        ∫ μ, (condMutualInfoXK d σ ρ μ (B μ) + expectedNegLogSurv d σ ρ μ (B μ) +
          expectedNegLogBeta d σ ρ μ (B μ)) ∂(priorMeasure d σ) :=
      integral_congr_ae (ae_of_all _ fun μ => (hpt μ).2.2.2.2.2.2.2.2.2.2)
    have hlhs_add : Integrable (fun μ => condEntropyK d σ ρ μ (B μ) + expectedNegLogMass d σ ρ μ (B μ))
        (priorMeasure d σ) := hcondH_int.add hmass_prior_int
    have hrhs_add : Integrable (fun μ => condMutualInfoXK d σ ρ μ (B μ) + expectedNegLogSurv d σ ρ μ (B μ))
        (priorMeasure d σ) := hcmi_prior_int.add hsurv_prior_int
    rw [integral_sub hlhs_add hkl_prior.1,
      integral_add hcondH_int hmass_prior_int, hkl_prior.2,
      integral_add hrhs_add hbeta_prior_int,
      integral_add hcmi_prior_int hsurv_prior_int] at hint_pt
    linarith [hMI_all.2.2]
  exact ⟨hmargH_summ, hmass_prior_int, hMI_all.1, hcmi_prior_int, hsurv_prior_int, hbeta_prior_int,
    hMI_all.2.1, hcmi_nn, hsurv_pos, hbeta_pos, hprior_eq⟩

/-! ### Theorem 4(4): Pointwise, Prior-Averaged, and Sharpened Combined Bound-Mass Cost in 1D -/

/-- **Theorem 4(4):** Sharp pointwise, prior-averaged, and combined ideal bound-mass bounds in 1D. -/
theorem theorem_4_part4 :
    (∀ (σ ρ : ℝ), 0 < σ → 0 < ρ → ∀ (μ : Fin 1 → ℝ) (B : ℕ → Set (Fin 1 → ℝ)),
      IsCoveringEqualMass 1 σ ρ μ B →
      klGauss 1 σ ρ μ - 22 / 10 < expectedNegLogMass 1 σ ρ μ B ∧
      expectedNegLogMass 1 σ ρ μ B < klGauss 1 σ ρ μ + 55 / 10) ∧
    (∀ (σ ρ : ℝ), 0 < σ → 0 < ρ → ∀ B : (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ),
      IsBorelFamily 1 B → (∀ μ, IsCoveringEqualMass 1 σ ρ μ (B μ)) →
      mutualInfo 1 σ ρ - 22 / 10 <
        ∫ μ, expectedNegLogMass 1 σ ρ μ (B μ) ∂(priorMeasure 1 σ) ∧
      ∫ μ, expectedNegLogMass 1 σ ρ μ (B μ) ∂(priorMeasure 1 σ) <
        mutualInfo 1 σ ρ + 55 / 10 ∧
      mutualInfo 1 σ ρ <
        margEntropyK 1 σ ρ B + ∫ μ, expectedNegLogMass 1 σ ρ μ (B μ) ∂(priorMeasure 1 σ) ∧
      margEntropyK 1 σ ρ B + ∫ μ, expectedNegLogMass 1 σ ρ μ (B μ) ∂(priorMeasure 1 σ) <
        mutualInfo 1 σ ρ + 98 / 10) := by
  have hpt : ∀ (σ ρ : ℝ), 0 < σ → 0 < ρ → ∀ (μ : Fin 1 → ℝ) (B : ℕ → Set (Fin 1 → ℝ)),
      IsCoveringEqualMass 1 σ ρ μ B →
      klGauss 1 σ ρ μ - 22 / 10 < expectedNegLogMass 1 σ ρ μ B ∧
      expectedNegLogMass 1 σ ρ μ B < klGauss 1 σ ρ μ + 55 / 10 := by
    intro σ ρ hσ hρ μ B hB
    set t := noiseRatio σ ρ
    set J := crossoverIndex σ ρ
    have ht0 : 0 < t := noiseRatio_pos hσ hρ
    have ht1 : t < 1 := noiseRatio_lt_one hσ hρ
    have : IsProbabilityMeasure (coupleMeasure 1 μ ρ) := coupleMeasure_isProb 1 μ hρ
    have : IsProbabilityMeasure (agrsLaw 1 σ ρ B) := agrsLaw_isProb le_rfl hσ hρ μ hB
    have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
    have hcp := coupleMeasure_tildeK_eq le_rfl hσ hρ μ hB
    let fM : ℕ → ℝ := fun k => -Real.log (proposalMeasure 1 σ ρ (B k)).toReal
    have hfM_nn : ∀ k, 0 ≤ fM k := fun k => by
      dsimp [fM]
      have hle1 : (proposalMeasure 1 σ ρ (B k)).toReal ≤ 1 := by
        have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := proposalMeasure 1 σ ρ) (s := B k))
        simpa using this
      exact neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg hle1)
    have htr := integral_comp_stopTime_eq_couple le_rfl hσ hρ μ hB fM hfM_nn
    have hfM_int_law : Integrable (fun ω => fM (stopTime 1 σ ρ μ B ω).toNat) (agrsLaw 1 σ ρ B) :=
      (theorem_4_part3_pointwise le_rfl hσ hρ μ hB).2.2.2.1
    have hfM_int_cp : Integrable (fun p => fM (tildeK 1 σ ρ μ p).toNat) (coupleMeasure 1 μ ρ) :=
      htr.1.mp hfM_int_law
    -- 1. Pointwise lower bound: -ln P(B_{K̃}) > ln r_μ(X) + ln U - ln(33/10) a.s.
    have hlower : klGauss 1 σ ρ μ - 22 / 10 < expectedNegLogMass 1 σ ρ μ B := by
      unfold expectedNegLogMass
      change _ < ∫ ω, fM (stopTime 1 σ ρ μ B ω).toNat ∂(agrsLaw 1 σ ρ B)
      rw [htr.2.1]
      have hlogr_Q_int : Integrable (fun x => Real.log (densityRatio σ ρ μ x)) (targetMeasure 1 μ ρ) :=
        integrable_log_densityRatio_target hσ hρ μ
      have hlogr_prod : Integrable (fun p : (Fin 1 → ℝ) × ℝ => Real.log (densityRatio σ ρ μ p.1)) (coupleMeasure 1 μ ρ) ∧
          ∫ p : (Fin 1 → ℝ) × ℝ, Real.log (densityRatio σ ρ μ p.1) ∂(coupleMeasure 1 μ ρ) = klGauss 1 σ ρ μ := by
        have hint : Integrable (fun p : (Fin 1 → ℝ) × ℝ => Real.log (densityRatio σ ρ μ p.1)) (coupleMeasure 1 μ ρ) := by
          unfold coupleMeasure; exact hlogr_Q_int.comp_fst _
        refine ⟨hint, ?_⟩
        unfold coupleMeasure; rw [integral_prod _ hint]; simp [klGauss]
      have hlogu_prod : Integrable (fun p : (Fin 1 → ℝ) × ℝ => -Real.log p.2) (coupleMeasure 1 μ ρ) ∧
          ∫ p : (Fin 1 → ℝ) × ℝ, (-Real.log p.2) ∂(coupleMeasure 1 μ ρ) = 1 := by
        have hint : Integrable (fun p : (Fin 1 → ℝ) × ℝ => -Real.log p.2) (coupleMeasure 1 μ ρ) := by
          unfold coupleMeasure; exact integral_neg_log_Icc_zero_one.1.comp_snd _
        refine ⟨hint, ?_⟩
        unfold coupleMeasure; rw [integral_prod _ hint]; simp [integral_neg_log_Icc_zero_one.2]
      have hpt_ae : ∀ᵐ p ∂(coupleMeasure 1 μ ρ),
          Real.log (densityRatio σ ρ μ p.1) - (-Real.log p.2) - Real.log (33 / 10) ≤
            fM (tildeK 1 σ ρ μ p).toNat := by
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
          have hL_lt := agrsLevel_one_lt_inv_refMass hσ hρ μ j
          have hprod_lt : p.2 * densityRatio σ ρ μ p.1 < (33 / 10 : ℝ) / refMass 1 σ ρ j :=
            lt_of_le_of_lt hle_L hL_lt
          have hlog_lt := Real.log_lt_log (mul_pos hu.1 (densityRatio_pos hσ hρ μ p.1)) hprod_lt
          rw [Real.log_mul hu.1.ne' (densityRatio_pos hσ hρ μ p.1).ne',
            Real.log_div (by norm_num) (refSeq_strict_mono le_rfl hσ hρ j).2.2.2.1.ne'] at hlog_lt
          have hfM_eq : fM (j + 1) = -Real.log (refMass 1 σ ρ j) := by dsimp [fM]; rw [(hB j).2.1]
          rw [hfM_eq]; linarith
      have hdiff1 : Integrable (fun p : (Fin 1 → ℝ) × ℝ => Real.log (densityRatio σ ρ μ p.1) - (-Real.log p.2))
          (coupleMeasure 1 μ ρ) := hlogr_prod.1.sub hlogu_prod.1
      have hdiff2 : Integrable (fun p : (Fin 1 → ℝ) × ℝ => Real.log (densityRatio σ ρ μ p.1) - (-Real.log p.2) -
          Real.log (33 / 10)) (coupleMeasure 1 μ ρ) := hdiff1.sub (integrable_const _)
      have hint_le := integral_mono_ae hdiff2 hfM_int_cp hpt_ae
      rw [integral_sub hdiff1 (integrable_const _),
        integral_sub hlogr_prod.1 hlogu_prod.1, integral_const, probReal_univ, one_smul,
        hlogr_prod.2, hlogu_prod.2] at hint_le
      have hlog33 : Real.log (33 / 10 : ℝ) < 12 / 10 := by
        have hsum := Real.sum_le_exp_of_nonneg (x := (12 / 10 : ℝ)) (by norm_num) 6
        have hnum : (33 / 10 : ℝ) < ∑ i ∈ Finset.range 6, (12 / 10 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
          simp [Finset.sum_range_succ, Nat.factorial]; norm_num
        have := Real.log_lt_log (by norm_num) (lt_of_lt_of_le hnum hsum)
        rwa [Real.log_exp] at this
      linarith
    -- 2. Pointwise upper bound: -ln P(B_k) ≤ I + ln(20/3) + (ln 3 / 2) * (k - J)_+
    have hupper : expectedNegLogMass 1 σ ρ μ B < klGauss 1 σ ρ μ + 55 / 10 := by
      have h3 := lemma_3_3_concentration hσ hρ μ hB
      have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have hpt_up : ∀ᵐ ω ∂(agrsLaw 1 σ ρ B),
          fM (stopTime 1 σ ρ μ B ω).toNat ≤
            Real.log (1 / t) + Real.log (20 / 3) +
              (Real.log 3 / 2) * max (((stopTime 1 σ ρ μ B ω).toNat : ℝ) - (J : ℝ)) 0 := by
        have hae_fin : ∀ᵐ ω ∂(agrsLaw 1 σ ρ B), stopTime 1 σ ρ μ B ω < ⊤ := by
          filter_upwards [(theorem_4_part3_pointwise le_rfl hσ hρ μ hB).2.1] with ω ⟨j, hstop, _⟩
          rw [hstop]; exact WithTop.coe_lt_top _
        filter_upwards [hae_fin] with ω hlt
        obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
        cases k with
        | zero =>
          exfalso
          have hge1 : ((1 : ℕ) : ℕ∞) ≤ stopTime 1 σ ρ μ B ω :=
            le_sInf fun m ⟨j, hm, _⟩ => by rw [hm]; exact_mod_cast Nat.succ_pos j
          rw [← hk] at hge1; norm_cast at hge1
        | succ j =>
          have hk' : stopTime 1 σ ρ μ B ω = ((j + 1 : ℕ) : ℕ∞) := hk.symm
          rw [hk', ENat.toNat_natCast]
          have hfM_eq : fM (j + 1) = -Real.log (refMass 1 σ ρ j) := by dsimp [fM]; rw [(hB j).2.1]
          rw [hfM_eq]
          by_cases hjJ : j ≤ J
          · -- w_j ≥ w_J > (3/20) t
            have hw_ge : refMass 1 σ ρ J ≤ refMass 1 σ ρ j := by
              have hanti : Antitone (refMass 1 σ ρ) :=
                antitone_nat_of_succ_le fun n => (refSeq_strict_mono le_rfl hσ hρ n).2.2.2.2.2.2.1.le
              exact hanti hjJ
            have hwJ := (refMass_crossover_bounds hσ hρ 0).1
            simp only [Nat.add_zero, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one] at hwJ
            have hlog_lt := Real.log_lt_log (by positivity) (lt_of_lt_of_le hwJ hw_ge)
            rw [Real.log_mul (by norm_num) ht0.ne'] at hlog_lt
            rw [Real.log_div one_ne_zero ht0.ne', Real.log_one, zero_sub]
            have hlog203 : -Real.log (3 / 20 : ℝ) = Real.log (20 / 3 : ℝ) := by
              rw [← Real.log_inv]; congr 1; norm_num
            have hmax_nn : 0 ≤ (Real.log 3 / 2) * max (((j + 1 : ℕ) : ℝ) - (J : ℝ)) 0 :=
              mul_nonneg (half_pos hlog3).le (le_max_right _ _)
            linarith
          · set n : ℕ := j - J
            have hj_eq : j = J + n := by omega
            have hw_gt := (refMass_crossover_bounds hσ hρ n).1
            rw [← hj_eq] at hw_gt
            have hlog_lt := Real.log_lt_log (by positivity) hw_gt
            rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) ht0.ne',
              Real.log_rpow (by norm_num : (0 : ℝ) < 3)] at hlog_lt
            rw [Real.log_div one_ne_zero ht0.ne', Real.log_one, zero_sub]
            have hlog203 : -Real.log (3 / 20 : ℝ) = Real.log (20 / 3 : ℝ) := by
              rw [← Real.log_inv]; congr 1; norm_num
            have hn_le : (n : ℝ) ≤ max (((j + 1 : ℕ) : ℝ) - (J : ℝ)) 0 := by
              have h1 : (n : ℝ) ≤ ((j + 1 : ℕ) : ℝ) - (J : ℝ) := by
                have : J + n ≤ j + 1 := by omega
                have h2 : (J : ℝ) + (n : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast this
                linarith
              exact le_trans h1 (le_max_left _ _)
            nlinarith
      have hK_int : Integrable (fun ω => ((stopTime 1 σ ρ μ B ω).toNat : ℝ)) (agrsLaw 1 σ ρ B) :=
        (pmfK_hasSum_and_mean le_rfl hσ hρ μ hB).2.2.1
      have hpos_int : Integrable (fun ω => max (((stopTime 1 σ ρ μ B ω).toNat : ℝ) - (J : ℝ)) 0) (agrsLaw 1 σ ρ B) :=
        (hK_int.sub (integrable_const _)).pos_part
      have hup_int : Integrable (fun ω => Real.log (1 / t) + Real.log (20 / 3) +
          (Real.log 3 / 2) * max (((stopTime 1 σ ρ μ B ω).toNat : ℝ) - (J : ℝ)) 0) (agrsLaw 1 σ ρ B) :=
        (integrable_const _).add (hpos_int.const_mul _)
      have hint_le := integral_mono_ae hfM_int_law hup_int hpt_up
      rw [integral_add (integrable_const _) (hpos_int.const_mul _), integral_const, integral_const_mul,
        probReal_univ, one_smul] at hint_le
      have hlog32 : Real.log (20 / 3 : ℝ) + Real.log 3 + Real.log (8 / 5 : ℝ) = Real.log 32 := by
        rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
        congr 1; norm_num
      have hlog32_lt : Real.log 32 < 35 / 10 := by
        rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
        norm_num; linarith [Real.log_two_lt_d9]
      have hkl_eq : klGauss 1 σ ρ μ =
          Real.log (1 / t) + (normSq μ / (σ ^ 2 + ρ ^ 2) - (1 - t ^ 2)) / 2 :=
        klGauss_one_eq_noiseRatio hσ hρ μ
      have h3_up : Real.log 3 / 2 *
            ∫ ω, max (((stopTime 1 σ ρ μ B ω).toNat : ℝ) - (J : ℝ)) 0 ∂(agrsLaw 1 σ ρ B) <
          normSq μ / (2 * (σ ^ 2 + ρ ^ 2)) + Real.log 3 + 3 / 2 + Real.log (8 / 5) := h3.2.2.1
      have h1t_lt : (1 - t ^ 2) / 2 < 1 / 2 := by nlinarith
      have hnorm_half : normSq μ / (σ ^ 2 + ρ ^ 2) / 2 = normSq μ / (2 * (σ ^ 2 + ρ ^ 2)) := by
        rw [div_div, mul_comm]
      unfold expectedNegLogMass
      change ∫ ω, fM (stopTime 1 σ ρ μ B ω).toNat ∂(agrsLaw 1 σ ρ B) < _
      linarith
    exact ⟨hlower, hupper⟩
  refine ⟨hpt, fun σ ρ hσ hρ B hBFam hB => ?_⟩
  have hkl_prior := integral_klGauss_prior le_rfl hσ hρ
  have hp3 := theorem_4_part3_prior le_rfl hσ hρ B hB
  have hmass_int : Integrable (fun μ => expectedNegLogMass 1 σ ρ μ (B μ)) (priorMeasure 1 σ) := hp3.2.1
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
  have hlo : mutualInfo 1 σ ρ - 22 / 10 < ∫ μ, expectedNegLogMass 1 σ ρ μ (B μ) ∂(priorMeasure 1 σ) := by
    have hkl_sub : Integrable (fun μ : Fin 1 → ℝ => klGauss 1 σ ρ μ - 22 / 10) (priorMeasure 1 σ) :=
      hkl_prior.1.sub (integrable_const _)
    have h := hstrict_int _ _ hkl_sub hmass_int
      fun μ => (hpt σ ρ hσ hρ μ (B μ) (hB μ)).1
    rw [integral_sub hkl_prior.1 (integrable_const _), integral_const, probReal_univ, one_smul, hkl_prior.2] at h
    exact h
  have hhi : ∫ μ, expectedNegLogMass 1 σ ρ μ (B μ) ∂(priorMeasure 1 σ) < mutualInfo 1 σ ρ + 55 / 10 := by
    have hkl_add : Integrable (fun μ : Fin 1 → ℝ => klGauss 1 σ ρ μ + 55 / 10) (priorMeasure 1 σ) :=
      hkl_prior.1.add (integrable_const _)
    have h := hstrict_int _ _ hmass_int hkl_add
      fun μ => (hpt σ ρ hσ hρ μ (B μ) (hB μ)).2
    rw [integral_add hkl_prior.1 (integrable_const _), integral_const, probReal_univ, one_smul, hkl_prior.2] at h
    exact h
  have hH_lt : margEntropyK 1 σ ρ B < 43 / 10 := theorem_4_part2.1 σ ρ hσ hρ B hBFam hB
  have hcomb_lo : mutualInfo 1 σ ρ <
      margEntropyK 1 σ ρ B + ∫ μ, expectedNegLogMass 1 σ ρ μ (B μ) ∂(priorMeasure 1 σ) := by
    linarith [hp3.2.2.2.2.2.2.1, hp3.2.2.2.2.2.2.2.1, hp3.2.2.2.2.2.2.2.2.1,
      hp3.2.2.2.2.2.2.2.2.2.1, hp3.2.2.2.2.2.2.2.2.2.2]
  have hcomb_hi : margEntropyK 1 σ ρ B + ∫ μ, expectedNegLogMass 1 σ ρ μ (B μ) ∂(priorMeasure 1 σ) <
      mutualInfo 1 σ ρ + 98 / 10 := by linarith
  exact ⟨hlo, hhi, hcomb_lo, hcomb_hi⟩

/-- **C4 (Theorem 4):** The four parts as proved in this file. The compared statement in `Main.lean`
adds to Part 3 the facts on the Gaussian channel that `ChannelFacts.lean` collects. -/
theorem theorem_4_entropy_and_excess_decomposition_proved :
    ((∀ (σ ρ : ℝ), 0 < σ → 0 < ρ → ∀ (μ : Fin 1 → ℝ) (B : ℕ → Set (Fin 1 → ℝ)),
        IsCoveringEqualMass 1 σ ρ μ B →
        MeasureTheory.Integrable
          (fun ω => max ((crossoverIndex σ ρ : ℝ) - ((stopTime 1 σ ρ μ B ω).toNat : ℝ)) 0)
          (agrsLaw 1 σ ρ B) ∧
        MeasureTheory.Integrable
          (fun ω => max (((stopTime 1 σ ρ μ B ω).toNat : ℝ) - (crossoverIndex σ ρ : ℝ)) 0)
          (agrsLaw 1 σ ρ B) ∧
        (∫ ω, max ((crossoverIndex σ ρ : ℝ) - ((stopTime 1 σ ρ μ B ω).toNat : ℝ)) 0
          ∂(agrsLaw 1 σ ρ B) < 6) ∧
        (∫ ω, max (((stopTime 1 σ ρ μ B ω).toNat : ℝ) - (crossoverIndex σ ρ : ℝ)) 0
          ∂(agrsLaw 1 σ ρ B) < normSq μ / ((σ ^ 2 + ρ ^ 2) * Real.log 3) + 56 / 10)) ∧
      (∀ (σ ρ : ℝ), 0 < σ → 0 < ρ → ∀ B : (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ),
        IsBorelFamily 1 B → (∀ μ, IsCoveringEqualMass 1 σ ρ μ (B μ)) →
        (∀ μ, MeasureTheory.Integrable
          (fun ω => |((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (crossoverIndex σ ρ : ℝ)|)
          (agrsLaw 1 σ ρ (B μ))) ∧
        MeasureTheory.Integrable
          (fun μ => ∫ ω, |((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (crossoverIndex σ ρ : ℝ)|
            ∂(agrsLaw 1 σ ρ (B μ)))
          (priorMeasure 1 σ) ∧
        (∫ μ, (∫ ω, |((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (crossoverIndex σ ρ : ℝ)|
          ∂(agrsLaw 1 σ ρ (B μ))) ∂(priorMeasure 1 σ)) < 126 / 10)) ∧
    ((∀ (σ ρ : ℝ), 0 < σ → 0 < ρ → ∀ B : (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ),
        IsBorelFamily 1 B → (∀ μ, IsCoveringEqualMass 1 σ ρ μ (B μ)) →
        margEntropyK 1 σ ρ B < 43 / 10) ∧
      (∀ BFam : ℝ → ℝ → (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ),
        (∀ σ ρ : ℝ, 0 < σ → 0 < ρ →
          IsBorelFamily 1 (BFam σ ρ) ∧ ∀ μ, IsCoveringEqualMass 1 σ ρ μ (BFam σ ρ μ)) →
        sSup { h : ℝ | ∃ σ ρ : ℝ, 0 < σ ∧ 0 < ρ ∧ h = margEntropyK 1 σ ρ (BFam σ ρ) } <
          43 / 10)) ∧
    (∀ (d : ℕ), 1 ≤ d → ∀ (σ ρ : ℝ), 0 < σ → 0 < ρ →
      (∀ (μ₀ : Fin d → ℝ) (B : ℕ → Set (Fin d → ℝ)), IsCoveringEqualMass d σ ρ μ₀ B →
        (∀ j : ℕ, 0 < pmfK d σ ρ μ₀ B (j + 1)) ∧
        (∀ᵐ ω ∂(agrsLaw d σ ρ B),
          ∃ j : ℕ, stopTime d σ ρ μ₀ B ω = ((j + 1 : ℕ) : ℕ∞) ∧
            algoLevel d σ ρ μ₀ B j < densityRatio σ ρ μ₀ (outputX d σ ρ μ₀ B ω) ∧
            outputX d σ ρ μ₀ B ω ∈ B (j + 1) ∧
            algoSurvival d σ ρ μ₀ B (j + 1) ∈ Set.Ioc 0 1 ∧
            acceptProb d σ ρ μ₀ B (j + 1) (outputX d σ ρ μ₀ B ω) ∈ Set.Ioc 0 1) ∧
        Summable (fun j : ℕ =>
          let p := pmfK d σ ρ μ₀ B (j + 1); if p ≤ 0 then 0 else -p * Real.log p) ∧
        MeasureTheory.Integrable
          (fun ω => -Real.log (proposalMeasure d σ ρ (B (stopTime d σ ρ μ₀ B ω).toNat)).toReal)
          (agrsLaw d σ ρ B) ∧
        Summable (fun j : ℕ => pmfK d σ ρ μ₀ B (j + 1) *
          klMeasures (condOutputLaw d σ ρ μ₀ B (j + 1)) (targetMeasure d μ₀ ρ)) ∧
        MeasureTheory.Integrable
          (fun ω => -Real.log (algoSurvival d σ ρ μ₀ B (stopTime d σ ρ μ₀ B ω).toNat))
          (agrsLaw d σ ρ B) ∧
        MeasureTheory.Integrable
          (fun ω => -Real.log (acceptProb d σ ρ μ₀ B (stopTime d σ ρ μ₀ B ω).toNat
            (outputX d σ ρ μ₀ B ω)))
          (agrsLaw d σ ρ B) ∧
        0 ≤ condMutualInfoXK d σ ρ μ₀ B ∧
        0 < expectedNegLogSurv d σ ρ μ₀ B ∧
        0 < expectedNegLogBeta d σ ρ μ₀ B ∧
        condEntropyK d σ ρ μ₀ B + expectedNegLogMass d σ ρ μ₀ B - klGauss d σ ρ μ₀ =
          condMutualInfoXK d σ ρ μ₀ B + expectedNegLogSurv d σ ρ μ₀ B +
            expectedNegLogBeta d σ ρ μ₀ B) ∧
      (∀ B : (Fin d → ℝ) → ℕ → Set (Fin d → ℝ),
        IsBorelFamily d B → (∀ μ, IsCoveringEqualMass d σ ρ μ (B μ)) →
        Summable (fun j : ℕ =>
          let p := margPmfK d σ ρ B (j + 1); if p ≤ 0 then 0 else -p * Real.log p) ∧
        MeasureTheory.Integrable (fun μ => expectedNegLogMass d σ ρ μ (B μ)) (priorMeasure d σ) ∧
        MeasureTheory.Integrable
          (fun μ => ∑' j : ℕ,
            let p := pmfK d σ ρ μ (B μ) (j + 1)
            let q := margPmfK d σ ρ B (j + 1)
            if p ≤ 0 ∨ q ≤ 0 then 0 else p * Real.log (p / q))
          (priorMeasure d σ) ∧
        MeasureTheory.Integrable (fun μ => condMutualInfoXK d σ ρ μ (B μ)) (priorMeasure d σ) ∧
        MeasureTheory.Integrable (fun μ => expectedNegLogSurv d σ ρ μ (B μ)) (priorMeasure d σ) ∧
        MeasureTheory.Integrable (fun μ => expectedNegLogBeta d σ ρ μ (B μ)) (priorMeasure d σ) ∧
        0 ≤ mutualInfoKMu d σ ρ B ∧
        0 ≤ ∫ μ, condMutualInfoXK d σ ρ μ (B μ) ∂(priorMeasure d σ) ∧
        0 < ∫ μ, expectedNegLogSurv d σ ρ μ (B μ) ∂(priorMeasure d σ) ∧
        0 < ∫ μ, expectedNegLogBeta d σ ρ μ (B μ) ∂(priorMeasure d σ) ∧
        margEntropyK d σ ρ B +
          (∫ μ, expectedNegLogMass d σ ρ μ (B μ) ∂(priorMeasure d σ)) - mutualInfo d σ ρ =
          mutualInfoKMu d σ ρ B +
            (∫ μ, condMutualInfoXK d σ ρ μ (B μ) ∂(priorMeasure d σ)) +
            (∫ μ, expectedNegLogSurv d σ ρ μ (B μ) ∂(priorMeasure d σ)) +
            (∫ μ, expectedNegLogBeta d σ ρ μ (B μ) ∂(priorMeasure d σ)))) ∧
    ((∀ (σ ρ : ℝ), 0 < σ → 0 < ρ → ∀ (μ : Fin 1 → ℝ) (B : ℕ → Set (Fin 1 → ℝ)),
        IsCoveringEqualMass 1 σ ρ μ B →
        klGauss 1 σ ρ μ - 22 / 10 < expectedNegLogMass 1 σ ρ μ B ∧
        expectedNegLogMass 1 σ ρ μ B < klGauss 1 σ ρ μ + 55 / 10) ∧
      (∀ (σ ρ : ℝ), 0 < σ → 0 < ρ → ∀ B : (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ),
        IsBorelFamily 1 B → (∀ μ, IsCoveringEqualMass 1 σ ρ μ (B μ)) →
        mutualInfo 1 σ ρ - 22 / 10 <
          ∫ μ, expectedNegLogMass 1 σ ρ μ (B μ) ∂(priorMeasure 1 σ) ∧
        ∫ μ, expectedNegLogMass 1 σ ρ μ (B μ) ∂(priorMeasure 1 σ) <
          mutualInfo 1 σ ρ + 55 / 10 ∧
        mutualInfo 1 σ ρ <
          margEntropyK 1 σ ρ B + ∫ μ, expectedNegLogMass 1 σ ρ μ (B μ) ∂(priorMeasure 1 σ) ∧
        margEntropyK 1 σ ρ B + ∫ μ, expectedNegLogMass 1 σ ρ μ (B μ) ∂(priorMeasure 1 σ) <
          mutualInfo 1 σ ρ + 98 / 10)) :=
  ⟨theorem_4_part1, theorem_4_part2,
   fun _ hd _ _ hσ hρ =>
     ⟨fun μ₀ _ hB => theorem_4_part3_pointwise hd hσ hρ μ₀ hB,
      fun B _ hB => theorem_4_part3_prior hd hσ hρ B hB⟩,
   theorem_4_part4⟩

end GaussianAGRS

