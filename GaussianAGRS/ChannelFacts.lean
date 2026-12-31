/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GaussianAGRS.EntropyExcess

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transfer-Map Range, Forced Zero Shift, Runtime Divergence, Small-KL Asymptotics, Channel Facts

Proves:
1. the decreasing rearrangement is a bijection `(0, 1) → (0, r_μ^*)`, the transfer map sends
   `(0, r_{μ₁}^*)` into `(0, r_{μ₂}^*)`, and `ψ (r_{μ₁}^↓ u) = r_{μ₂}^↓ u` on `(0, 1)`;
2. in dimension one a shifted-CDF translate of a centered superlevel set that covers this set has
   shift `0`;
3. `log*` is unbounded, so the prior-averaged 1D runtime exceeds every bound once `I[X; μ]` is large;
4. `D_KL[Q₀ ‖ P] ~ (1/4) (1 - t²)² ~ (1 - t)²` and `S₂⁰ ~ √(2 / (π e)) (1 - t)` as `t ↑ 1`;
5. `r_μ^* > 1` is the maximum of `r_μ` over `ℝ^d`;
6. under the prior `μ ~ N(0, σ² I_d)` the output marginal of the channel is `P`, and the integrals and
   sums that define `D_KL[Q_μ ‖ P]`, the layer divergences and `I(K; μ)` converge;
7. `μ ↦ E[K | μ]` is continuous, `I(X_K; K | μ) ≤ H[K | μ]` and `I(K; μ) ≤ H[K]`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace GaussianAGRS

/-! ### Range and Composition Identity of the Transfer Map -/

/-- The rearrangement is a bijection `(0, 1) → (0, r_{μ₁}^*)`, and the transfer map is
`r_{μ₂}^↓ ∘ (r_{μ₁}^↓)⁻¹` with values in `(0, r_{μ₂}^*)`. -/
lemma transferMap_range_and_comp {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ₂ μ₁ : Fin d → ℝ) :
    BijOn (rearrangement d σ ρ μ₁) (Ioo 0 1) (Ioo 0 (densityPeak d σ ρ μ₁)) ∧
    MapsTo (transferMap d σ ρ μ₂ μ₁) (Ioo 0 (densityPeak d σ ρ μ₁))
      (Ioo 0 (densityPeak d σ ρ μ₂)) ∧
    ∀ u ∈ Ioo (0 : ℝ) 1,
      transferMap d σ ρ μ₂ μ₁ (rearrangement d σ ρ μ₁ u) = rearrangement d σ ρ μ₂ u := by
  have hsurj : ∀ x ∈ Ioo 0 (densityPeak d σ ρ μ₁), ∃ u ∈ Ioo (0 : ℝ) 1,
      rearrangement d σ ρ μ₁ u = x := fun x hx =>
    ⟨_, ballMass_mem_Ioo hd hσ hρ μ₁ (superlevelRadius_pos hσ hρ μ₁ hx.1 hx.2),
      rearrangement_ballMass_superlevel hd hσ hρ μ₁ hx.1 hx.2⟩
  refine ⟨⟨fun u hu => rearrangement_mem_Ioo hd hσ hρ μ₁ hu,
    (rearrangement_strictAntiOn hd hσ hρ μ₁).injOn, hsurj⟩, fun x hx => ?_,
    fun u hu => transferMap_rearrangement hd hσ hρ μ₂ μ₁ hu⟩
  obtain ⟨u, hu, rfl⟩ := hsurj x hx
  rw [transferMap_rearrangement hd hσ hρ μ₂ μ₁ hu]
  exact rearrangement_mem_Ioo hd hσ hρ μ₂ hu

/-! ### The Centered Shift Is Forced To Be Zero -/

/-- In dimension one, if the shifted-CDF translate by `c` of the centered superlevel set `H_j^0`
covers `H_j^0`, then `c = 0` and the translate is `H_j^0` itself. -/
lemma shiftedCDFSet_centered_forces_zero {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (j : ℕ) (c : ℝ)
    (hcov : superlevelSet 1 σ ρ 0 (refLevel 1 σ ρ j) ⊆
      shiftedCDFSet σ ρ c (superlevelSet 1 σ ρ 0 (refLevel 1 σ ρ j))) :
    c = 0 ∧ shiftedCDFSet σ ρ c (superlevelSet 1 σ ρ 0 (refLevel 1 σ ρ j)) =
      superlevelSet 1 σ ρ 0 (refLevel 1 σ ρ j) := by
  have hmono := proposalCDF1D_strictMono hσ hρ
  have hc : c = 0 := by
    cases j with
    | zero =>
      have huniv : superlevelSet 1 σ ρ 0 (refLevel 1 σ ρ 0) = Set.univ :=
        superlevelSet_zero 1 hσ hρ 0
      rw [huniv] at hcov
      have key : ∀ u ∈ Ioo (0 : ℝ) 1, u - c ∈ Ioo (0 : ℝ) 1 := fun u hu => by
        obtain ⟨x, hx⟩ := proposalCDF1D_surj_Ioo hσ hρ hu
        obtain ⟨y, _, hy⟩ := hcov (Set.mem_univ (fun _ : Fin 1 => x))
        have hy' : u = c + proposalCDF1D σ ρ (y 0) := by rw [← hx]; exact hy
        have := proposalCDF1D_mem_Ioo hσ hρ (y 0)
        rw [hy']; simpa using this
      rcases lt_trichotomy c 0 with h | h | h
      · have h1 := key (max (1 / 2) (1 + c / 2)) ⟨by positivity, max_lt (by norm_num) (by linarith)⟩
        linarith [h1.2, le_max_right (1 / 2 : ℝ) (1 + c / 2)]
      · exact h
      · have h1 := key (min (1 / 2) (c / 2)) ⟨lt_min (by norm_num) (by linarith),
          lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
        linarith [h1.1, min_le_right (1 / 2 : ℝ) (c / 2)]
    | succ k =>
      have href := refSeq_strict_mono (d := 1) le_rfl hσ hρ
      have hL0 : 0 < refLevel 1 σ ρ (k + 1) := by
        rw [refLevel_eq_agrsLevel_zero]
        exact ((theorem_1_part2 (d := 1) le_rfl hσ hρ).2 (k + 1) 0 0 (fun _ => 1)
          (Nat.succ_pos k) (by simp [normSq])).1
      have hLpk : refLevel 1 σ ρ (k + 1) < densityPeak 1 σ ρ 0 :=
        ((theorem_1_part2 (d := 1) le_rfl hσ hρ).1 k).2.1
      set r := proposalStd σ ρ * superlevelRadius 1 σ ρ 0 (refLevel 1 σ ρ (k + 1))
      have hr : 0 < r :=
        mul_pos (proposalStd_pos hσ hρ) (superlevelRadius_pos hσ hρ 0 hL0 hLpk)
      have hmem : ∀ x : Fin 1 → ℝ, x ∈ superlevelSet 1 σ ρ 0 (refLevel 1 σ ρ (k + 1)) ↔
          -r ≤ x 0 ∧ x 0 ≤ r := fun x => by
        rw [superlevelSet_eq_closedBallE hσ hρ 0 hL0 hLpk.le]
        simp only [closedBallE, Set.mem_ofPred_eq, normSq, Fin.sum_univ_one, Pi.sub_apply,
          modeCenter, Pi.zero_apply, mul_zero, sub_zero]
        exact ⟨fun h => abs_le.mp (abs_le_of_sq_le_sq h hr.le),
          fun h => sq_le_sq' h.1 h.2⟩
      obtain ⟨y, hy, hyr⟩ := hcov ((hmem fun _ => r).mpr ⟨by linarith, le_rfl⟩)
      obtain ⟨z, hz, hzr⟩ := hcov ((hmem fun _ => -r).mpr ⟨le_rfl, by linarith⟩)
      have h1 := hmono.monotone ((hmem y).mp hy).2
      have h2 := hmono.monotone ((hmem z).mp hz).1
      dsimp only at hyr hzr
      linarith
  refine ⟨hc, ?_⟩
  subst hc
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    rw [zero_add] at hxy
    have h0 : x 0 = y 0 := hmono.injective hxy
    have : x = y := funext fun i => by rw [Subsingleton.elim i 0]; exact h0
    rwa [this]
  · exact fun hx => ⟨x, hx, (zero_add _).symm⟩

/-! ### Divergence of the Prior-Averaged Runtime -/

/-- `log*` takes arbitrarily large values. -/
lemma exists_le_logStar (n : ℕ) : ∃ x : ℝ, 0 < x ∧ n ≤ logStar x := by
  induction n with
  | zero => exact ⟨1, one_pos, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨x, hx, hn⟩ := ih
    refine ⟨Real.exp x, Real.exp_pos x, ?_⟩
    rw [logStar_eq_succ_log (Real.one_lt_exp_iff.mpr hx), Real.log_exp]
    omega

/-- The prior-averaged 1D runtime exceeds every bound `M` once `I[X; μ]` is large enough,
uniformly in the scales and in the measurable covering equal-mass family. -/
lemma averaged_runtime_diverges (M : ℝ) : ∃ I₀ : ℝ, ∀ (σ ρ : ℝ), 0 < σ → 0 < ρ →
    ∀ B : (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ),
      IsBorelFamily 1 B → (∀ μ, IsCoveringEqualMass 1 σ ρ μ (B μ)) →
      I₀ ≤ mutualInfo 1 σ ρ →
      M < ∫ μ, expectedRuntime 1 σ ρ μ (B μ) ∂(priorMeasure 1 σ) := by
  obtain ⟨x, hx, hn⟩ := exists_le_logStar ⌈M + 16⌉₊
  refine ⟨x, fun σ ρ hσ hρ B _ hB hI => ?_⟩
  have h1 := (theorem_3_part3 hσ hρ B hB).2.1
  have h2 : logStar x ≤ logStar (Real.exp (mutualInfo 1 σ ρ)) :=
    logStar_mono hx (by linarith [Real.add_one_le_exp (mutualInfo 1 σ ρ)])
  have h3 : ((⌈M + 16⌉₊ : ℕ) : ℝ) ≤ (logStar (Real.exp (mutualInfo 1 σ ρ)) : ℝ) :=
    Nat.cast_le.mpr (hn.trans h2)
  linarith [Nat.le_ceil (M + 16)]

/-! ### Small-KL Asymptotics as `t ↑ 1` -/

/-- As `t ↑ 1`, uniformly over all scales with noise ratio `t`:
`D_KL[Q₀ ‖ P] ~ (1/4) (1 - t²)²`, `D_KL[Q₀ ‖ P] ~ (1 - t)²` and `S₂⁰ ~ √(2 / (π e)) (1 - t)`. -/
lemma smallKL_asymptotics (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ σ ρ : ℝ, 0 < σ → 0 < ρ → 1 - δ < noiseRatio σ ρ →
      |klGauss 1 σ ρ 0 / ((1 / 4) * (1 - noiseRatio σ ρ ^ 2) ^ 2) - 1| < ε ∧
      |klGauss 1 σ ρ 0 / (1 - noiseRatio σ ρ) ^ 2 - 1| < ε ∧
      |agrsSurvival 1 σ ρ 0 2 / (1 - noiseRatio σ ρ) -
        Real.sqrt (2 / (Real.pi * Real.exp 1))| < ε := by
  have hquart : Tendsto (fun t : ℝ => klGauss 1 (Real.sqrt (1 - t ^ 2)) t 0 /
      ((1 / 4) * (1 - t ^ 2) ^ 2)) (nhdsWithin 1 (Iio 1)) (nhds 1) := by
    have hg : Tendsto (fun t : ℝ => 4 / (1 + t) ^ 2) (nhdsWithin 1 (Iio 1)) (nhds 1) := by
      have h : Tendsto (fun t : ℝ => 4 / (1 + t) ^ 2) (𝓝 (1 : ℝ)) (𝓝 (4 / (1 + (1 : ℝ)) ^ 2)) :=
        tendsto_const_nhds.div ((tendsto_const_nhds.add tendsto_id).pow 2) (by norm_num)
      norm_num at h
      exact h.mono_left nhdsWithin_le_nhds
    have hmul := klGauss_zero_div_sq_tendsto.mul hg
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    have hev : ∀ᶠ t : ℝ in nhdsWithin 1 (Iio 1), t ∈ Ioo (0 : ℝ) 1 :=
      Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds one_pos)) self_mem_nhdsWithin
    filter_upwards [hev] with t ht
    have h1 : 1 - t ≠ 0 := by linarith [ht.2]
    have h2 : 1 + t ≠ 0 := by linarith [ht.1]
    rw [show (1 - t ^ 2 : ℝ) = (1 - t) * (1 + t) by ring]
    field_simp
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hquart ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp klGauss_zero_div_sq_tendsto ε hε
  obtain ⟨δ₃, hδ₃, h₃⟩ := Metric.tendsto_nhdsWithin_nhds.mp agrsSurvival_two_div_tendsto ε hε
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun σ ρ hσ hρ ht_gt => ?_⟩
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
  have hdt : dist t 1 < min δ₁ (min δ₂ δ₃) := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith
  have hd₁ := lt_of_lt_of_le hdt (min_le_left _ _)
  have hd₂ := lt_of_lt_of_le hdt ((min_le_right _ _).trans (min_le_left _ _))
  have hd₃ := lt_of_lt_of_le hdt ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨by simpa [Real.dist_eq] using h₁ ht1 hd₁, by simpa [Real.dist_eq] using h₂ ht1 hd₂,
    by simpa [Real.dist_eq] using h₃ ht1 hd₃⟩

/-! ### Peak of the Density Ratio -/

/-- The peak density ratio satisfies `r_μ^* > 1`. -/
lemma one_lt_densityPeak {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) : 1 < densityPeak d σ ρ μ := by
  have hlam : 0 < snrRatio σ ρ := div_pos (pow_pos hσ 2) (pow_pos hρ 2)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : 1 < (1 + snrRatio σ ρ) ^ ((d : ℝ) / 2) :=
    Real.one_lt_rpow (by linarith) (by positivity)
  have h2 : 1 ≤ Real.exp (normSq μ / (2 * σ ^ 2)) :=
    Real.one_le_exp (div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (μ i)) (by positivity))
  unfold densityPeak
  exact one_lt_mul_of_lt_of_le h1 h2

/-- `r_μ^*` is the maximum of `r_μ` over `ℝ^d`, attained at the mode center `ν`. -/
lemma isGreatest_densityPeak {d : ℕ} {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (μ : Fin d → ℝ) :
    IsGreatest (Set.range (densityRatio σ ρ μ)) (densityPeak d σ ρ μ) :=
  ⟨⟨modeCenter σ ρ μ, (densityRatio_eq_peak_iff hσ hρ μ _).2 rfl⟩,
    fun _ ⟨x, hx⟩ => hx ▸ densityRatio_le_densityPeak hσ hρ μ x⟩

/-! ### Output Marginal of the Gaussian Channel -/

/-- `Q_μ` is the translate by `μ` of the centered law `Q₀`. -/
lemma targetMeasure_eq_map_add (d : ℕ) (μ : Fin d → ℝ) (ρ : ℝ) :
    targetMeasure d μ ρ = (targetMeasure d 0 ρ).map (fun z => μ + z) := by
  rw [targetMeasure_eq_pi d μ ρ]
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  have hpre : (fun z : Fin d → ℝ => μ + z) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => (fun z : ℝ => μ i + z) ⁻¹' s i := by
    ext z; simp
  rw [hpre, targetMeasure_eq_pi, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Measure.map_apply (by fun_prop) (hs i), gaussianReal_map_const_add, Pi.zero_apply, zero_add]

/-- If `μ ~ N(0, σ² I_d)` and `Z ~ N(0, ρ² I_d)` are independent, then `μ + Z ~ P`. -/
lemma prior_prod_target_map_add (d : ℕ) (σ ρ : ℝ) :
    ((priorMeasure d σ).prod (targetMeasure d 0 ρ)).map (fun p => p.1 + p.2) =
      proposalMeasure d σ ρ := by
  rw [proposalMeasure_eq_pi]
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hmp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)
    (fun _ => gaussianReal 0 (priorVar σ)) (fun _ => gaussianReal 0 (targetVar ρ))
  have hprod : (priorMeasure d σ).prod (targetMeasure d 0 ρ) =
      (Measure.pi fun _ : Fin d => gaussianReal 0 (priorVar σ)).prod
        (Measure.pi fun _ : Fin d => gaussianReal 0 (targetVar ρ)) := by
    rw [priorMeasure_eq_pi, targetMeasure_eq_pi]; rfl
  have hadd : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.1 + p.2) := by fun_prop
  rw [Measure.map_apply hadd (MeasurableSet.univ_pi hs), hprod, ← hmp.map_eq,
    Measure.map_apply hmp.measurable (hadd (MeasurableSet.univ_pi hs))]
  have hpre : (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)) ⁻¹'
      ((fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.1 + p.2) ⁻¹' Set.univ.pi s) =
      Set.univ.pi fun i => (fun q : ℝ × ℝ => q.1 + q.2) ⁻¹' s i := by
    ext z
    simp [MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Measure.map_apply (by fun_prop) (hs i)]
  have hconv := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := priorVar σ)
    (v₂ := targetVar ρ)
  have hvar : priorVar σ + targetVar ρ = proposalVar σ ρ := rfl
  rw [Measure.conv, zero_add, hvar] at hconv
  rw [hconv]

/-- Under the prior `μ ~ N(0, σ² I_d)` the marginal law of `X | μ ~ Q_μ` is the proposal `P`. -/
lemma lintegral_targetMeasure_prior (d : ℕ) (σ ρ : ℝ) {A : Set (Fin d → ℝ)}
    (hA : MeasurableSet A) :
    ∫⁻ μ, targetMeasure d μ ρ A ∂(priorMeasure d σ) = proposalMeasure d σ ρ A := by
  have hadd : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.1 + p.2) := by fun_prop
  rw [← prior_prod_target_map_add d σ ρ, Measure.map_apply hadd hA, Measure.prod_apply (hadd hA)]
  refine lintegral_congr fun μ => ?_
  rw [targetMeasure_eq_map_add d μ ρ, Measure.map_apply (by fun_prop) hA]
  rfl

/-! ### Convergence of the Defining Integrals and Sums -/

/-- For the layer `k = j + 1` with probability `p_k`, the density of `Q_{μ₀, k}` with respect to `Q_{μ₀}`
is at most `1 / p_k` almost surely under `Q_{μ₀, k}`. -/
lemma condOutputLaw_rnDeriv_le {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ)
    (hρ : 0 < ρ) (μ₀ : Fin d → ℝ) {B : ℕ → Set (Fin d → ℝ)}
    (hB : IsCoveringEqualMass d σ ρ μ₀ B) (j : ℕ) :
    ∀ᵐ x ∂(condOutputLaw d σ ρ μ₀ B (j + 1)),
      ((condOutputLaw d σ ρ μ₀ B (j + 1)).rnDeriv (targetMeasure d μ₀ ρ) x).toReal ≤
        1 / pmfK d σ ρ μ₀ B (j + 1) := by
  set p := pmfK d σ ρ μ₀ B (j + 1)
  have hp : 0 < p := pmfK_pos hd hσ hρ μ₀ hB j
  let h : (Fin d → ℝ) → ℝ := fun x => alphaDensity d σ ρ μ₀ j x / (p * densityRatio σ ρ μ₀ x)
  have hwd : condOutputLaw d σ ρ μ₀ B (j + 1) =
      (targetMeasure d μ₀ ρ).withDensity (fun x => ENNReal.ofReal (h x)) :=
    (condOutputLaw_eq_withDensity hd hσ hρ μ₀ hB j).2
  have hmeas : Measurable h := (measurable_alphaDensity hd hσ hρ μ₀ j).div
    (measurable_const.mul (densityRatio_measurable σ ρ μ₀))
  have hac : condOutputLaw d σ ρ μ₀ B (j + 1) ≪ targetMeasure d μ₀ ρ := by
    rw [hwd]; exact withDensity_absolutelyContinuous _ _
  have hrn : (condOutputLaw d σ ρ μ₀ B (j + 1)).rnDeriv (targetMeasure d μ₀ ρ)
      =ᵐ[condOutputLaw d σ ρ μ₀ B (j + 1)] fun x => ENNReal.ofReal (h x) := by
    refine hac.ae_eq ?_
    rw [hwd]
    exact Measure.rnDeriv_withDensity (targetMeasure d μ₀ ρ) hmeas.ennreal_ofReal
  refine hrn.mono fun x hx => ?_
  have hr := densityRatio_pos hσ hρ μ₀ x
  have hα : alphaDensity d σ ρ μ₀ j x ≤ densityRatio σ ρ μ₀ x := by
    unfold alphaDensity
    by_cases h1 : agrsLevel d σ ρ μ₀ j ≤ densityRatio σ ρ μ₀ x
    · simp only [h1, ↓reduceIte]
      exact le_trans (min_le_left _ _) (by linarith [agrsLevel_nonneg hd hσ hρ μ₀ j])
    · simp only [h1, ↓reduceIte]; exact hr.le
  rw [hx, ENNReal.toReal_ofReal (div_nonneg (alphaDensity_nonneg hd hσ hρ μ₀ j x)
    (mul_nonneg hp.le hr.le)), div_le_div_iff₀ (mul_pos hp hr) hp]
  nlinarith

/-- Each conditional output law `Q_{μ₀, k}` is absolutely continuous with respect to `Q_{μ₀}`, and
the integral that defines `D_KL[Q_{μ₀, k} ‖ Q_{μ₀}]` converges. -/
lemma condOutputLaw_ac_and_integrable_log {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ)
    (hρ : 0 < ρ) (μ₀ : Fin d → ℝ) {B : ℕ → Set (Fin d → ℝ)}
    (hB : IsCoveringEqualMass d σ ρ μ₀ B) (j : ℕ) :
    condOutputLaw d σ ρ μ₀ B (j + 1) ≪ targetMeasure d μ₀ ρ ∧
    Integrable
      (fun x => Real.log (((condOutputLaw d σ ρ μ₀ B (j + 1)).rnDeriv
        (targetMeasure d μ₀ ρ) x).toReal))
      (condOutputLaw d σ ρ μ₀ B (j + 1)) := by
  set p := pmfK d σ ρ μ₀ B (j + 1)
  have hp : 0 < p := pmfK_pos hd hσ hρ μ₀ hB j
  let h : (Fin d → ℝ) → ℝ := fun x => alphaDensity d σ ρ μ₀ j x / (p * densityRatio σ ρ μ₀ x)
  have hwd : condOutputLaw d σ ρ μ₀ B (j + 1) =
      (targetMeasure d μ₀ ρ).withDensity (fun x => ENNReal.ofReal (h x)) :=
    (condOutputLaw_eq_withDensity hd hσ hρ μ₀ hB j).2
  have hmeas : Measurable h := (measurable_alphaDensity hd hσ hρ μ₀ j).div
    (measurable_const.mul (densityRatio_measurable σ ρ μ₀))
  have hnn : ∀ x, 0 ≤ h x := fun x =>
    div_nonneg (alphaDensity_nonneg hd hσ hρ μ₀ j x)
      (mul_nonneg hp.le (densityRatio_pos hσ hρ μ₀ x).le)
  have hle : ∀ x, h x ≤ 1 / p := fun x => by
    have hr := densityRatio_pos hσ hρ μ₀ x
    have hα : alphaDensity d σ ρ μ₀ j x ≤ densityRatio σ ρ μ₀ x := by
      unfold alphaDensity
      by_cases h1 : agrsLevel d σ ρ μ₀ j ≤ densityRatio σ ρ μ₀ x
      · simp only [h1, ↓reduceIte]
        exact le_trans (min_le_left _ _) (by linarith [agrsLevel_nonneg hd hσ hρ μ₀ j])
      · simp only [h1, ↓reduceIte]; exact hr.le
    dsimp only [h]
    rw [div_le_div_iff₀ (mul_pos hp hr) hp]
    nlinarith
  have hac : condOutputLaw d σ ρ μ₀ B (j + 1) ≪ targetMeasure d μ₀ ρ := by
    rw [hwd]; exact withDensity_absolutelyContinuous _ _
  have hrn : (condOutputLaw d σ ρ μ₀ B (j + 1)).rnDeriv (targetMeasure d μ₀ ρ)
      =ᵐ[condOutputLaw d σ ρ μ₀ B (j + 1)] fun x => ENNReal.ofReal (h x) := by
    refine hac.ae_eq ?_
    rw [hwd]
    exact Measure.rnDeriv_withDensity (targetMeasure d μ₀ ρ) hmeas.ennreal_ofReal
  refine ⟨hac, ?_⟩
  have hlog : Integrable (fun x => Real.log (h x)) (condOutputLaw d σ ρ μ₀ B (j + 1)) := by
    rw [hwd, integrable_withDensity_iff hmeas.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine (integrable_const (Real.exp (-1) + (1 / p) * |Real.log (1 / p)|)).mono'
      ((Real.measurable_log.comp hmeas).mul
        hmeas.ennreal_ofReal.ennreal_toReal).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [ENNReal.toReal_ofReal (hnn x), mul_comm, Real.norm_eq_abs]
    have hc : 0 ≤ (1 / p) * |Real.log (1 / p)| := by positivity
    rcases (hnn x).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, abs_zero]; positivity
    · by_cases h1 : h x ≤ 1
      · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le h1))]
        linarith [mul_log_ge_neg_exp_neg_one hpos]
      · have hlogpos : 0 < Real.log (h x) := Real.log_pos (not_le.mp h1)
        rw [abs_of_pos (mul_pos hpos hlogpos)]
        have := mul_le_mul (hle x)
          ((Real.log_le_log hpos (hle x)).trans (le_abs_self _)) hlogpos.le (by positivity)
        linarith [Real.exp_pos (-1)]
  refine hlog.congr (hrn.mono fun x hx => ?_)
  dsimp only
  rw [hx, ENNReal.toReal_ofReal (hnn x)]

/-- Every layer probability is prior-integrable, and for almost every mean `μ` the series that
defines the integrand of `I(K; μ)` converges. -/
lemma mutualInfoKMu_series_summable {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (B : (Fin d → ℝ) → ℕ → Set (Fin d → ℝ)) (hB : ∀ μ, IsCoveringEqualMass d σ ρ μ (B μ)) :
    (∀ j : ℕ, Integrable (fun μ => pmfK d σ ρ μ (B μ) (j + 1)) (priorMeasure d σ)) ∧
    ∀ᵐ μ ∂(priorMeasure d σ), Summable (fun j : ℕ =>
      let p := pmfK d σ ρ μ (B μ) (j + 1)
      let q := margPmfK d σ ρ B (j + 1)
      if p ≤ 0 ∨ q ≤ 0 then 0 else p * Real.log (p / q)) := by
  have hm := margPmfK_props hd hσ hρ B hB
  have hpos : ∀ μ j, 0 < pmfK d σ ρ μ (B μ) (j + 1) := fun μ j => pmfK_pos hd hσ hρ μ (hB μ) j
  have hint : ∀ j : ℕ, Integrable (fun μ => pmfK d σ ρ μ (B μ) (j + 1)) (priorMeasure d σ) := by
    intro j
    refine (integrable_const (1 : ℝ)).mono' (hm.1 j).aestronglyMeasurable (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos μ j).le]
    linarith [pmfK_eq_sub_survival hd hσ hρ μ (hB μ) j, agrsSurvival_le_one hd hσ hρ μ j,
      agrsSurvival_pos hd hσ hρ μ (j + 1)]
  refine ⟨hint, ?_⟩
  have hq1 : ∀ j, margPmfK d σ ρ B (j + 1) ≤ 1 := fun j =>
    le_hasSum hm.2.2 j fun i _ => (hm.2.1 i).le
  have hlogq : ∀ j, 0 ≤ -Real.log (margPmfK d σ ρ B (j + 1)) := fun j =>
    neg_nonneg.mpr (Real.log_nonpos (hm.2.1 j).le (hq1 j))
  have hsummq : Summable (fun j : ℕ =>
      -Real.log (margPmfK d σ ρ B (j + 1)) * margPmfK d σ ρ B (j + 1)) := by
    refine (theorem_4_part3_prior hd hσ hρ B hB).1.congr fun j => ?_
    simp only [not_le.mpr (hm.2.1 j), ↓reduceIte]
    ring
  have hnnT : ∀ j μ, 0 ≤ -Real.log (margPmfK d σ ρ B (j + 1)) * pmfK d σ ρ μ (B μ) (j + 1) :=
    fun j μ => mul_nonneg (hlogq j) (hpos μ j).le
  have hmeasT : ∀ j, Measurable (fun μ => ENNReal.ofReal
      (-Real.log (margPmfK d σ ρ B (j + 1)) * pmfK d σ ρ μ (B μ) (j + 1))) := fun j =>
    ((hm.1 j).measurable.const_mul _).ennreal_ofReal
  have hfin : ∫⁻ μ, (∑' j : ℕ, ENNReal.ofReal
      (-Real.log (margPmfK d σ ρ B (j + 1)) * pmfK d σ ρ μ (B μ) (j + 1))) ∂(priorMeasure d σ)
        ≠ ∞ := by
    rw [lintegral_tsum fun j => (hmeasT j).aemeasurable]
    have heq : ∀ j : ℕ, ∫⁻ μ, ENNReal.ofReal
        (-Real.log (margPmfK d σ ρ B (j + 1)) * pmfK d σ ρ μ (B μ) (j + 1)) ∂(priorMeasure d σ) =
        ENNReal.ofReal (-Real.log (margPmfK d σ ρ B (j + 1)) * margPmfK d σ ρ B (j + 1)) := by
      intro j
      rw [← ofReal_integral_eq_lintegral_ofReal ((hint j).const_mul _) (ae_of_all _ (hnnT j)),
        integral_const_mul]
      rfl
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (hlogq j) (hm.2.1 j).le) hsummq]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum hmeasT) hfin] with μ hμ
  have hT : Summable (fun j : ℕ =>
      -Real.log (margPmfK d σ ρ B (j + 1)) * pmfK d σ ρ μ (B μ) (j + 1)) :=
    (ENNReal.summable_toReal hμ.ne).congr fun j => ENNReal.toReal_ofReal (hnnT j μ)
  have hH := (theorem_4_part3_pointwise hd hσ hρ μ (hB μ)).2.2.1
  refine (hT.sub hH).congr fun j => ?_
  simp only [not_le.mpr (hpos μ j), not_le.mpr (hm.2.1 j), or_self, ↓reduceIte]
  rw [Real.log_div (hpos μ j).ne' (hm.2.1 j).ne']
  ring

/-! ### Continuity of the Runtime and Upper Bounds on the Two Mutual Informations -/

/-- The expected runtime `μ ↦ E[K | μ]` is continuous on `ℝ^d`, whichever covering equal-mass bounds
are chosen at each mean. -/
lemma continuous_expectedRuntime {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (B : (Fin d → ℝ) → ℕ → Set (Fin d → ℝ)) (hB : ∀ μ, IsCoveringEqualMass d σ ρ μ (B μ)) :
    Continuous (fun μ => expectedRuntime d σ ρ μ (B μ)) := by
  have heq : (fun μ => expectedRuntime d σ ρ μ (B μ)) =
      fun μ => ∑' j : ℕ, agrsSurvival d σ ρ μ (j + 1) := by
    ext μ; exact (expectedRuntime_eq_tsum_survival hd hσ hρ μ (hB μ)).2
  rw [heq]
  have hpeak : Continuous (fun μ : Fin d → ℝ => densityPeak d σ ρ μ) := by
    unfold densityPeak normSq
    fun_prop
  -- `S_{j+1}^μ ≤ r_μ^* w_j`
  have hle : ∀ (μ : Fin d → ℝ) (j : ℕ),
      agrsSurvival d σ ρ μ (j + 1) ≤ densityPeak d σ ρ μ * refMass d σ ρ j := by
    intro μ j
    have hlc := layerCake_superlevel hd hσ hρ μ (agrsLevel_nonneg hd hσ hρ μ j)
      (agrsLevel_lt_peak hd hσ hρ μ j)
    have hu : (proposalMeasure d σ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ j))).toReal ≤
        refMass d σ ρ j := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · have h1 : refMass d σ ρ 0 = 1 := refMass_zero d hσ hρ
        rw [h1]
        exact hlc.1.2
      · have hlt : normSq μ < normSq (fun i : Fin d => |μ i| + 1) := by
          unfold normSq
          refine Finset.sum_lt_sum (fun i _ => by nlinarith [sq_abs (μ i), abs_nonneg (μ i)])
            ⟨⟨0, hd⟩, Finset.mem_univ _, by
              nlinarith [sq_abs (μ ⟨0, hd⟩), abs_nonneg (μ ⟨0, hd⟩)]⟩
        exact ((theorem_1_part2 hd hσ hρ).2 j μ μ (fun i => |μ i| + 1) hj hlt).2.2.2.2.2
    have hQ : (targetMeasure d μ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ j))).toReal ≤
        densityPeak d σ ρ μ *
          (proposalMeasure d σ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ j))).toReal := by
      rw [hlc.2.1]
      have h := setIntegral_mono_on
        ((integrableOn_rearrangement hd hσ hρ μ).mono_set (Ioo_subset_Ioo_right hlc.1.2))
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
        measurableSet_Ioo fun s hs =>
          (rearrangement_mem_Ioo hd hσ hρ μ ⟨hs.1, lt_of_lt_of_le hs.2 hlc.1.2⟩).2.le
      rwa [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hlc.1.1.le, smul_eq_mul, mul_comm] at h
    have hS : agrsSurvival d σ ρ μ (j + 1) ≤
        (targetMeasure d μ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ j))).toReal := by
      unfold agrsSurvival survivalAt
      linarith [mul_nonneg (agrsLevel_nonneg hd hσ hρ μ j) (ENNReal.toReal_nonneg
        (a := proposalMeasure d σ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ j))))]
    exact hS.trans (hQ.trans (mul_le_mul_of_nonneg_left hu (densityPeak_pos d hσ hρ μ).le))
  have hw0 : ∀ j, 0 < refMass d σ ρ j := fun j => (refSeq_strict_mono hd hσ hρ j).2.2.2.1
  have hwsum : Summable (fun j : ℕ => refMass d σ ρ j) := by
    refine (summable_nat_add_iff 1).1 (Summable.of_nonneg_of_le (fun j => (hw0 (j + 1)).le)
      (fun j => ((refMass_exp_bound hd hσ hρ j).1.trans (refMass_exp_bound hd hσ hρ j).2).le) ?_)
    refine Summable.mul_left _ ?_
    have hg : Real.exp (-gammaRate d) < 1 := by
      rw [Real.exp_lt_one_iff]; linarith [gammaRate_pos hd]
    refine (summable_geometric_of_lt_one (Real.exp_pos _).le hg).congr fun j => ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  refine continuous_iff_continuousAt.mpr fun μ₀ => ?_
  have hU : {μ : Fin d → ℝ | densityPeak d σ ρ μ < densityPeak d σ ρ μ₀ + 1} ∈ 𝓝 μ₀ :=
    (isOpen_lt hpeak continuous_const).mem_nhds (by simp)
  refine ContinuousOn.continuousAt (continuousOn_tsum
    (fun j => ((continuous_agrsLevel_and_survival hd hσ hρ j).2).continuousOn)
    (hwsum.mul_left (densityPeak d σ ρ μ₀ + 1)) fun j μ hμ => ?_) hU
  rw [Real.norm_eq_abs, abs_of_pos (agrsSurvival_pos hd hσ hρ μ j)]
  exact (hle μ j).trans (mul_le_mul_of_nonneg_right (le_of_lt hμ) (hw0 j).le)

/-- At each fixed mean, `I(X_K; K | μ) ≤ H[K | μ]`. -/
lemma condMutualInfoXK_le_condEntropyK {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ₀ : Fin d → ℝ) {B : ℕ → Set (Fin d → ℝ)} (hB : IsCoveringEqualMass d σ ρ μ₀ B) :
    condMutualInfoXK d σ ρ μ₀ B ≤ condEntropyK d σ ρ μ₀ B := by
  have hpt := theorem_4_part3_pointwise hd hσ hρ μ₀ hB
  have hprob : IsProbabilityMeasure (agrsLaw d σ ρ B) := agrsLaw_isProb hd hσ hρ μ₀ hB
  unfold condMutualInfoXK condEntropyK
  refine hpt.2.2.2.2.1.tsum_le_tsum (fun j => ?_) hpt.2.2.1
  have hp : 0 < pmfK d σ ρ μ₀ B (j + 1) := pmfK_pos hd hσ hρ μ₀ hB j
  have hp1 : pmfK d σ ρ μ₀ B (j + 1) ≤ 1 := by
    linarith [pmfK_eq_sub_survival hd hσ hρ μ₀ hB j, agrsSurvival_le_one hd hσ hρ μ₀ j,
      agrsSurvival_pos hd hσ hρ μ₀ (j + 1)]
  have hmass : condOutputLaw d σ ρ μ₀ B (j + 1) Set.univ ≤ 1 := by
    unfold condOutputLaw
    rw [Measure.map_apply (measurable_outputX μ₀ B) MeasurableSet.univ]
    exact (measure_mono (Set.subset_univ _)).trans prob_le_one
  have hfin : IsFiniteMeasure (condOutputLaw d σ ρ μ₀ B (j + 1)) :=
    ⟨hmass.trans_lt ENNReal.one_lt_top⟩
  have hint := (condOutputLaw_ac_and_integrable_log hd hσ hρ μ₀ hB j).2
  have hbound := condOutputLaw_rnDeriv_le hd hσ hρ μ₀ hB j
  have hlog0 : 0 ≤ -Real.log (pmfK d σ ρ μ₀ B (j + 1)) :=
    neg_nonneg.mpr (Real.log_nonpos hp.le hp1)
  have hkl : klMeasures (condOutputLaw d σ ρ μ₀ B (j + 1)) (targetMeasure d μ₀ ρ) ≤
      -Real.log (pmfK d σ ρ μ₀ B (j + 1)) := by
    unfold klMeasures
    refine (integral_mono_ae hint (integrable_const (-Real.log (pmfK d σ ρ μ₀ B (j + 1))))
      (hbound.mono fun x hx => ?_)).trans ?_
    · dsimp only
      rcases (ENNReal.toReal_nonneg (a := (condOutputLaw d σ ρ μ₀ B (j + 1)).rnDeriv
        (targetMeasure d μ₀ ρ) x)).eq_or_lt with h0 | hpos
      · rw [← h0, Real.log_zero]; exact hlog0
      · rw [← Real.log_inv, ← one_div]; exact Real.log_le_log hpos hx
    · rw [integral_const, smul_eq_mul]
      exact mul_le_of_le_one_left hlog0 (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hmass))
  dsimp only
  simp only [not_le.mpr hp, ↓reduceIte]
  linarith [mul_le_mul_of_nonneg_left hkl hp.le]

/-- Under the Gaussian prior, `I(K; μ) ≤ H[K]`. -/
lemma mutualInfoKMu_le_margEntropyK {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (B : (Fin d → ℝ) → ℕ → Set (Fin d → ℝ)) (hB : ∀ μ, IsCoveringEqualMass d σ ρ μ (B μ)) :
    mutualInfoKMu d σ ρ B ≤ margEntropyK d σ ρ B := by
  have h := theorem_4_part3_prior hd hσ hρ B hB
  have hpt := fun μ => theorem_4_part3_pointwise hd hσ hρ μ (hB μ)
  have hint : Integrable (fun μ => condEntropyK d σ ρ μ (B μ)) (priorMeasure d σ) := by
    refine ((((h.2.2.2.1.add h.2.2.2.2.1).add h.2.2.2.2.2.1).add
      (integral_klGauss_prior hd hσ hρ).1).sub h.2.1).congr (ae_of_all _ fun μ => ?_)
    have := (hpt μ).2.2.2.2.2.2.2.2.2.2
    simp only [Pi.add_apply, Pi.sub_apply]
    linarith
  rw [(mutualInfoKMu_eq_sub hd hσ hρ B hB h.1 hint).2.2]
  refine sub_le_self _ (integral_nonneg fun μ => ?_)
  exact (hpt μ).2.2.2.2.2.2.2.1.trans (condMutualInfoXK_le_condEntropyK hd hσ hρ μ (hB μ))

end GaussianAGRS
