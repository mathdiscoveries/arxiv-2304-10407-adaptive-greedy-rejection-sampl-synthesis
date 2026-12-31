/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ENat.Lattice
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

/-!
# Core Definitions for `GaussianAGRS`

Byte-identical to the definition block of `Challenge.lean`.
-/

@[expose] public section

open scoped BigOperators Topology

namespace GaussianAGRS

/-- Squared Euclidean norm `‖x‖² = ∑ i, (x i)²` on `Fin d → ℝ`. -/
def normSq {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (x i) ^ 2

/-- Proposal standard deviation `s_P = √(σ² + ρ²)`. -/
noncomputable def proposalStd (σ ρ : ℝ) : ℝ :=
  Real.sqrt (σ ^ 2 + ρ ^ 2)

/-- Signal-to-noise variance ratio `λ = σ² / ρ²`. -/
noncomputable def snrRatio (σ ρ : ℝ) : ℝ :=
  σ ^ 2 / ρ ^ 2

/-- Noise scale ratio `t = ρ / √(σ² + ρ²)`, which lies in `(0, 1)` for `σ, ρ > 0`. -/
noncomputable def noiseRatio (σ ρ : ℝ) : ℝ :=
  ρ / proposalStd σ ρ

/-- Isotropic `d`-dimensional Gaussian proposal `P = N(0, (σ² + ρ²) I_d)`. -/
noncomputable def proposalMeasure (d : ℕ) (σ ρ : ℝ) :
    MeasureTheory.Measure (Fin d → ℝ) :=
  MeasureTheory.Measure.pi fun _ : Fin d =>
    ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2 + ρ ^ 2, add_nonneg (sq_nonneg σ) (sq_nonneg ρ)⟩

/-- Isotropic `d`-dimensional Gaussian target `Q_μ = N(μ, ρ² I_d)`. -/
noncomputable def targetMeasure (d : ℕ) (μ : Fin d → ℝ) (ρ : ℝ) :
    MeasureTheory.Measure (Fin d → ℝ) :=
  MeasureTheory.Measure.pi fun i : Fin d =>
    ProbabilityTheory.gaussianReal (μ i) ⟨ρ ^ 2, sq_nonneg ρ⟩

/-- Isotropic `d`-dimensional Gaussian prior `π = N(0, σ² I_d)` on the target mean `μ`. -/
noncomputable def priorMeasure (d : ℕ) (σ : ℝ) :
    MeasureTheory.Measure (Fin d → ℝ) :=
  MeasureTheory.Measure.pi fun _ : Fin d =>
    ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩

/-- Density-ratio mode center `ν = ((σ² + ρ²) / σ²) μ`. -/
noncomputable def modeCenter {d : ℕ} (σ ρ : ℝ) (μ : Fin d → ℝ) : Fin d → ℝ :=
  fun i => ((σ ^ 2 + ρ ^ 2) / σ ^ 2) * μ i

/-- Peak density ratio `r_μ^* = (1 + σ² / ρ²)^{d/2} exp(‖μ‖² / (2 σ²))`. -/
noncomputable def densityPeak (d : ℕ) (σ ρ : ℝ) (μ : Fin d → ℝ) : ℝ :=
  (1 + snrRatio σ ρ) ^ ((d : ℝ) / 2) * Real.exp (normSq μ / (2 * σ ^ 2))

/-- Radon–Nikodym density ratio `r_μ(x) = dQ_μ / dP (x)`. -/
noncomputable def densityRatio {d : ℕ} (σ ρ : ℝ) (μ : Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  densityPeak d σ ρ μ *
    Real.exp (-normSq (x - modeCenter σ ρ μ) / (2 * (ρ ^ 2 * (σ ^ 2 + ρ ^ 2) / σ ^ 2)))

/-- Kullback–Leibler divergence `D_KL[Q_μ ‖ P] = ∫ ln r_μ(x) dQ_μ(x)` in nats. -/
noncomputable def klGauss (d : ℕ) (σ ρ : ℝ) (μ : Fin d → ℝ) : ℝ :=
  ∫ x, Real.log (densityRatio σ ρ μ x) ∂(targetMeasure d μ ρ)

/-- Gaussian channel mutual information `I_d = I[X; μ] = (d / 2) ln(1 + σ² / ρ²)` in nats. -/
noncomputable def mutualInfo (d : ℕ) (σ ρ : ℝ) : ℝ :=
  ((d : ℝ) / 2) * Real.log (1 + snrRatio σ ρ)

/-- Closed Euclidean ball `B(c, R) = {x ∈ ℝ^d : ‖x - c‖² ≤ R²}` (for `R ≥ 0`). -/
def closedBallE {d : ℕ} (c : Fin d → ℝ) (R : ℝ) : Set (Fin d → ℝ) :=
  { x | normSq (x - c) ≤ R ^ 2 }

/-- Proposal probability mass `u_μ(R) = P(B(ν, s_P R))` of the mode-centered ball. -/
noncomputable def ballMass (d : ℕ) (σ ρ : ℝ) (μ : Fin d → ℝ) (R : ℝ) : ℝ :=
  (proposalMeasure d σ ρ (closedBallE (modeCenter σ ρ μ) (proposalStd σ ρ * R))).toReal

/-- Inverse radius map `R_μ(u) = inf {R ≥ 0 : u ≤ u_μ(R)}` for `u ∈ [0, 1)`. -/
noncomputable def radiusInv (d : ℕ) (σ ρ : ℝ) (μ : Fin d → ℝ) (u : ℝ) : ℝ :=
  sInf { R : ℝ | 0 ≤ R ∧ u ≤ ballMass d σ ρ μ R }

/-- Decreasing rearrangement `r_μ^↓(u) = r_μ^* exp(-(λ / 2) R_μ(u)²)` on `(0, 1)`. -/
noncomputable def rearrangement (d : ℕ) (σ ρ : ℝ) (μ : Fin d → ℝ) (u : ℝ) : ℝ :=
  densityPeak d σ ρ μ * Real.exp (-(snrRatio σ ρ / 2) * (radiusInv d σ ρ μ u) ^ 2)

/-- Rearrangement transfer map `ψ_{μ₂, μ₁} = r_{μ₂}^↓ ∘ (r_{μ₁}^↓)⁻¹` on `(0, r_{μ₁}^*)`. -/
noncomputable def transferMap (d : ℕ) (σ ρ : ℝ) (μ₂ μ₁ : Fin d → ℝ) (x : ℝ) : ℝ :=
  rearrangement d σ ρ μ₂
    (ballMass d σ ρ μ₁ (Real.sqrt ((2 / snrRatio σ ρ) * Real.log (densityPeak d σ ρ μ₁ / x))))

/-- Density-ratio superlevel set `{x ∈ ℝ^d : r_μ(x) ≥ L}`. -/
def superlevelSet (d : ℕ) (σ ρ : ℝ) (μ : Fin d → ℝ) (L : ℝ) : Set (Fin d → ℝ) :=
  { x | L ≤ densityRatio σ ρ μ x }

/-- Remaining survival mass `Q_μ(H) - L · P(H)` above threshold `L`. -/
noncomputable def survivalAt (d : ℕ) (σ ρ : ℝ) (μ : Fin d → ℝ) (L : ℝ) : ℝ :=
  (targetMeasure d μ ρ (superlevelSet d σ ρ μ L)).toReal -
    L * (proposalMeasure d σ ρ (superlevelSet d σ ρ μ L)).toReal

/-- Centered reference threshold sequence `L_k^0` (`L_0^0 = 0`, `L_{k+1}^0 = L_k^0 + S_{k+1}^0 / w_k`). -/
noncomputable def refLevel (d : ℕ) (σ ρ : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
      let L := refLevel d σ ρ k
      L + survivalAt d σ ρ 0 L / (proposalMeasure d σ ρ (superlevelSet d σ ρ 0 L)).toReal

/-- Centered reference superlevel mass `w_k = P(H_k^0)`. -/
noncomputable def refMass (d : ℕ) (σ ρ : ℝ) (k : ℕ) : ℝ :=
  (proposalMeasure d σ ρ (superlevelSet d σ ρ 0 (refLevel d σ ρ k))).toReal

/-- Equal-mass deterministic threshold sequence `L_k^μ` using centered masses `w_k`. -/
noncomputable def agrsLevel (d : ℕ) (σ ρ : ℝ) (μ : Fin d → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
      let L := agrsLevel d σ ρ μ k
      L + survivalAt d σ ρ μ L / refMass d σ ρ k

/-- Equal-mass deterministic survival sequence `S_k^μ`, one-based as in Algorithm 1: the value at
index `k + 1` is `S_{k+1}^μ = Q_μ(H_k^μ) - L_k^μ P(H_k^μ)`, so `S_1^μ = 1` is the value at index `1`.
The value `1` at index `0` is a placeholder: Algorithm 1 has no `S_0`. -/
noncomputable def agrsSurvival (d : ℕ) (σ ρ : ℝ) (μ : Fin d → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => survivalAt d σ ρ μ (agrsLevel d σ ρ μ k)

/-- One-dimensional proposal CDF `Φ_P(x) = P((-∞, x])`. -/
noncomputable def proposalCDF1D (σ ρ : ℝ) (x : ℝ) : ℝ :=
  (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2 + ρ ^ 2, add_nonneg (sq_nonneg σ) (sq_nonneg ρ)⟩
    (Set.Iic x)).toReal

/-- Shifted-CDF bound `Φ_P⁻¹(c + Φ_P(A))` in `Fin 1 → ℝ`. -/
def shiftedCDFSet (σ ρ c : ℝ) (A : Set (Fin 1 → ℝ)) : Set (Fin 1 → ℝ) :=
  { x | ∃ y ∈ A, proposalCDF1D σ ρ (x 0) = c + proposalCDF1D σ ρ (y 0) }

/-- Algorithm 1 threshold sequence `L_k` for a general bound sequence `B` (`B 1, B 2, ...`). -/
noncomputable def algoLevel (d : ℕ) (σ ρ : ℝ) (μ : Fin d → ℝ)
    (B : ℕ → Set (Fin d → ℝ)) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
      let L := algoLevel d σ ρ μ B k
      L + survivalAt d σ ρ μ L / (proposalMeasure d σ ρ (B (k + 1))).toReal

/-- Algorithm 1 survival sequence `S_k` for a general bound sequence `B`, one-based: the value at
index `k + 1` is `S_{k+1}`, and the value `1` at index `0` is a placeholder. -/
noncomputable def algoSurvival (d : ℕ) (σ ρ : ℝ) (μ : Fin d → ℝ)
    (B : ℕ → Set (Fin d → ℝ)) : ℕ → ℝ
  | 0 => 1
  | k + 1 => survivalAt d σ ρ μ (algoLevel d σ ρ μ B k)

/-- Algorithm 1 clipped acceptance probability `β_k^μ(x) ∈ [0, 1]` at step `k ≥ 1`. -/
noncomputable def acceptProb (d : ℕ) (σ ρ : ℝ) (μ : Fin d → ℝ)
    (B : ℕ → Set (Fin d → ℝ)) (k : ℕ) (x : Fin d → ℝ) : ℝ :=
  match k with
  | 0 => 0
  | j + 1 =>
      let S := algoSurvival d σ ρ μ B (j + 1)
      if 0 < S then
        min (max ((proposalMeasure d σ ρ (B (j + 1))).toReal *
          (densityRatio σ ρ μ x - algoLevel d σ ρ μ B j) / S) 0) 1
      else 0

/-- Joint probability law of Algorithm 1's fresh independent product draws
`(X_{j+1}, U_{j+1}) ~ P|_{B_{j+1}} ⊗ Unif([0, 1])` across `j ∈ ℕ`. -/
noncomputable def agrsLaw (d : ℕ) (σ ρ : ℝ) (B : ℕ → Set (Fin d → ℝ)) :
    MeasureTheory.Measure (ℕ → (Fin d → ℝ) × ℝ) :=
  MeasureTheory.Measure.infinitePi fun j : ℕ =>
    (ProbabilityTheory.cond (proposalMeasure d σ ρ) (B (j + 1))).prod
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))

/-- Algorithm 1 stopping time `K ∈ ℕ∞` (one-based acceptance index, or `⊤` if never accepted). -/
noncomputable def stopTime (d : ℕ) (σ ρ : ℝ) (μ : Fin d → ℝ)
    (B : ℕ → Set (Fin d → ℝ)) (ω : ℕ → (Fin d → ℝ) × ℝ) : ℕ∞ :=
  sInf { k : ℕ∞ | ∃ j : ℕ, k = ((j + 1 : ℕ) : ℕ∞) ∧
    (ω j).2 ≤ acceptProb d σ ρ μ B (j + 1) (ω j).1 }

/-- Algorithm 1 output sample `X_K` (the `K`-th proposal when `K < ∞`, and `0` on `{K = ∞}`). -/
noncomputable def outputX (d : ℕ) (σ ρ : ℝ) (μ : Fin d → ℝ)
    (B : ℕ → Set (Fin d → ℝ)) (ω : ℕ → (Fin d → ℝ) × ℝ) : Fin d → ℝ :=
  match stopTime d σ ρ μ B ω with
  | (k : ℕ) =>
      match k with
      | 0 => 0
      | j + 1 => (ω j).1
  | ⊤ => 0

/-- Covering equal-mass bound sequence: each `B_{j+1}` is Borel, satisfies `P(B_{j+1}) = w_j`,
and covers `H_j^μ ⊆ B_{j+1}`. -/
def IsCoveringEqualMass (d : ℕ) (σ ρ : ℝ) (μ : Fin d → ℝ)
    (B : ℕ → Set (Fin d → ℝ)) : Prop :=
  ∀ j : ℕ, MeasurableSet (B (j + 1)) ∧
    (proposalMeasure d σ ρ (B (j + 1))).toReal = refMass d σ ρ j ∧
    superlevelSet d σ ρ μ (agrsLevel d σ ρ μ j) ⊆ B (j + 1)

/-- Joint Borel measurability of a mean-indexed bound family `(B_k(μ))_{k ≥ 1}`. -/
def IsBorelFamily (d : ℕ) (B : (Fin d → ℝ) → ℕ → Set (Fin d → ℝ)) : Prop :=
  ∀ j : ℕ, MeasurableSet { p : (Fin d → ℝ) × (Fin d → ℝ) | p.2 ∈ B p.1 (j + 1) }

/-- Expected proposal count `E[K | μ]` under Algorithm 1. -/
noncomputable def expectedRuntime (d : ℕ) (σ ρ : ℝ) (μ : Fin d → ℝ)
    (B : ℕ → Set (Fin d → ℝ)) : ℝ :=
  ∫ ω, ((stopTime d σ ρ μ B ω).toNat : ℝ) ∂(agrsLaw d σ ρ B)

/-- Geometric contraction rate `γ_d = (d / 2) ln(1 + 2 / d)`. -/
noncomputable def gammaRate (d : ℕ) : ℝ :=
  ((d : ℝ) / 2) * Real.log (1 + 2 / (d : ℝ))

/-- Spherical Gaussian volume prefactor `M_d = (d / 2)^{d / 2} / Γ(d / 2 + 1)`. -/
noncomputable def ballConst (d : ℕ) : ℝ :=
  ((d : ℝ) / 2) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)

/-- Normalized centered superlevel radius `R_k = √((2 / λ) ln(r_0^* / L_k^0))`. -/
noncomputable def refNormRadius (d : ℕ) (σ ρ : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt ((2 / snrRatio σ ρ) * Real.log (densityPeak d σ ρ 0 / refLevel d σ ρ k))

/-- Deterministic 1D crossover index `J(t) = min {j ≥ 1 : R_j ≤ 2 t}`. -/
noncomputable def crossoverIndex (σ ρ : ℝ) : ℕ :=
  sInf { j : ℕ | 1 ≤ j ∧ refNormRadius 1 σ ρ j ≤ 2 * noiseRatio σ ρ }

/-- Iterated natural logarithm `ln^{(n)}(x)`. -/
noncomputable def iterLog : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x => iterLog n (Real.log x)

/-- Natural iterated logarithm `log*(x) = min {n ∈ ℕ : ln^{(n)}(x) ≤ 1}`. -/
noncomputable def logStar (x : ℝ) : ℕ :=
  sInf { n : ℕ | iterLog n x ≤ 1 }

/-- Pointwise stopping-index PMF `p_k(μ) = P[K = k | μ]` (`k ≥ 1`). -/
noncomputable def pmfK (d : ℕ) (σ ρ : ℝ) (μ : Fin d → ℝ)
    (B : ℕ → Set (Fin d → ℝ)) (k : ℕ) : ℝ :=
  (agrsLaw d σ ρ B { ω | stopTime d σ ρ μ B ω = (k : ℕ∞) }).toReal

/-- Pointwise Shannon entropy `H[K | μ] = -∑_{k ≥ 1} p_k(μ) ln p_k(μ)` in nats. -/
noncomputable def condEntropyK (d : ℕ) (σ ρ : ℝ) (μ : Fin d → ℝ)
    (B : ℕ → Set (Fin d → ℝ)) : ℝ :=
  ∑' j : ℕ, let p := pmfK d σ ρ μ B (j + 1); if p ≤ 0 then 0 else -p * Real.log p

/-- Marginal stopping-index PMF `p_k = ∫ p_k(μ) dπ(μ)` under `μ ~ N(0, σ² I_d)`. -/
noncomputable def margPmfK (d : ℕ) (σ ρ : ℝ)
    (B : (Fin d → ℝ) → ℕ → Set (Fin d → ℝ)) (k : ℕ) : ℝ :=
  ∫ μ, pmfK d σ ρ μ (B μ) k ∂(priorMeasure d σ)

/-- Marginal Shannon entropy `H[K] = -∑_{k ≥ 1} p_k ln p_k` in nats. -/
noncomputable def margEntropyK (d : ℕ) (σ ρ : ℝ)
    (B : (Fin d → ℝ) → ℕ → Set (Fin d → ℝ)) : ℝ :=
  ∑' j : ℕ, let p := margPmfK d σ ρ B (j + 1); if p ≤ 0 then 0 else -p * Real.log p

/-- Mutual information `I(K; μ) = ∫ ∑_{k ≥ 1} p_k(μ) ln(p_k(μ) / p_k) dπ(μ)` in nats. -/
noncomputable def mutualInfoKMu (d : ℕ) (σ ρ : ℝ)
    (B : (Fin d → ℝ) → ℕ → Set (Fin d → ℝ)) : ℝ :=
  ∫ μ, (∑' j : ℕ,
    let p := pmfK d σ ρ μ (B μ) (j + 1)
    let q := margPmfK d σ ρ B (j + 1)
    if p ≤ 0 ∨ q ≤ 0 then 0 else p * Real.log (p / q)) ∂(priorMeasure d σ)

/-- Measure-theoretic KL divergence `D_KL[ν ‖ μ] = ∫ ln(dν/dμ) dν` in nats. -/
noncomputable def klMeasures {d : ℕ}
    (ν μ : MeasureTheory.Measure (Fin d → ℝ)) : ℝ :=
  ∫ x, Real.log ((ν.rnDeriv μ x).toReal) ∂ν

/-- Conditional output law `Q_{μ, k} = L(X_K | K = k, μ)` on `Fin d → ℝ`. -/
noncomputable def condOutputLaw (d : ℕ) (σ ρ : ℝ) (μ : Fin d → ℝ)
    (B : ℕ → Set (Fin d → ℝ)) (k : ℕ) : MeasureTheory.Measure (Fin d → ℝ) :=
  (ProbabilityTheory.cond (agrsLaw d σ ρ B)
    { ω | stopTime d σ ρ μ B ω = (k : ℕ∞) }).map (outputX d σ ρ μ B)

/-- Pointwise conditional mutual information `I(X_K; K | μ) = ∑_{k ≥ 1} p_k(μ) D_KL[Q_{μ, k} ‖ Q_μ]`. -/
noncomputable def condMutualInfoXK (d : ℕ) (σ ρ : ℝ) (μ : Fin d → ℝ)
    (B : ℕ → Set (Fin d → ℝ)) : ℝ :=
  ∑' j : ℕ, pmfK d σ ρ μ B (j + 1) *
    klMeasures (condOutputLaw d σ ρ μ B (j + 1)) (targetMeasure d μ ρ)

/-- Pointwise ideal bound-mass cost `E[-ln P(B_K) | μ]`. -/
noncomputable def expectedNegLogMass (d : ℕ) (σ ρ : ℝ) (μ : Fin d → ℝ)
    (B : ℕ → Set (Fin d → ℝ)) : ℝ :=
  ∫ ω, -Real.log (proposalMeasure d σ ρ (B (stopTime d σ ρ μ B ω).toNat)).toReal
    ∂(agrsLaw d σ ρ B)

/-- Pointwise survival excess `E[-ln S_K^μ | μ]`. -/
noncomputable def expectedNegLogSurv (d : ℕ) (σ ρ : ℝ) (μ : Fin d → ℝ)
    (B : ℕ → Set (Fin d → ℝ)) : ℝ :=
  ∫ ω, -Real.log (algoSurvival d σ ρ μ B (stopTime d σ ρ μ B ω).toNat)
    ∂(agrsLaw d σ ρ B)

/-- Pointwise acceptance-probability excess `E[-ln β_K^μ(X_K) | μ]`. -/
noncomputable def expectedNegLogBeta (d : ℕ) (σ ρ : ℝ) (μ : Fin d → ℝ)
    (B : ℕ → Set (Fin d → ℝ)) : ℝ :=
  ∫ ω, -Real.log (acceptProb d σ ρ μ B (stopTime d σ ρ μ B ω).toNat
    (outputX d σ ρ μ B ω)) ∂(agrsLaw d σ ρ B)

/-- Standard `d`-dimensional isotropic Gaussian measure `N(0, I_d)` on `Fin d → ℝ`. -/
noncomputable def stdGauss (d : ℕ) : MeasureTheory.Measure (Fin d → ℝ) :=
  MeasureTheory.Measure.pi fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1

/-- Canonical axis-aligned ball mass `u_d(a, R) = P_{N(0, I_d)}(B(a e₁, R))`. -/
noncomputable def stdBallMass (d : ℕ) (a R : ℝ) : ℝ :=
  (stdGauss d (closedBallE (fun i : Fin d => if i.1 = 0 then a else 0) R)).toReal

/-- Even-moment coefficients `c_n(d) = ∏_{j=0}^{n-1} (2j + 1) / (d + 2j)` of `T = Θ₁` on `S^{d-1}`. -/
noncomputable def sphCoeff (d : ℕ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (2 * (j : ℝ) + 1) / ((d : ℝ) + 2 * (j : ℝ))

/-- Unified spherical MGF `M_d(z) = ∑_{n=0}^∞ (c_n(d) / (2n)!) z^{2n}` (`d ≥ 1`). `L5` states that it is the
mean `E[e^{zT}]` for the first coordinate `T` of a uniform point on the unit sphere of `ℝ^d`. -/
noncomputable def sphMGF (d : ℕ) (z : ℝ) : ℝ :=
  ∑' n : ℕ, sphCoeff d n / (Nat.factorial (2 * n) : ℝ) * z ^ (2 * n)

/-- Even-index generating series `f₁(x) = ∑_{n=0}^∞ (c_n(d) / (2n)!) x^n`. -/
noncomputable def sphF1 (d : ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, sphCoeff d n / (Nat.factorial (2 * n) : ℝ) * x ^ n

/-- First-derivative generating series `f₂(x) = ∑_{n=0}^∞ (c_{n+1}(d) / (2n + 1)!) x^n`. -/
noncomputable def sphF2 (d : ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, sphCoeff d (n + 1) / (Nat.factorial (2 * n + 1) : ℝ) * x ^ n

/-- Ratio function `w(x) = x · f₂(x) / f₁(x)` satisfying `w(z²) = z M_d'(z) / M_d(z)`. -/
noncomputable def sphW (d : ℕ) (x : ℝ) : ℝ :=
  x * (sphF2 d x / sphF1 d x)

/-- Canonical inverse radius `R(a, u) = inf {R ≥ 0 : u ≤ u_d(a, R)}` on `ℝ × (0, 1)`. -/
noncomputable def stdBallRadius (d : ℕ) (a u : ℝ) : ℝ :=
  sInf { R : ℝ | 0 ≤ R ∧ u ≤ stdBallMass d a R }

/-- Squared-radius transfer map `Φ_{a₂, a₁}(y₁) = R(a₂, u_d(a₁, √y₁))²` on `(0, ∞)`. -/
noncomputable def phiTransfer (d : ℕ) (a₂ a₁ y₁ : ℝ) : ℝ :=
  (stdBallRadius d a₂ (stdBallMass d a₁ (Real.sqrt y₁))) ^ 2

/-- Numerator integral `N_t(y) = ∫_0^y e^{-t² u² / 2} du` in the 1D scaled recursion. -/
noncomputable def numInt (t y : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..y, Real.exp (-(t * u) ^ 2 / 2)

/-- Denominator integral `D(y) = ∫_0^y e^{-u² / 2} du` in the 1D scaled recursion. -/
noncomputable def denInt (y : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..y, Real.exp (-u ^ 2 / 2)

/-- Scaled 1D step map `G_t(y) = √((2 / (1 - t²)) ln(N_t(y) / D(y)))`. -/
noncomputable def scaledStep (t y : ℝ) : ℝ :=
  Real.sqrt ((2 / (1 - t ^ 2)) * Real.log (numInt t y / denInt y))

/-- Scaled 1D centered radius `y_k = R_k / t`. -/
noncomputable def scaledRad (σ ρ : ℝ) (k : ℕ) : ℝ :=
  refNormRadius 1 σ ρ k / noiseRatio σ ρ

/-- Exact `(X, U)` coupling measure `Q_μ × Unif([0, 1])` on `(Fin d → ℝ) × ℝ`. -/
noncomputable def coupleMeasure (d : ℕ) (μ : Fin d → ℝ) (ρ : ℝ) :
    MeasureTheory.Measure ((Fin d → ℝ) × ℝ) :=
  (targetMeasure d μ ρ).prod (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))

/-- Coupled stopping index `K̃(x, u) = min {k ≥ 1 : u · r_μ(x) ≤ L_k^μ}`. -/
noncomputable def tildeK (d : ℕ) (σ ρ : ℝ) (μ : Fin d → ℝ) (p : (Fin d → ℝ) × ℝ) : ℕ∞ :=
  sInf { k : ℕ∞ | ∃ j : ℕ, k = ((j + 1 : ℕ) : ℕ∞) ∧
    p.2 * densityRatio σ ρ μ p.1 ≤ agrsLevel d σ ρ μ (j + 1) }

end GaussianAGRS
