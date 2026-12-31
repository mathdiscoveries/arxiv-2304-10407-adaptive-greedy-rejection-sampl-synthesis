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
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

/-!
# Gaussian Adaptive Greedy Rejection Sampling (`GaussianAGRS`)

Formal specification and all 8 compared results (`C1`–`C4` main theorems and
`L5`–`L8` core structural lemmas) addressing both open problems of Gergely
Flamich and Lucas Theis (*Adaptive Greedy Rejection Sampling*,
`arXiv:2304.10407v1`, IEEE ISIT 2023, Sections IV–V) for exact-mass Gaussian
AGRS, together with the multivariate `d`-dimensional theory, uniform 1D
iterated-logarithm runtime law, uniformly bounded 1D marginal index entropy, exact
four-term excess decomposition, and sharpened ideal bound-mass cost.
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

/-- **C1 (Theorem 1 — Multivariate Rearrangement Convexity, Strict Radial
Monotonicity, Valid Equal-Mass Spherical & 1D Shifted-CDF AGRS, and Exact
Almost-Sure Sampling).**
Part 1 also states that `r_μ^↓` maps `(0, 1)` bijectively onto `(0, r_μ^*)` and that `ψ_{μ₂, μ₁}`
is `r_{μ₂}^↓ ∘ (r_{μ₁}^↓)⁻¹` with values in `(0, r_{μ₂}^*)`. Part 4 also states that for the centered
target a covering translate of `H_j^0` has shift `0`. Part 5 also states that the levels and
survival masses of Algorithm 1 under covering equal-mass bounds are `L_k^μ` and `S_k^μ`. -/
theorem theorem_1_rearrangement_and_correctness
    (d : ℕ) (hd : 1 ≤ d) (σ ρ : ℝ) (hσ : 0 < σ) (hρ : 0 < ρ) :
    ((∀ μ₁ μ₂ : Fin d → ℝ, normSq μ₁ < normSq μ₂ →
      ContDiffOn ℝ ⊤ (transferMap d σ ρ μ₂ μ₁) (Set.Ioo 0 (densityPeak d σ ρ μ₁)) ∧
      StrictMonoOn (transferMap d σ ρ μ₂ μ₁) (Set.Ioo 0 (densityPeak d σ ρ μ₁)) ∧
      StrictConvexOn ℝ (Set.Ioo 0 (densityPeak d σ ρ μ₁)) (transferMap d σ ρ μ₂ μ₁) ∧
      ∀ x ∈ Set.Ioo 0 (densityPeak d σ ρ μ₁),
        0 < deriv (deriv (transferMap d σ ρ μ₂ μ₁)) x) ∧
      (∀ μ₁ μ₂ : Fin d → ℝ,
        Set.BijOn (rearrangement d σ ρ μ₁) (Set.Ioo 0 1) (Set.Ioo 0 (densityPeak d σ ρ μ₁)) ∧
        Set.MapsTo (transferMap d σ ρ μ₂ μ₁) (Set.Ioo 0 (densityPeak d σ ρ μ₁))
          (Set.Ioo 0 (densityPeak d σ ρ μ₂)) ∧
        ∀ u ∈ Set.Ioo (0 : ℝ) 1,
          transferMap d σ ρ μ₂ μ₁ (rearrangement d σ ρ μ₁ u) = rearrangement d σ ρ μ₂ u)) ∧
    ((∀ k : ℕ, refLevel d σ ρ k < refLevel d σ ρ (k + 1) ∧
        refLevel d σ ρ (k + 1) < densityPeak d σ ρ 0 ∧
        0 < refMass d σ ρ (k + 1) ∧ refMass d σ ρ (k + 1) < refMass d σ ρ k ∧
        0 < agrsSurvival d σ ρ 0 (k + 1)) ∧
      (∀ (k : ℕ) (μ μ₁ μ₂ : Fin d → ℝ), 1 ≤ k → normSq μ₁ < normSq μ₂ →
        0 < agrsLevel d σ ρ μ k ∧ agrsLevel d σ ρ μ k < densityPeak d σ ρ μ ∧
        0 < agrsSurvival d σ ρ μ (k + 1) ∧
        0 < (proposalMeasure d σ ρ (superlevelSet d σ ρ μ₂ (agrsLevel d σ ρ μ₂ k))).toReal ∧
        (proposalMeasure d σ ρ (superlevelSet d σ ρ μ₂ (agrsLevel d σ ρ μ₂ k))).toReal <
          (proposalMeasure d σ ρ (superlevelSet d σ ρ μ₁ (agrsLevel d σ ρ μ₁ k))).toReal ∧
        (proposalMeasure d σ ρ (superlevelSet d σ ρ μ₁ (agrsLevel d σ ρ μ₁ k))).toReal ≤
          refMass d σ ρ k)) ∧
    (∃ (Rtilde : (Fin d → ℝ) → ℕ → ℝ) (Bball : (Fin d → ℝ) → ℕ → Set (Fin d → ℝ)),
      IsBorelFamily d Bball ∧
      (∀ k : ℕ, 2 ≤ k → Continuous (fun μ => Rtilde μ k)) ∧
      ∀ μ : Fin d → ℝ,
        Bball μ 1 = Set.univ ∧
        IsCoveringEqualMass d σ ρ μ (Bball μ) ∧
        (∀ j : ℕ, 1 ≤ j →
          0 < Rtilde μ (j + 1) ∧
          Bball μ (j + 1) = closedBallE (modeCenter σ ρ μ) (Rtilde μ (j + 1)) ∧
          (∀ R : ℝ, 0 < R →
            (proposalMeasure d σ ρ (closedBallE (modeCenter σ ρ μ) R)).toReal = refMass d σ ρ j →
            R = Rtilde μ (j + 1))) ∧
        (∀ j : ℕ, Bball μ (j + 2) ⊂ Bball μ (j + 1)) ∧
        (μ ≠ 0 → ∀ j : ℕ, 1 ≤ j →
          superlevelSet d σ ρ μ (agrsLevel d σ ρ μ j) ⊂ Bball μ (j + 1))) ∧
    ((∃ (c : (Fin 1 → ℝ) → ℕ → ℝ) (Bcdf : (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ)),
      IsBorelFamily 1 Bcdf ∧
      (∀ j : ℕ, Continuous (fun μ => c μ (j + 1))) ∧
      ∀ μ : Fin 1 → ℝ,
        c μ 1 = 0 ∧
        (∀ j : ℕ, c 0 (j + 1) = 0) ∧
        (∀ j : ℕ, 1 ≤ j → ∀ y ∈ superlevelSet 1 σ ρ 0 (refLevel 1 σ ρ j),
          c μ (j + 1) + proposalCDF1D σ ρ (y 0) ∈ Set.Ioo 0 1) ∧
        (∀ j : ℕ, Bcdf μ (j + 1) =
          shiftedCDFSet σ ρ (c μ (j + 1)) (superlevelSet 1 σ ρ 0 (refLevel 1 σ ρ j))) ∧
        IsCoveringEqualMass 1 σ ρ μ (Bcdf μ) ∧
        (∀ j : ℕ, Bcdf μ (j + 2) ⊆ Bcdf μ (j + 1))) ∧
      (∀ (j : ℕ) (c : ℝ),
        superlevelSet 1 σ ρ 0 (refLevel 1 σ ρ j) ⊆
          shiftedCDFSet σ ρ c (superlevelSet 1 σ ρ 0 (refLevel 1 σ ρ j)) →
        c = 0 ∧ shiftedCDFSet σ ρ c (superlevelSet 1 σ ρ 0 (refLevel 1 σ ρ j)) =
          superlevelSet 1 σ ρ 0 (refLevel 1 σ ρ j))) ∧
    (∀ (μ : Fin d → ℝ) (B : ℕ → Set (Fin d → ℝ)), IsCoveringEqualMass d σ ρ μ B →
      agrsLaw d σ ρ B { ω | stopTime d σ ρ μ B ω < ⊤ } = 1 ∧
      (∀ j : ℕ, (agrsLaw d σ ρ B
        { ω | ((j + 1 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ B ω }).toReal =
        agrsSurvival d σ ρ μ (j + 1)) ∧
      (∀ A : Set (Fin d → ℝ), MeasurableSet A →
        agrsLaw d σ ρ B { ω | outputX d σ ρ μ B ω ∈ A } = targetMeasure d μ ρ A) ∧
      (∀ j : ℕ, algoLevel d σ ρ μ B j = agrsLevel d σ ρ μ j ∧
        algoSurvival d σ ρ μ B (j + 1) = agrsSurvival d σ ρ μ (j + 1))) := by
  sorry

/-- **C2 (Theorem 2 — Exact `d`-Dimensional Geometric Contraction Rate `γ_d`,
Global Affine Runtime Upper Bound, and Sharp Large-Shift Asymptotic Slope `1 / γ_d`).**
Every bound of Part 2 comes with the integrability of `K`, so `expectedRuntime` is the finite
mean `E[K | μ]` there and in Part 3. -/
theorem theorem_2_contraction_and_slope
    (d : ℕ) (hd : 1 ≤ d) (σ ρ : ℝ) (hσ : 0 < σ) (hρ : 0 < ρ) :
    ((∀ k : ℕ, 1 ≤ k →
        superlevelSet d σ ρ 0 (refLevel d σ ρ k) =
          closedBallE 0 (proposalStd σ ρ * refNormRadius d σ ρ k)) ∧
      (refNormRadius d σ ρ 1) ^ 2 = (d : ℝ) / snrRatio σ ρ * Real.log (1 + snrRatio σ ρ) ∧
      (refNormRadius d σ ρ 1) ^ 2 < (d : ℝ) ∧
      (∀ k : ℕ, 1 ≤ k →
        (refNormRadius d σ ρ (k + 1)) ^ 2 <
          ((d : ℝ) / ((d : ℝ) + 2)) * (refNormRadius d σ ρ k) ^ 2) ∧
      (∀ j : ℕ,
        refMass d σ ρ (j + 1) <
          ballConst d * (Real.log (1 + snrRatio σ ρ) / snrRatio σ ρ) ^ ((d : ℝ) / 2) *
            Real.exp (-gammaRate d * (j : ℝ)) ∧
        ballConst d * (Real.log (1 + snrRatio σ ρ) / snrRatio σ ρ) ^ ((d : ℝ) / 2) *
            Real.exp (-gammaRate d * (j : ℝ)) <
          ballConst d * Real.exp (-gammaRate d * (j : ℝ))) ∧
      ∃ Cstar : ℝ, 0 < Cstar ∧
        ∀ (σ' ρ' : ℝ), 0 < σ' → 0 < ρ' → snrRatio σ' ρ' = snrRatio σ ρ →
          Filter.Tendsto (fun k : ℕ => Real.exp (gammaRate d * (k : ℝ)) * refMass d σ' ρ' k)
            Filter.atTop (nhds Cstar)) ∧
    ((∀ (μ : Fin d → ℝ) (B : ℕ → Set (Fin d → ℝ)), IsCoveringEqualMass d σ ρ μ B →
        MeasureTheory.Integrable
            (fun ω => ((stopTime d σ ρ μ B ω).toNat : ℝ)) (agrsLaw d σ ρ B) ∧
        expectedRuntime d σ ρ μ B ≤
          (1 / gammaRate d) * klGauss d σ ρ μ + 3 +
            (1 + Real.exp (-1) + max (Real.log (ballConst d)) 0) / gammaRate d) ∧
      (∀ (μ : Fin 1 → ℝ) (B : ℕ → Set (Fin 1 → ℝ)), IsCoveringEqualMass 1 σ ρ μ B →
        MeasureTheory.Integrable
            (fun ω => ((stopTime 1 σ ρ μ B ω).toNat : ℝ)) (agrsLaw 1 σ ρ B) ∧
        expectedRuntime 1 σ ρ μ B ≤
          (2 / Real.log 3) * klGauss 1 σ ρ μ + 3 + 2 * (1 + Real.exp (-1)) / Real.log 3) ∧
      (∀ D₀ : ℝ, 0 < D₀ → ∃ C : ℝ, 0 < C ∧
        ∀ (σ' ρ' : ℝ), 0 < σ' → 0 < ρ' → ∀ (μ : Fin 1 → ℝ) (B : ℕ → Set (Fin 1 → ℝ)),
          IsCoveringEqualMass 1 σ' ρ' μ B → D₀ ≤ klGauss 1 σ' ρ' μ →
          MeasureTheory.Integrable
              (fun ω => ((stopTime 1 σ' ρ' μ B ω).toNat : ℝ)) (agrsLaw 1 σ' ρ' B) ∧
          expectedRuntime 1 σ' ρ' μ B ≤ C * klGauss 1 σ' ρ' μ) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ (μ : Fin 1 → ℝ) (B : ℕ → Set (Fin 1 → ℝ)),
        IsCoveringEqualMass 1 σ ρ μ B →
        MeasureTheory.Integrable
            (fun ω => ((stopTime 1 σ ρ μ B ω).toNat : ℝ)) (agrsLaw 1 σ ρ B) ∧
        expectedRuntime 1 σ ρ μ B ≤ C * klGauss 1 σ ρ μ)) ∧
    ((∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ (μ : Fin d → ℝ) (B : ℕ → Set (Fin d → ℝ)),
        IsCoveringEqualMass d σ ρ μ B → M ≤ normSq μ →
        |expectedRuntime d σ ρ μ B / klGauss d σ ρ μ - 1 / gammaRate d| < ε) ∧
      StrictAnti (fun n : ℕ => 1 / gammaRate (n + 1)) ∧
      1 / gammaRate 1 = 2 / Real.log 3 ∧
      Filter.Tendsto (fun n : ℕ => 1 / gammaRate (n + 1)) Filter.atTop (nhds 1)) := by
  sorry

/-- **C3 (Theorem 3 — Uniform Two-Sided Iterated-Logarithm Runtime Law in 1D
Gaussian AGRS, Average-Case RCC Runtime Bounds, Ratio Classification, and
Small-KL Lower Barrier).**
Part 3 includes the divergence of the prior-averaged runtime as `I[X; μ] → ∞`, uniformly in the
scales and the bound families. Part 4 ends with the asymptotics of `D_KL[Q₀ ‖ P]` and `S_2^0` as
`t ↑ 1`. -/
theorem theorem_3_iterated_log_law :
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
    ((∀ (σ ρ : ℝ), 0 < σ → 0 < ρ → ∀ B : (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ),
      IsBorelFamily 1 B → (∀ μ, IsCoveringEqualMass 1 σ ρ μ (B μ)) →
      MeasureTheory.Integrable
        (fun μ => expectedRuntime 1 σ ρ μ (B μ)) (priorMeasure 1 σ) ∧
      (logStar (Real.exp (mutualInfo 1 σ ρ)) : ℝ) - 16 <
        ∫ μ, expectedRuntime 1 σ ρ μ (B μ) ∂(priorMeasure 1 σ) ∧
      ∫ μ, expectedRuntime 1 σ ρ μ (B μ) ∂(priorMeasure 1 σ) <
        (logStar (Real.exp (mutualInfo 1 σ ρ)) : ℝ) + 8) ∧
      (∀ M : ℝ, ∃ I₀ : ℝ, ∀ (σ ρ : ℝ), 0 < σ → 0 < ρ →
        ∀ B : (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ),
          IsBorelFamily 1 B → (∀ μ, IsCoveringEqualMass 1 σ ρ μ (B μ)) →
          I₀ ≤ mutualInfo 1 σ ρ →
          M < ∫ μ, expectedRuntime 1 σ ρ μ (B μ) ∂(priorMeasure 1 σ))) ∧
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
        1 + C * klGauss 1 σ ρ 0 < expectedRuntime 1 σ ρ 0 B) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ σ ρ : ℝ, 0 < σ → 0 < ρ → 1 - δ < noiseRatio σ ρ →
          |klGauss 1 σ ρ 0 / ((1 / 4) * (1 - noiseRatio σ ρ ^ 2) ^ 2) - 1| < ε ∧
          |klGauss 1 σ ρ 0 / (1 - noiseRatio σ ρ) ^ 2 - 1| < ε ∧
          |agrsSurvival 1 σ ρ 0 2 / (1 - noiseRatio σ ρ) -
            Real.sqrt (2 / (Real.pi * Real.exp 1))| < ε)) := by
  sorry

/-- **C4 (Theorem 4 — Concentration Around `J(t)`, Uniform After Averaging Over
the Prior, Uniformly Bounded
1D Marginal Index Entropy `sup H[K] < 4.3` Nats, Exact Four-Term Excess
Decomposition in All Dimensions `d ≥ 1`, and Sharpened Ideal Bound-Mass Cost).**
Part 3 ends with the facts on the Gaussian channel that its quantities rest on: `r_μ = dQ_μ/dP` with
maximum `r_μ^* > 1`, the closed form of `D_KL[Q_μ ‖ P]`, the marginal law `X ~ P`, the prior mean
`I_d` of `D_KL[Q_μ ‖ P]`, and the convergence of the integrals and sums that define
`D_KL[Q_{μ, k} ‖ Q_μ]` and `I(K; μ)`. -/
theorem theorem_4_entropy_and_excess_decomposition :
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
            (∫ μ, expectedNegLogBeta d σ ρ μ (B μ) ∂(priorMeasure d σ))) ∧
      ((∀ μ : Fin d → ℝ,
          targetMeasure d μ ρ = (proposalMeasure d σ ρ).withDensity
            (fun x => ENNReal.ofReal (densityRatio σ ρ μ x)) ∧
          MeasureTheory.Integrable
            (fun x => Real.log (densityRatio σ ρ μ x)) (targetMeasure d μ ρ) ∧
          klGauss d σ ρ μ = mutualInfo d σ ρ +
            (normSq μ - (d : ℝ) * σ ^ 2) / (2 * (σ ^ 2 + ρ ^ 2)) ∧
          1 < densityPeak d σ ρ μ ∧
          IsGreatest (Set.range (densityRatio σ ρ μ)) (densityPeak d σ ρ μ)) ∧
        (∀ A : Set (Fin d → ℝ), MeasurableSet A →
          ∫⁻ μ, targetMeasure d μ ρ A ∂(priorMeasure d σ) = proposalMeasure d σ ρ A) ∧
        MeasureTheory.Integrable (fun μ => klGauss d σ ρ μ) (priorMeasure d σ) ∧
        ∫ μ, klGauss d σ ρ μ ∂(priorMeasure d σ) = mutualInfo d σ ρ ∧
        (∀ (μ₀ : Fin d → ℝ) (B : ℕ → Set (Fin d → ℝ)), IsCoveringEqualMass d σ ρ μ₀ B →
          ∀ j : ℕ,
            (condOutputLaw d σ ρ μ₀ B (j + 1)).AbsolutelyContinuous (targetMeasure d μ₀ ρ) ∧
            MeasureTheory.Integrable
              (fun x => Real.log (((condOutputLaw d σ ρ μ₀ B (j + 1)).rnDeriv
                (targetMeasure d μ₀ ρ) x).toReal))
              (condOutputLaw d σ ρ μ₀ B (j + 1))) ∧
        (∀ B : (Fin d → ℝ) → ℕ → Set (Fin d → ℝ),
          IsBorelFamily d B → (∀ μ, IsCoveringEqualMass d σ ρ μ (B μ)) →
          (∀ j : ℕ, MeasureTheory.Integrable
            (fun μ => pmfK d σ ρ μ (B μ) (j + 1)) (priorMeasure d σ)) ∧
          ∀ᵐ μ ∂(priorMeasure d σ), Summable (fun j : ℕ =>
            let p := pmfK d σ ρ μ (B μ) (j + 1)
            let q := margPmfK d σ ρ B (j + 1)
            if p ≤ 0 ∨ q ≤ 0 then 0 else p * Real.log (p / q))))) ∧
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
          mutualInfo 1 σ ρ + 98 / 10)) := by
  sorry

/-- **L5 (Lemma 5 — Spherical MGF Differential Equation and Riccati Concavity).**
For `d ≥ 1`, `M_d(z) = E[e^{zT}]` for every real `z`, where `T` is the first coordinate of a point of
the unit sphere of `ℝ^d` drawn from the normalized surface measure; the mean is the average `⨍` for
the surface measure `volume.toSphere`, and `e^{zT}` is integrable. Then the differential equation of
`M_d` for `z > 0`, the ratio `w` with its values at `0` and its Riccati equation for `x ≥ 0`, and the
signs of `w`, `w'` and `w''` for `x > 0`. -/
theorem lemma_5_spherical_mgf_riccati
    (d : ℕ) (hd : 1 ≤ d) :
    (∀ z : ℝ,
      MeasureTheory.Integrable
          (fun s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => Real.exp (z * s.1 ⟨0, hd⟩))
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))).toSphere ∧
        sphMGF d z =
          ⨍ s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, Real.exp (z * s.1 ⟨0, hd⟩)
            ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))).toSphere) ∧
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
  sorry

/-- **L6 (Lemma 6 — Exact Radius Flow Equation and Concavity of the Squared-Radius Transfer Map).** -/
theorem lemma_6_radius_flow_and_concavity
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
  sorry

/-- **L7 (Lemma 7 — Properties of `G_t`, Crossover `J(t)`, and Uniform Post-Crossover Mass Bounds).** -/
theorem lemma_7_post_crossover_mass_bounds :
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
          (8 / 5 : ℝ) * noiseRatio σ ρ * (3 : ℝ) ^ (-(n : ℝ) / 2)) := by
  sorry

/-- **L8 (Lemma 8 — Exact Accepted-Layer `(X, U)` Coupling and Universal 1D Level Bounds).** -/
theorem lemma_8_coupling_and_level_bounds :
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
          13 * (3 : ℝ) ^ (((k - crossoverIndex σ ρ : ℕ) : ℝ) / 2))) := by
  sorry

end GaussianAGRS
