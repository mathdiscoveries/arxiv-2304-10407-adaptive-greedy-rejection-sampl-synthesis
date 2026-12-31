# GaussianAGRS

Lean 4.35 pure-kernel formalization of multivariate Gaussian Adaptive Greedy
Rejection Sampling (AGRS) rearrangement convexity, strict radial monotonicity,
valid equal-mass spherical and 1D shifted-CDF bounds, exact `d`-dimensional
geometric contraction, the 1D uniform two-sided iterated-logarithm runtime law,
uniform 1D marginal index entropy `sup H[K] < 4.3` nats, and the exact four-term
coding-cost excess decomposition in every dimension `d ≥ 1` (`arXiv:2304.10407`).

## Summary of Verified Results

All eight compared declarations (four main theorems `C1`–`C4` and four core
structural lemmas `L5`–`L8`) are formally proved unconditionally in
`GaussianAGRS.Main` and re-exported in `Solution.lean` (`0 sorry` in
`Solution.lean` and the `GaussianAGRS` library, standard Lean 4 kernel axioms
`propext`, `Classical.choice`, `Quot.sound` only, `0` external hypotheses).
By design of the Palomar Comparator interface, `Challenge.lean` intentionally
holds 8 `sorry` specification stubs checked against `Solution.lean` via
`comparator.json`:

- **`GaussianAGRS.theorem_1_rearrangement_and_correctness` (C1):**
  Multivariate rearrangement transfer convexity (for `‖μ₁‖ < ‖μ₂‖`, `ψ_{μ₂, μ₁}`
  smooth, strictly increasing, strictly convex with `ψ'' > 0` on `(0, r_{μ₁}^*)`), strict
  centered monotonicity and strict radial superlevel-mass monotonicity
  `u_k^{μ₂} < u_k^{μ₁} ≤ w_k` in every `d ≥ 1`, explicit nested spherical
  equal-mass bounds `Bball` in every `d ≥ 1`, existence of 1D shifted-CDF
  equal-mass nested bounds `Bcdf` (realized in `GaussianAGRS/RadialMonotonicity.lean`
  via the midpoint offset construction), the shift `0` forced at the centered target, and exact almost-sure termination, survival
  identity, and exact sampling `X_K ~ Q_μ` for every valid covering equal-mass
  bound sequence `B`.
- **`GaussianAGRS.theorem_2_contraction_and_slope` (C2):** Exact centered
  superlevel-ball characterization, initial radius `R₁² = (d/λ) ln(1 + λ) < d`,
  strict geometric squared-radius contraction `R_{k+1}² < (d/(d+2)) R_k²`,
  exponential reference-mass upper bound with contraction rate
  `γ_d = (d/2) ln(1 + 2/d)`, positive asymptotic limit
  `lim_{k→∞} e^{γ_d k} w_k = C_* > 0`, global affine runtime upper bound in
  every `d ≥ 1` and `d = 1` specialization with the integrability of `K`, sharp large-shift asymptotic slope
  `E[K|μ] / D_KL[Q_μ ‖ P] → 1 / γ_d`, strict monotonicity of `1 / γ_d`,
  `1 / γ₁ = 2 / ln 3`, and `1 / γ_d → 1`.
- **`GaussianAGRS.theorem_3_iterated_log_law` (C3):** Deterministic 1D
  crossover index characterization `log*(1/t) - 2 ≤ J(t) ≤ log*(1/t) + 1`,
  uniform two-sided pointwise runtime law
  `log*(1/t) + ‖μ‖² / ((σ² + ρ²) ln 3) - 16 < E[K|μ] < log*(1/t) + ‖μ‖² / ((σ² + ρ²) ln 3) + 7`,
  average-case RCC runtime bounds
  `log*(exp(I₁)) - 16 < E_μ[E[K|μ]] < log*(exp(I₁)) + 8`, divergence of this
  average as `I₁ → ∞`, full ratio
  classification as `D_KL → ∞`, and the small-KL lower barrier
  `lim_{t→1⁻} (1 - t) S₂⁰(t) / D_KL(t) = √(2 / (π e))` with
  `D_KL(t) ~ (1 - t)²` and `S₂⁰(t) ~ √(2 / (π e)) (1 - t)`.
- **`GaussianAGRS.theorem_4_entropy_and_excess_decomposition` (C4):** Uniform
  two-sided 1D `L¹` concentration around `J(t)` (`< 6` below, `< ‖μ‖²/((σ²+ρ²) ln 3) + 5.6`
  above, prior-averaged `< 12.6`), uniform 1D marginal index entropy bound
  `sup H[K] < 4.3` nats, exact three-term fixed-mean (subtracting pointwise KL
  divergence `D_KL[Q_μ ‖ P]`) and four-term Gaussian-prior (subtracting channel
  mutual information `I[X; μ]` and adding `I(K; μ)`) coding-cost excess
  decompositions in every dimension `d ≥ 1` with full summability,
  integrability, nonnegativity, and strict positivity of the survival and
  acceptance excesses, the marginal law `X ~ P` and the closed form of
  `D_KL[Q_μ ‖ P]`, and sharpened 1D ideal bound-mass cost enclosures
  `(-2.2, +5.5)` and combined `(0, +9.8)` around `I₁`.
- **`GaussianAGRS.lemma_5_spherical_mgf_riccati` (L5):** Spherical MGF
  `M_d(z) = E[e^{zT}]`, with `T` the first coordinate of a uniform point on the
  unit sphere, as a power series for every real `z`, its ODE for `z > 0`,
  Riccati ratio `w(x) = x f₂(x)/f₁(x)` (with `f₂/f₁` real-analytic on
  `[0, ∞)`) with `w'(0) = 1/d`,
  `w''(0) = -2/(d²(d+2))`, and `w > 0, w' > 0, w'' < 0` on `(0, ∞)`.
- **`GaussianAGRS.lemma_6_radius_flow_and_concavity` (L6):** Bijective
  real-analytic ball mass `u_d(a, R)`, `C^∞` inverse radius flow
  `∂R/∂a = M_d'(a R)/M_d(a R)`, and squared-radius transfer concavity
  `Φ' > 1, Φ'' < 0` for `0 ≤ a₁ < a₂`.
- **`GaussianAGRS.lemma_7_post_crossover_mass_bounds` (L7):** Strict
  monotonicity of `G_t` and its quadratic lower bound for `0 < y ≤ 1`, 1D scaled recursion
  `y_{k+1} = G_t(y_k)`, crossover location `y_{J(t)} ∈ (1/√2, 2]`, and
  uniform post-crossover mass bounds `(3/20) t 3^{-n/2} < w_{J+n} < (8/5) t 3^{-n/2}`.
- **`GaussianAGRS.lemma_8_coupling_and_level_bounds` (L8):** Exact joint
  accepted-layer coupling `(K̃, X) =_d (K, X_K)` in every `d ≥ 1` and
  universal 1D pre-/post-crossover level bounds.

## Module Architecture

- `GaussianAGRS/Defs.lean` — Core definitions (byte-identical to `Challenge.lean`).
- `GaussianAGRS/GaussianSetup.lean` — Product Gaussian probability instances, closed-form `D_KL` and `I_d`, Householder orthogonal invariance, and scale invariance of `ballMass`.
- `GaussianAGRS/RadialIntegral.lean` — Real Beta integral, `gammaMeasure` convolution, chi-squared radial law of `stdGauss`, entire spherical MGF power series `sphMGF`, and exact radial ball integral formula.
- `GaussianAGRS/SphereMean.lean` — Moments of the first coordinate `T` of a uniform point on the unit sphere, and the identity `sphMGF d z = E[e^{zT}]` (`L5`).
- `GaussianAGRS/SphericalMGF.lean` — Spherical MGF ODE, Riccati monotonicity `w' > 0, w'' < 0`, parametric differentiation, implicit-function smoothness of `stdBallRadius`, transfer-map PDE, and proof of `C1(1)`.
- `GaussianAGRS/RadialMonotonicity.lean` — Layer-cake representation, strict radial monotonicity induction (`C1(2)`), continuity of `(L_k^μ, S_{k+1}^μ)`, nested spherical bounds `Bball` (`C1(3)`), and existence of 1D shifted-CDF bounds `Bcdf` (`C1(4)`, proved via a midpoint-offset witness).
- `GaussianAGRS/Contraction.lean` — Centered radial recursion, strict `d/(d+2)` contraction, exponential mass upper bound, positive limit `C_* > 0`, and proof of `C2(1)`.
- `GaussianAGRS/AlgorithmCore.lean` — Exact infinite-product stopping-time and output-law coupling (`C1(5)`), global affine runtime upper bound (`C2(2)`), second central moment of `ln r_μ`, Chebyshev lower bound, and sharp large-shift slope (`C2(3)`).
- `GaussianAGRS/IteratedLog.lean` — 1D rescaled radius recursion and quadratic lower bound for `0 < y ≤ 1`, `log*` bounds (`C3(1)`), coupling of a Gaussian target draw `Q_μ` with an independent `Unif([0, 1])` draw (combined with geometric level-bound factors), rational log certificates, pointwise and prior-averaged iterated-log laws (`C3(2)–(3)`), ratio classification, and small-KL `t → 1⁻` limit (`C3(4)`).
- `GaussianAGRS/EntropyExcess.lean` — Maximum-entropy geometric bound, uniform prior-averaged 1D `L¹` concentration (`C4(1)`), uniform 1D `sup H[K] < 4.3` (`C4(2)`), exact three-term fixed-mean (pointwise KL) and four-term Gaussian-prior (channel mutual information plus `I(K; μ)`) excess decompositions in all `d ≥ 1` (`C4(3)`), and sharpened 1D ideal bound-mass cost enclosures (`C4(4)`).
- `GaussianAGRS/ChannelFacts.lean` — Range and composition identity of the transfer map (`C1(1)`), forced zero shift of the centered sets (`C1(4)`), divergence of the prior-averaged runtime (`C3(3)`), asymptotics of `D_KL[Q₀ ‖ P]` and `S₂⁰` as `t ↑ 1` (`C3(4)`), peak of the density ratio, marginal law `X ~ P` and convergence of the defining integrals and sums (`C4(3)`), continuity of `μ ↦ E[K|μ]`, and the bounds `I(X_K; K|μ) ≤ H[K|μ]` and `I(K; μ) ≤ H[K]`.
- `GaussianAGRS/Main.lean` — Public exports of the eight compared theorems and lemmas.
- `GaussianAGRS/Sanity.lean` — Named affirmative and negative tests covering all 66 domain definitions and hypothesis-satisfiability witnesses for `C1`–`C4` and `L5`–`L8`.
- `GaussianAGRS/Verify.lean` — `#check` and `#print axioms` verification harness covering explicitly listed declarations in `GaussianAGRS`.
