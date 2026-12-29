# GaussianAGRS: Exact-Mass Gaussian Adaptive Greedy Rejection Sampling: Multivariate Runtime and One-Dimensional Iterated-Logarithm and Entropy Bounds

Unconditional pure-kernel Lean 4 formalization (`v4.35.0`, Mathlib `v4.35.0`, targeted imports) addressing both open questions of Gergely Flamich and Lucas Theis (*Adaptive Greedy Rejection Sampling*, [arXiv:2304.10407v1](https://arxiv.org/abs/2304.10407), IEEE ISIT 2023, Sections IV–V) for one-dimensional exact-mass Gaussian Adaptive Greedy Rejection Sampling (AGRS) — namely: (i) whether nested, covering, equal-mass 1D shifted-CDF proposal sets exist so Algorithm 1 terminates almost surely and samples `Q_μ` exactly (answered affirmatively as an existence theorem in `C1(4)–(5)`, with the library proof in `GaussianAGRS/RadialMonotonicity.lean` supplying a midpoint-offset witness rather than comparing a single fixed rule from the paper); and (ii) whether expected proposal count scales as `O(D_KL[Q_μ ‖ P])` (answered in `C2(2)` by a global affine bound `E[K|μ] ≤ (1/γ_d) D_KL + const`, giving a uniform multiplicative `C(D_0)·D_KL` bound on `{D_KL ≥ D_0}` for every `D_0 > 0` and a scale-dependent `C_{σ,ρ}·D_KL` bound at each fixed `(σ, ρ)`, while `C3(4)` proves a small-KL obstruction as `t → 1⁻` ruling out any uniform `1 + C·D_KL` bound over all `(σ, ρ, μ)`). The formalization also extends correctness and sharp `1 / γ_d` runtime scaling to all dimensions `d ≥ 1`, proves the uniform 1D iterated-logarithm runtime law and uniformly bounded marginal index entropy `sup H[K] < 4.3` nats, and establishes exact three-term fixed-mean and four-term Gaussian-prior excess decompositions in every dimension `d ≥ 1`.

Companion page: https://mathdiscoveries.org/results/arxiv-2304-10407-adaptive-greedy-rejection-sampl-synthesis

> **Status & AI Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent Palomar Comparator verification of `Solution.lean` against `Challenge.lean` will take place in the Palomar submission pipeline after submission.

## Compared Theorems (`Challenge.lean` vs. `Solution.lean`)

All 8 compared declarations (`C1`–`C4` main theorems and `L5`–`L8` core structural lemmas) are unconditional pure-kernel results with zero external hypotheses, zero `sorry` outside `Challenge.lean` stubs, zero `native_decide`, and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only across all explicitly listed `#print axioms` queries in `GaussianAGRS/Verify.lean`:

| Claim | Declaration | Role | Summary |
|---|---|---|---|
| **C1** | `GaussianAGRS.theorem_1_rearrangement_and_correctness` | core | For every `d ≥ 1` and `σ, ρ > 0`: strict convexity of the `d`-dimensional rearrangement transfer map `ψ_{μ₂, μ₁}`, strict radial monotonicity of superlevel measures, explicit nested Borel-measurable equal-mass spherical bounds in `ℝ^d` and 1D shifted-CDF bounds, and almost-sure termination with exact survival probabilities and exact target law `Q_μ` under any covering equal-mass Borel sequence. |
| **C2** | `GaussianAGRS.theorem_2_contraction_and_slope` | core | Exact centered ball characterization, initial squared radius `R₁² = (d/λ) ln(1 + λ) < d`, strict geometric contraction `R_{k+1}² < (d/(d+2)) R_k²`, exponential mass bound with contraction rate `γ_d = (d/2) ln(1 + 2/d)` and positive limit `lim_{k→∞} e^{γ_d k} w_k = C_* > 0`, global affine runtime bounds in `ℝ^d` and `ℝ`, and sharp large-shift slope `E[K|μ]/D_KL[Q_μ ‖ P] → 1/γ_d` strictly decreasing from `2/ln 3` to `1`. |
| **C3** | `GaussianAGRS.theorem_3_iterated_log_law` | core | In 1D exact-mass Gaussian AGRS: crossover index bounds `log*(1/t) - 2 ≤ J(t) ≤ log*(1/t) + 1`, explicit integrability and uniform two-sided pointwise runtime law `log*(1/t) + m²/ln 3 - 16 < E[K|μ] < log*(1/t) + m²/ln 3 + 7`, explicit prior-average integrability and average-case RCC runtime `log*(e^{I}) - 16 < E_μ[E[K|μ]] < log*(e^{I}) + 8`, full asymptotic runtime-to-KL ratio classification as `D_KL → ∞`, and the small-KL lower barrier as `t ↑ 1` ruling out uniform `1 + C D_KL` bounds. |
| **C4** | `GaussianAGRS.theorem_4_entropy_and_excess_decomposition` | core | Explicit inner/outer integrability and uniform 1D `L¹` concentration of `K` around `J(t)`, uniformly bounded marginal Shannon entropy `sup_{σ, ρ > 0} H[K] < 4.3` nats, exact three-term fixed-mean excess decomposition subtracting pointwise KL divergence `D_KL[Q_μ ‖ P]` and exact four-term Gaussian-prior excess decomposition of `H[K] + E[-ln P(B_K)] - I[X; μ]` (adding `I(K; μ)`) in every dimension `d ≥ 1` with explicit summability and integrability, and sharpened 1D ideal bound-mass cost bounds yielding `I < H[K] + E[-ln P(B_K)] < I + 9.8`. |
| **L5** | `GaussianAGRS.lemma_5_spherical_mgf_riccati` | supporting | For every `d ≥ 1`: spherical MGF ODE `M_d''(z) + ((d-1)/z) M_d'(z) = M_d(z)`, Riccati ratio `w(x) = x · f₂(x)/f₁(x)` (with `f₂/f₁` real-analytic on `[0, ∞)`) satisfying `w(z²) = z M_d'(z)/M_d(z)`, `w'(0) = 1/d`, `w''(0) = -2/(d²(d+2))`, `2 x w'(x) = x - (d-2) w(x) - w(x)²`, and `w > 0`, `w' > 0`, `w'' < 0` on `(0, ∞)`. |
| **L6** | `GaussianAGRS.lemma_6_radius_flow_and_concavity` | supporting | For every `d ≥ 1`: `R ↦ u_d(a, R)` is a strictly increasing real-analytic bijection `(0, ∞) → (0, 1)`, its `C^∞` inverse `R(a, u)` satisfies the exact flow `∂R/∂a = M_d'(a R)/M_d(a R)`, and for `0 ≤ a₁ < a₂` the squared-radius transfer map `Φ_{a₂, a₁}` is real-analytic with `Φ' > 1` and `Φ'' < 0`. |
| **L7** | `GaussianAGRS.lemma_7_post_crossover_mass_bounds` | supporting | Strict monotonicity and quadratic lower bound `G_t(y)² ≥ (y²/3)(1 - (2/3) y²)` for the 1D scaled step map `G_t`, scaled recursion `y_{k+1} = G_t(y_k)`, crossover location `y_{J(t)} ∈ (1/√2, 2]`, and uniform post-crossover mass bounds `(3/20) t · 3^{-n/2} < w_{J(t)+n} < (8/5) t · 3^{-n/2}`. |
| **L8** | `GaussianAGRS.lemma_8_coupling_and_level_bounds` | supporting | Exact joint-distribution coupling `(K̃, X) =_d (K, X_K)` under `Q_μ × Unif([0, 1])` in every dimension `d ≥ 1`, universal 1D level bound `L_k^μ < (33/10)/w_{k-1}`, and scaled pre-/post-crossover level bounds `t L_k^μ ≤ 6 · 3^{-(J-k)/2}` (`k ≤ J`) and `t L_k^μ ≤ 13 · 3^{(k-J)_+/2}`. |

## Architecture

- `Challenge.lean`: Self-contained Palomar specification defining the isotropic Gaussian proposal, target, and prior measures, density ratio, decreasing rearrangement, transfer map, centered reference and general Algorithm 1 schedules, 1D shifted-CDF sets, infinite-product law `agrsLaw`, stopping time, output sample, contraction constants, crossover index, iterated logarithm, Shannon entropies, conditional mutual information, ideal cost terms, spherical MGF / radius-flow / scaled-step / accepted-layer coupling definitions, and the 8 compared theorem/lemma stubs `C1`–`C4` and `L5`–`L8`.
- `Solution.lean`: Thin entry point re-exporting the proved library `GaussianAGRS`.
- `GaussianAGRS/Defs.lean`: Core definitions matching `Challenge.lean` identically.
- `GaussianAGRS/GaussianSetup.lean`: Product Gaussian probability instances, closed-form `D_KL` and `I_d`, Householder orthogonal invariance, and scale invariance of `ballMass`.
- `GaussianAGRS/RadialIntegral.lean`: Real Beta integral, `gammaMeasure` convolution, chi-squared radial law of `stdGauss`, entire spherical MGF power series, and exact radial ball integral formula.
- `GaussianAGRS/SphericalMGF.lean`: Spherical MGF ODE, Riccati monotonicity `w' > 0`, `w'' < 0`, parametric differentiation, implicit-function smoothness of the standardized ball radius, transfer-map PDE, and proof of `C1(1)`.
- `GaussianAGRS/RadialMonotonicity.lean`: Layer-cake representation, strict radial monotonicity induction (`C1(2)`), continuity of `(L_k^μ, S_{k+1}^μ)`, nested spherical bounds (`C1(3)`), and existence of 1D shifted-CDF bounds (`C1(4)`, proved via a midpoint-offset witness).
- `GaussianAGRS/Contraction.lean`: Centered radial recursion, strict `d/(d+2)` contraction, exponential mass upper bound, positive limit `C_* > 0`, and proof of `C2(1)`.
- `GaussianAGRS/AlgorithmCore.lean`: Exact infinite-product stopping-time and output-law coupling (`C1(5)`), global affine runtime upper bound (`C2(2)`), second central moment of `ln r_μ`, Chebyshev lower bound, and sharp large-shift slope (`C2(3)`).
- `GaussianAGRS/IteratedLog.lean`: 1D rescaled radius recursion and quadratic lower bound, `log*` bounds (`C3(1)`), coupling of a Gaussian target draw `Q_μ` with an independent `Unif([0, 1])` draw (combined with geometric level-bound factors), rational log certificates, pointwise and prior-averaged iterated-log laws (`C3(2)–(3)`), ratio classification, and small-KL `t → 1⁻` limit (`C3(4)`).
- `GaussianAGRS/EntropyExcess.lean`: Maximum-entropy geometric bound, uniform `L¹` concentration (`C4(1)`), uniform `sup H[K] < 4.3` (`C4(2)`), exact three-term fixed-mean (pointwise KL) and four-term Gaussian-prior (channel mutual information plus `I(K; μ)`) excess decompositions in all `d ≥ 1` (`C4(3)`), and sharpened 1D ideal bound-mass cost enclosures (`C4(4)`).
- `GaussianAGRS/Main.lean`: Public exports of the eight compared theorems and lemmas.
- `GaussianAGRS/Sanity.lean`: Named affirmative and negative unit checks covering all 66 domain definitions and hypothesis-satisfiability witnesses for `C1`–`C4` and `L5`–`L8`.
- `GaussianAGRS/Verify.lean`: Explicit `#check` and `#print axioms` verification harness covering the explicitly listed declarations in `GaussianAGRS/Verify.lean`.

## Prior Work and Antecedents

The following external publication introduces the algorithm and poses the two 1D open questions addressed here (every proof ingredient used in `GaussianAGRS` is proved self-contained in Lean 4):

- Gergely Flamich and Lucas Theis, *Adaptive Greedy Rejection Sampling*, [arXiv:2304.10407v1](https://arxiv.org/abs/2304.10407) (2023), IEEE International Symposium on Information Theory (ISIT 2023), Sections IV–V. Introduces Adaptive Greedy Rejection Sampling (Algorithm 1), proposes the one-dimensional shifted-CDF Gaussian AGRS variant, and poses two open questions on (i) coverage/correctness of 1D shifted-CDF bounds and (ii) `O(D_KL[Q ‖ P])` expected runtime. In this exact-mass Gaussian specialization, `C1(4)–(5)` proves existence of continuous covering equal-mass shifted-CDF bounds and exact sampling (using a midpoint-offset witness in the library proof), `C2(2)` proves a global affine bound and multiplicative KL bounds uniform on `{D_KL ≥ D_0}` (`D_0 > 0`) or at fixed `(σ, ρ)`, and `C3(4)` proves the small-KL obstruction as `t → 1⁻` ruling out a uniform `1 + C·D_KL` bound.

Related channel-simulation, relative-entropy-coding, and quantization literature surveyed in the companion preprint and logged during novelty screening (none of their results are assumed as axioms or external hypotheses in `GaussianAGRS`):

- C. H. Bennett, P. W. Shor, J. A. Smolin, and A. V. Thapliyal, *Entanglement-Assisted Capacity of a Quantum Channel and the Reverse Shannon Theorem*, IEEE Trans. Inf. Theory **48**(10), 2637–2655 (2002), `doi:10.1109/TIT.2002.802612`, [arXiv:quant-ph/0106052](https://arxiv.org/abs/quant-ph/0106052).
- P. Cuff, *Communication Requirements for Generating Correlated Random Variables*, IEEE ISIT 2008, `doi:10.1109/ISIT.2008.4595216`, [arXiv:0805.0065](https://arxiv.org/abs/0805.0065).
- P. Harsha, R. Jain, D. McAllester, and J. Radhakrishnan, *The Communication Complexity of Correlation*, IEEE Trans. Inf. Theory **56**(1), 438–449 (2010), `doi:10.1109/TIT.2009.2034824`.
- C. T. Li and A. El Gamal, *Strong Functional Representation Lemma and Applications to Coding Theorems*, IEEE Trans. Inf. Theory **64**(11), 6967–6978 (2018), [arXiv:1701.02827](https://arxiv.org/abs/1701.02827).
- M. Havasi, R. Peharz, and J. M. Hernández-Lobato, *Minimal Random Code Learning: Getting Bits Back from Compressed Model Parameters*, [arXiv:1810.00440](https://arxiv.org/abs/1810.00440).
- E. Agustsson and L. Theis, *Universally Quantized Neural Compression*, NeurIPS 2020, [arXiv:2006.09952](https://arxiv.org/abs/2006.09952).
- G. Flamich, M. Havasi, and J. M. Hernández-Lobato, *Compressing Images by Encoding Their Latent Representations with Relative Entropy Coding*, [arXiv:2010.01185](https://arxiv.org/abs/2010.01185).
- L. Theis and N. Yosri, *Algorithms for the Communication of Samples*, ICML 2022, [arXiv:2110.12805](https://arxiv.org/abs/2110.12805).
- A. Shah et al., *Optimal Compression of Locally Differentially Private Mechanisms*, [arXiv:2111.00092](https://arxiv.org/abs/2111.00092).
- G. Flamich, S. Markou, and J. M. Hernández-Lobato, *Fast Relative Entropy Coding with A* Coding*, ICML 2022, [arXiv:2201.12857](https://arxiv.org/abs/2201.12857).
- L. Theis et al., *Lossy Compression with Gaussian Diffusion*, [arXiv:2206.08889](https://arxiv.org/abs/2206.08889).
- G. Flamich, *Greedy Poisson Rejection Sampling*, [arXiv:2305.15313](https://arxiv.org/abs/2305.15313).
- *Communication-Efficient Laplace Mechanism for Differential Privacy via Random Quantization*, [arXiv:2309.06982](https://arxiv.org/abs/2309.06982).
- G. Flamich, S. Markou, and J. M. Hernández-Lobato, *Faster Relative Entropy Coding with Greedy Rejection Coding*, NeurIPS 2023, `doi:10.52202/075280-2199`, [arXiv:2309.15746](https://arxiv.org/abs/2309.15746).
- D. Goc and G. Flamich, *On Channel Simulation with Causal Rejection Samplers*, [arXiv:2401.16579](https://arxiv.org/abs/2401.16579).
- S. M. Sriramu and A. B. Wagner, *Optimal Redundancy in Exact Channel Synthesis*, [arXiv:2401.16707](https://arxiv.org/abs/2401.16707).
- C. W. Ling and C. T. Li, *Rejection-Sampled Universal Quantization for Smaller Quantization Errors*, IEEE ISIT 2024, `doi:10.1109/ISIT57864.2024.10619181`, [arXiv:2402.03030](https://arxiv.org/abs/2402.03030).
- G. Flamich and L. Wells, *Some Notes on the Sample Complexity of Approximate Channel Simulation*, [arXiv:2405.04363](https://arxiv.org/abs/2405.04363).
- *Accelerating Relative Entropy Coding with Space Partitioning*, [arXiv:2405.12203](https://arxiv.org/abs/2405.12203).
- S. Kobus, L. Theis, and D. Gündüz, *Gaussian Channel Simulation with Rotated Dithered Quantization*, IEEE ISIT 2024, `doi:10.1109/ISIT57864.2024.10619428`, [arXiv:2407.12970](https://arxiv.org/abs/2407.12970).
- G. Flamich, S. M. Sriramu, and A. B. Wagner, *The Redundancy of Non-Singular Channel Simulation*, [arXiv:2501.14053](https://arxiv.org/abs/2501.14053).
- *Remote Channel Synthesis*, [arXiv:2507.15757](https://arxiv.org/abs/2507.15757).
- *Data Compression with Stochastic Codes*, [arXiv:2602.07635](https://arxiv.org/abs/2602.07635).
- *Singular Relative Entropy Coding with Bits-Back Rejection Sampling*, [arXiv:2604.06055](https://arxiv.org/abs/2604.06055).
- *Rejection Sampling is Optimal for Relative Entropy Coding*, [arXiv:2604.23076](https://arxiv.org/abs/2604.23076).
- D. S. P. Salazar, *Riccati Reductions for Modified Bessel Ratios: Bernstein Positivity, Exact Certificates, and Transfer Obstructions*, [arXiv:2607.05538](https://arxiv.org/abs/2607.05538).
- G. Flamich, *Data Compression with Relative Entropy Coding*, [arXiv:2506.16309](https://arxiv.org/abs/2506.16309).
- *Functional Information, Optimal Channel Simulation and Lossy Source Coding*, [arXiv:2611.20279](https://arxiv.org/abs/2611.20279).
- J. Ziv, *On Universal Quantization*, IEEE Trans. Inf. Theory **31**(3), 344–347 (1985), `doi:10.1109/TIT.1985.1057034`.
- C. T. Li, *Channel Simulation: Theory and Applications to Lossy Compression and Differential Privacy*, Foundations and Trends in Communications and Information Theory **21**(6), 847–1106 (2024), `doi:10.1561/0100000141`.
- *Speculative Sampling via Exponential Races*, `doi:10.18653/v1/2025.findings-acl.936`.

## Build and Verification

```bash
lake build GaussianAGRS Challenge Solution
lake build GaussianAGRS.Sanity GaussianAGRS.Verify
```

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
