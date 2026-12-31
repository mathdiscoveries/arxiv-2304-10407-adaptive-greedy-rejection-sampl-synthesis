# Complete Proof: Multivariate Correctness, Exact Dimension-Dependent Runtime, Uniform Iterated-Logarithm Law, and Bounded Marginal Index Entropy for Gaussian Adaptive Greedy Rejection Sampling

This document proves Theorems 1–4 of `target.md`. The $d = 1$ cases of Theorems 1(4)–(5) and 2(2) address the two open problems of Flamich and Theis (*Adaptive Greedy Rejection Sampling*, arXiv:2304.10407v1, IEEE ISIT 2023, Sections IV–V) for the exact-mass 1D Gaussian AGRS variant, with one-based Algorithm 1, fresh independent product draws and $\kappa^2 = \rho^2(\sigma^2 + \rho^2)/\sigma^2$ as fixed in §1.2 of `target.md`. Section 1 proves Theorem 1, Section 2 Theorem 2, Section 3 Theorem 3 and Section 4 Theorem 4. Theorems 3 and 4 use the crossover index $J(t)$: the geometric contraction of the centered widths after $J(t)$ and the coupling of $(K, X_K)$ with $(X, U)$ bound both $(J(t) - K)_+$ and $(K - J(t))_+$.

The symbol $M_d$ has two uses, separated by section: in Sections 1.2–1.3 (including Lemmas 1.1 and 1.2), $M_d$ denotes the spherical moment generating function $M_d(z)$ defined in (1.2); from the proof of Theorem 1(5) onward (including Sections 2 and 4), $M_d$ denotes the constant $(d/2)^{d/2}/\Gamma(d/2+1)$ of Theorem 2.

---

## Section 1: Normalized Coordinates, Spherical MGF Riccati ODE, and Proof of Theorem 1

Fix an integer dimension $d \ge 1$ and reals $\sigma > 0$, $\rho > 0$, with $v = \sigma^2 + \rho^2$, $s_P = \sqrt{v}$, $\lambda = \sigma^2/\rho^2 > 0$, and $t = \rho/s_P = (1 + \lambda)^{-1/2} \in (0, 1)$.

### 1.1 Scale and Orthogonal Invariance
The dilation $T(x) = x / s_P$ maps $P = \mathcal{N}(0, v I_d)$ to $P' = \mathcal{N}(0, I_d)$ and $Q_\mu = \mathcal{N}(\mu, \rho^2 I_d)$ to $Q'_\mu = \mathcal{N}(m, t^2 I_d)$, where $m = \mu / s_P$. Setting $\tilde{\nu} \coloneqq \nu / s_P = \frac{1+\lambda}{\lambda} m = \frac{\mu s_P}{\sigma^2}$ and $a \coloneqq \|\tilde{\nu}\| = \frac{\|\mu\| s_P}{\sigma^2} \ge 0$, completing the square gives
$$\tilde{r}_\mu(z) \coloneqq r_\mu(s_P z) = (1 + \lambda)^{d/2}\exp\!\left(\frac{\|z\|^2}{2} - \frac{1+\lambda}{2}\|z - m\|^2\right) = r_\mu^* \exp\!\left(-\frac{\lambda}{2}\|z - \tilde{\nu}\|^2\right), \tag{1.1}$$
with $r_\mu^* = (1 + \lambda)^{d/2}\exp\!\left(\frac{\|\mu\|^2}{2\sigma^2}\right) = (1 + \lambda)^{d/2}\exp\!\left(\frac{\lambda}{2(1+\lambda)} a^2\right) > 1$, which is the maximum of $\tilde{r}_\mu$, attained at $z = \tilde{\nu}$ (confirming $\kappa^2 = s_P^2 / \lambda = \frac{\rho^2 v}{\sigma^2}$ in original coordinates). Because $T$ is a bijection with $\frac{dQ'_\mu}{dP'}(z) = r_\mu(s_P z)$, every level $L_k^\mu$, superlevel measure $P(\mathcal{H}_k^\mu)$ and $Q_\mu(\mathcal{H}_k^\mu)$, survival probability $S_k^\mu$, KL divergence, and runtime distribution of $K$ is invariant under $T$. Furthermore, by orthogonal invariance of $\mathcal{N}(0, I_d)$, rotating $\tilde{\nu}$ to $a e_1$ (where $e_1 = (1, 0, \dots, 0) \in \mathbb{R}^d$) leaves $u_\mu(R) = P'(B(\tilde{\nu}, R))$, $r_\mu^\downarrow$, $P(\mathcal{H}_k^\mu)$, $Q_\mu(\mathcal{H}_k^\mu)$, $(L_k^\mu, S_{k+1}^\mu)$, and the law of $K$ unchanged, so they depend on $\mu$ solely through $a = \|\mu\| s_P / \sigma^2 \ge 0$.

Throughout Sections 1–2 we work in normalized coordinates $P = \mathcal{N}(0, I_d)$ (writing $P$ for $P'$, $Q_\mu$ for $Q'_\mu$, and $r_\mu$ for $\tilde{r}_\mu$, restoring general $v$ where needed).

### 1.2 Spherical Moment Generating Function and Riccati Concavity

Let $\Theta \sim \bar{\sigma}_{d-1}$ be uniformly distributed on the unit sphere $S^{d-1} \subset \mathbb{R}^d$ (for $d = 1$, $S^0 = \{-1, +1\}$ with $\bar{\sigma}_0 = \frac{1}{2}(\delta_{-1} + \delta_{+1})$), let $\omega_{d-1} = \frac{2\pi^{d/2}}{\Gamma(d/2)}$ be the surface area of $S^{d-1}$ ($\omega_0 = 2$), and let $T \coloneqq \Theta_1 \in [-1, 1]$ be its first coordinate. Define the spherical moment generating function
$$M_d(z) \coloneqq \mathbb{E}[e^{z T}] = \sum_{n=0}^\infty \frac{\mathbb{E}[T^{2n}]}{(2n)!}\, z^{2n}, \qquad z \in \mathbb{R}, \tag{1.2}$$
where odd moments vanish by the symmetry $T \stackrel{d}{=} -T$. Since $|T| \le 1$, the power series converges everywhere on $\mathbb{R}$, so $M_d$ is an even entire function with $M_d(0) = 1$ and $M_d(z) \ge 1$ for all $z \in \mathbb{R}$.

**Lemma 1.1 (Spherical MGF Differential Equation and Riccati Concavity).**
*For every integer $d \ge 1$:*
1. *$M_d$ satisfies the second-order ODE*
   $$M_d''(z) + \frac{d - 1}{z}\, M_d'(z) = M_d(z) \qquad \forall z > 0. \tag{1.3}$$
2. *Define $w : [0, \infty) \to [0, \infty)$ by $w(0) \coloneqq 0$ and $w(z^2) \coloneqq z\,\frac{M_d'(z)}{M_d(z)}$ for $z > 0$. Then $w$ is real-analytic on $[0, \infty)$, $w(x) = x\,\tilde{w}(x)$ with $\tilde{w}$ real-analytic on $[0, \infty)$ and $\tilde{w}(0) = 1/d$, and $w$ satisfies*
   $$w(0) = 0, \qquad w'(0) = \frac{1}{d} > 0, \qquad w''(0) = -\frac{2}{d^2(d + 2)} < 0, \tag{1.4}$$
   $$2 x\, w'(x) = x - (d - 2) w(x) - w(x)^2 \qquad \forall x \ge 0. \tag{1.5}$$
3. *For every $x > 0$, $w(x) > 0$, $w'(x) > 0$, and $w''(x) < 0$.*

*Proof.*
1. For $d = 1$, $T = \pm 1$ with probability $1/2$ each, so $M_1(z) = \cosh z$ and $M_1''(z) = M_1(z)$, giving (1.3) directly. For $d \ge 2$, the marginal density of $T = \Theta_1$ on $(-1, 1)$ is $p_d(s) = c_d (1 - s^2)^{(d-3)/2}$ where $c_d = \frac{\Gamma(d/2)}{\sqrt{\pi}\,\Gamma((d-1)/2)}$. For any $z > 0$, integrating by parts with $u(s) = (1 - s^2)^{(d-1)/2}$ (which is continuous on $[-1, 1]$, vanishes at $s = \pm 1$ since $(d-1)/2 \ge 1/2 > 0$, and has integrable derivative $u'(s) = -(d-1)s(1-s^2)^{(d-3)/2}$ on $(-1, 1)$) and $dv = e^{zs}\, ds$ gives
   $$\begin{aligned}
   M_d''(z) - M_d(z)
   &= c_d \int_{-1}^1 (s^2 - 1)(1 - s^2)^{(d-3)/2} e^{zs}\, ds
    = -c_d \int_{-1}^1 (1 - s^2)^{(d-1)/2} e^{zs}\, ds \\
   &= -\frac{c_d}{z}\Big[(1 - s^2)^{(d-1)/2} e^{zs}\Big]_{-1}^1 - \frac{c_d(d - 1)}{z} \int_{-1}^1 s(1 - s^2)^{(d-3)/2} e^{zs}\, ds
    = -\frac{d - 1}{z}\, M_d'(z),
   \end{aligned}$$
   establishing (1.3).

2. Define the entire functions $f_1(x) \coloneqq \sum_{n=0}^\infty \frac{\mathbb{E}[T^{2n}]}{(2n)!} x^n$ and $f_2(x) \coloneqq \sum_{n=1}^\infty \frac{\mathbb{E}[T^{2n}]}{(2n-1)!} x^{n-1}$. Since $f_1(x) = M_d(\sqrt{x}) \ge 1$ on $[0, \infty)$, $\tilde{w}(x) \coloneqq f_2(x)/f_1(x)$ is real-analytic on $[0, \infty)$ and $w(x) = x\,\tilde{w}(x)$ satisfies $w(z^2) = z M_d'(z)/M_d(z)$ for all $z \ge 0$.
   To evaluate the first two derivatives at $0$, let $Z \sim \mathcal{N}(0, I_d)$. By radial-angular independence, $Z = \|Z\|\Theta$ with $\|Z\|$ independent of $\Theta$, so $\mathbb{E}[Z_1^2] = 1 = \mathbb{E}[\|Z\|^2]\mathbb{E}[T^2] = d\,\mathbb{E}[T^2]$ gives $\mathbb{E}[T^2] = 1/d$, and $\mathbb{E}[Z_1^4] = 3 = \mathbb{E}[\|Z\|^4]\mathbb{E}[T^4] = d(d+2)\mathbb{E}[T^4]$ gives $\mathbb{E}[T^4] = \frac{3}{d(d+2)}$. Hence
   $$f_1(x) = 1 + \frac{x}{2d} + \mathcal{O}(x^2), \qquad f_2(x) = \frac{1}{d} + \frac{x}{2d(d+2)} + \mathcal{O}(x^2),$$
   so
   $$w(x) = x\,\frac{\frac{1}{d} + \frac{x}{2d(d+2)} + \mathcal{O}(x^2)}{1 + \frac{x}{2d} + \mathcal{O}(x^2)} = \frac{x}{d} - \frac{x^2}{d^2(d+2)} + \mathcal{O}(x^3),$$
   yielding (1.4). For $z > 0$, differentiating $w(z^2) = z M_d'(z)/M_d(z)$ and substituting (1.3) gives
   $$2 z\, w'(z^2) = \frac{M_d'(z) + z M_d''(z)}{M_d(z)} - z\left(\frac{M_d'(z)}{M_d(z)}\right)^2 = \frac{z M_d(z) - (d - 2) M_d'(z)}{M_d(z)} - \frac{w(z^2)^2}{z}.$$
   Multiplying by $z$ and setting $x = z^2 > 0$ gives (1.5), which holds at $x = 0$ by continuity.

3. For any $z > 0$, let $T_z$ be the exponentially tilted random variable on $[-1, 1]$ with law $d\mathbb{P}_{T_z}(s) = \frac{e^{zs}}{M_d(z)}\, d\mathbb{P}_T(s)$. Because $T$ is symmetric and non-degenerate ($\mathbb{P}(T = 0) < 1$), we have $\mathbb{E}[T_z] = \frac{1}{M_d(z)}\mathbb{E}[T\sinh(z T)] > 0$ and $\mathrm{Var}(T_z) > 0$. Since $\frac{M_d'(z)}{M_d(z)} = \mathbb{E}[T_z]$ and $\frac{d}{dz}\left(\frac{M_d'(z)}{M_d(z)}\right) = \mathrm{Var}(T_z)$, it follows that for all $z > 0$:
   $$w(z^2) = z\,\mathbb{E}[T_z] > 0, \qquad 2 z\, w'(z^2) = \frac{d}{dz}\!\left(z\,\frac{M_d'(z)}{M_d(z)}\right) = \mathbb{E}[T_z] + z\,\mathrm{Var}(T_z) > 0,$$
   so $w(x) > 0$ and $w'(x) > 0$ for all $x > 0$.

   Finally, differentiating (1.5) once and twice yields, for all $x > 0$:
   $$2 x\, w''(x) = 1 - \bigl(d + 2 w(x)\bigr) w'(x), \qquad 2 x\, w'''(x) + \bigl(d + 2 + 2 w(x)\bigr) w''(x) = -2\bigl(w'(x)\bigr)^2.$$
   Suppose for contradiction that $\{x > 0 : w''(x) = 0\}$ is nonempty, and let $x_0 \coloneqq \inf\{x > 0 : w''(x) = 0\}$. Because $w''$ is continuous on $[0, \infty)$ and $w''(0) = -\frac{2}{d^2(d+2)} < 0$, we have $x_0 > 0$, $w''(x) < 0$ on $[0, x_0)$, and $w''(x_0) = 0$. Therefore $w'''(x_0) = \lim_{x \uparrow x_0} \frac{w''(x_0) - w''(x)}{x_0 - x} \ge 0$. Yet evaluating the second differentiated identity at $x_0$ gives $2 x_0 w'''(x_0) = -2(w'(x_0))^2 < 0$, a contradiction. Thus $w''(x) < 0$ for all $x \ge 0$. $\square$

### 1.3 Fixed-Mass Radius Flow and Proof of Theorem 1(1)

For $a \in \mathbb{R}$ and $R > 0$, define $u_d(a, R) \coloneqq P(B(a e_1, R))$. Translating $y = x - a e_1$ and passing to polar coordinates $y = r \theta$ ($r \in [0, R]$, $\theta \in S^{d-1}$) gives, using $T \stackrel{d}{=} -T$:
$$u_d(a, R) = \frac{\omega_{d-1}}{(2\pi)^{d/2}} \int_0^R r^{d-1} e^{-(r^2 + a^2)/2} M_d(a r)\, dr. \tag{1.6}$$

**Lemma 1.2 (Exact Radius Flow Equation and Concavity of the Squared-Radius Transfer Map).**
1. *For every $a \in \mathbb{R}$, $R \mapsto u_d(a, R)$ is a strictly increasing $C^\infty$ bijection from $(0, \infty)$ onto $(0, 1)$, and its inverse $(a, u) \mapsto R(a, u)$ is $C^\infty$ on $\mathbb{R} \times (0, 1)$ with*
   $$\frac{\partial R}{\partial a}(a, u) = \frac{M_d'(a R(a, u))}{M_d(a R(a, u))}. \tag{1.7}$$
2. *Define $y(a, u) \coloneqq R(a, u)^2$. For any $0 \le a_1 < a_2$, the squared-radius transfer map $\Phi_{a_2, a_1} : (0, \infty) \to (0, \infty)$ defined by $\Phi_{a_2, a_1}(y_1) \coloneqq y(a_2, u_d(a_1, \sqrt{y_1}))$ is $C^\infty$ and satisfies*
   $$\Phi_{a_2, a_1}'(y_1) > 1 \qquad\text{and}\qquad \Phi_{a_2, a_1}''(y_1) < 0 \qquad \forall y_1 > 0. \tag{1.8}$$

*Proof.*
1. From (1.6), $u_d$ is $C^\infty$ on $\mathbb{R} \times (0, \infty)$, $\lim_{R \downarrow 0} u_d(a, R) = 0$, $\lim_{R \to \infty} u_d(a, R) = 1$, and
   $$\frac{\partial u_d}{\partial R}(a, R) = \frac{\omega_{d-1}}{(2\pi)^{d/2}} R^{d-1} e^{-(R^2 + a^2)/2} M_d(a R) > 0.$$
   For the derivative with respect to $a$, differentiating under the integral sign in (1.6) gives
   $$\frac{\partial u_d}{\partial a}(a, R) = \frac{\omega_{d-1}}{(2\pi)^{d/2}} e^{-a^2/2} \int_0^R r^{d-1} e^{-r^2/2}\bigl(r M_d'(a r) - a M_d(a r)\bigr)\, dr.$$
   For $a \neq 0$, using (1.3) in the form $a M_d(ar) = a M_d''(ar) + \frac{d-1}{r} M_d'(ar)$, a direct differentiation confirms the exact antiderivative
   $$\frac{d}{dr}\!\left[-r^{d-1} e^{-r^2/2} M_d'(a r)\right] = r^{d-1} e^{-r^2/2}\bigl(r M_d'(a r) - a M_d(a r)\bigr).$$
   Because $M_d'(0) = 0$, the boundary term $-r^{d-1} e^{-r^2/2} M_d'(ar)$ vanishes as $r \downarrow 0$ for every $d \ge 1$ (including $d = 1$), yielding
   $$\frac{\partial u_d}{\partial a}(a, R) = -\frac{\omega_{d-1}}{(2\pi)^{d/2}} R^{d-1} e^{-(R^2 + a^2)/2} M_d'(a R),$$
   which also holds at $a = 0$ since both sides vanish. By the Implicit Function Theorem, $(a, u) \mapsto R(a, u)$ is $C^\infty$ on $\mathbb{R} \times (0, 1)$ and $\frac{\partial R}{\partial a} = -\frac{\partial u_d/\partial a}{\partial u_d/\partial R} = \frac{M_d'(a R)}{M_d(a R)}$.

2. Define $v(a, y) \coloneqq 2 a y\,\tilde{w}(a^2 y)$ on $\mathbb{R} \times (0, \infty)$, where $\tilde{w}$ is the real-analytic function from Lemma 1.1(2). Then $v$ is $C^\infty$ on $\mathbb{R} \times (0, \infty)$, with $v(a, y) = \frac{2}{a} w(a^2 y)$ for $a > 0$ and $v(0, y) = 0$. By (1.7),
   $$\frac{\partial y}{\partial a}(a, u) = 2 R\,\frac{M_d'(a R)}{M_d(a R)} = v(a, y(a, u)) \qquad \forall (a, u) \in \mathbb{R} \times (0, 1).$$
   For every $a > 0$ and $y > 0$, Lemma 1.1(3) gives
   $$v_y(a, y) = 2 a\, w'(a^2 y) > 0, \qquad v_{yy}(a, y) = 2 a^3\, w''(a^2 y) < 0,$$
   while $v_y(0, y) = v_{yy}(0, y) = 0$ continuously at $a = 0$.
   Now fix $0 \le a_1 < a_2$ and set $\tilde{y}(a, y_1) \coloneqq y(a, u_d(a_1, \sqrt{y_1}))$, which is $C^\infty$ on $[a_1, a_2] \times (0, \infty)$ with $\tilde{y}(a_1, y_1) = y_1$, $\tilde{y}(a_2, y_1) = \Phi_{a_2, a_1}(y_1)$, and $\partial_a \tilde{y}(a, y_1) = v(a, \tilde{y}(a, y_1))$. Fix $y_1 > 0$ and set $J(a) \coloneqq \partial_{y_1} \tilde{y}(a, y_1)$ and $K(a) \coloneqq \partial_{y_1}^2 \tilde{y}(a, y_1)$. By Clairaut's theorem:
   - $J'(a) = v_y(a, \tilde{y}(a, y_1)) J(a)$ with $J(a_1) = 1$, hence
     $$J(a) = \exp\!\left(\int_{a_1}^a v_y(s, \tilde{y}(s, y_1))\, ds\right) > 1 \qquad \forall a \in (a_1, a_2],$$
     giving $\Phi_{a_2, a_1}'(y_1) = J(a_2) > 1$.
   - $K'(a) = v_y(a, \tilde{y}(a, y_1)) K(a) + v_{yy}(a, \tilde{y}(a, y_1)) J(a)^2$ with $K(a_1) = 0$. Dividing by the integrating factor $J(a) > 0$ yields
     $$\frac{d}{da}\!\left(\frac{K(a)}{J(a)}\right) = \frac{K'(a) J(a) - K(a) J'(a)}{J(a)^2} = v_{yy}(a, \tilde{y}(a, y_1)) J(a) < 0 \qquad \forall a \in (a_1, a_2].$$
     Integrating from $a_1$ to $a_2$ gives $\Phi_{a_2, a_1}''(y_1) = K(a_2) = J(a_2)\int_{a_1}^{a_2} v_{yy}(a, \tilde{y}(a, y_1)) J(a)\, da < 0$. $\square$

**Proof of Theorem 1(1).**
Let $0 \le \|\mu_1\| < \|\mu_2\|$, so $0 \le a_1 < a_2$ where $a_i = \|\mu_i\| s_P / \sigma^2$. Set $\alpha \coloneqq \lambda / 2 > 0$. By definition, $r_{\mu_i}^\downarrow(u) = r_{\mu_i}^* \exp(-\alpha\, y(a_i, u))$ is a strictly decreasing $C^\infty$ bijection from $(0, 1)$ onto $(0, r_{\mu_i}^*)$. For any $x \in (0, r_{\mu_1}^*)$, let $u \coloneqq (r_{\mu_1}^\downarrow)^{-1}(x) \in (0, 1)$ and $y_1(x) \coloneqq y(a_1, u) = -\frac{1}{\alpha}\ln(x / r_{\mu_1}^*) > 0$. Then $y(a_2, u) = \Phi_{a_2, a_1}(y_1(x))$, so
$$\psi_{\mu_2, \mu_1}(x) = r_{\mu_2}^* \exp\!\left(-\alpha\,\Phi_{a_2, a_1}(y_1(x))\right).$$
Using $y_1'(x) = -\frac{1}{\alpha x}$ and $y_1''(x) = \frac{1}{\alpha x^2}$, differentiating twice gives
$$\psi_{\mu_2, \mu_1}'(x) = \psi_{\mu_2, \mu_1}(x)\,\frac{\Phi_{a_2, a_1}'(y_1(x))}{x} > 0,$$
$$\psi_{\mu_2, \mu_1}''(x) = \frac{\psi_{\mu_2, \mu_1}(x)}{x^2}\!\left[\Phi_{a_2, a_1}'(y_1(x))\bigl(\Phi_{a_2, a_1}'(y_1(x)) - 1\bigr) - \frac{1}{\alpha}\,\Phi_{a_2, a_1}''(y_1(x))\right] > 0$$
for all $x \in (0, r_{\mu_1}^*)$, since $\Phi_{a_2, a_1}' > 1$, $\Phi_{a_2, a_1}'' < 0$, and $\alpha > 0$ by Lemma 1.2(2). $\square$

### 1.4 Layer-Cake Representation and Proof of Theorem 1(2)–(5)

**Lemma 1.3 (Layer-Cake Representation of Superlevel Sets).**
*For any $\mu \in \mathbb{R}^d$ and any $L \in [0, r_\mu^*)$, let $u \coloneqq P(\mathcal{H}_\mu(L)) \in (0, 1]$ (with $u = 1$ for $L = 0$, and $u = (r_\mu^\downarrow)^{-1}(L) \in (0, 1)$ for $L \in (0, r_\mu^*)$). Then*
$$Q_\mu(\mathcal{H}_\mu(L)) = \int_0^u r_\mu^\downarrow(s)\, ds, \qquad Q_\mu(\mathcal{H}_\mu(L)) - L\, P(\mathcal{H}_\mu(L)) = \int_0^u \bigl(r_\mu^\downarrow(s) - L\bigr)\, ds > 0. \tag{1.9}$$

*Proof.* Let $Z \sim P = \mathcal{N}(0, I_d)$ and set $U \coloneqq u_d(a, \|Z - \tilde{\nu}\|) \in [0, 1)$. For every $u \in (0, 1)$, $\mathbb{P}(U \le u) = \mathbb{P}(\|Z - \tilde{\nu}\| \le R(a, u)) = u_d(a, R(a, u)) = u$, so $U \sim \mathrm{Unif}(0, 1)$, and by (1.1), $r_\mu(Z) = r_\mu^\downarrow(U)$ almost surely. For $L \in (0, r_\mu^*)$, $r_\mu(Z) \ge L \iff U \le u$ a.s., whence $Q_\mu(\mathcal{H}_\mu(L)) = \mathbb{E}[r_\mu(Z)\mathbf{1}_{\{r_\mu(Z) \ge L\}}] = \mathbb{E}[r_\mu^\downarrow(U)\mathbf{1}_{\{U \le u\}}] = \int_0^u r_\mu^\downarrow(s)\, ds$. For $L = 0$, $\mathcal{H}_\mu(0) = \mathbb{R}^d$, $u = 1$, and $\int_0^1 r_\mu^\downarrow(s)\, ds = \mathbb{E}[r_\mu(Z)] = 1 = Q_\mu(\mathbb{R}^d)$. Subtracting $L u = \int_0^u L\, ds$ yields (1.9), which is strictly positive because $r_\mu^\downarrow(s) > r_\mu^\downarrow(u) = L$ on $(0, u)$ (and $r_\mu^\downarrow(s) > 0 = L$ on $(0, 1)$ when $L = 0$). $\square$

**Proof of Theorem 1(2).**
First consider the centered reference sequence ($\mu = 0$). At $k = 0$: $L_0^0 = 0 < r_0^*$, $w_0 = 1$, $S_1^0 = 1 > 0$. Inductively, for $k \ge 1$, assuming $0 \le L_{k-1}^0 < r_0^*$, $w_{k-1} = P(\mathcal{H}_{k-1}^0) \in (0, 1]$, and $S_k^0 = \int_0^{w_{k-1}}(r_0^\downarrow(s) - L_{k-1}^0)\, ds > 0$:
$$L_k^0 = L_{k-1}^0 + \frac{S_k^0}{w_{k-1}} = \frac{1}{w_{k-1}}\int_0^{w_{k-1}} r_0^\downarrow(s)\, ds.$$
Since $r_0^\downarrow$ is continuous and strictly decreasing on $(0, w_{k-1})$ with $r_0^\downarrow(0^+) = r_0^*$ and $r_0^\downarrow(s) > L_{k-1}^0$ on $(0, w_{k-1})$, we have $L_{k-1}^0 < L_k^0 < r_0^*$. Thus $w_k = (r_0^\downarrow)^{-1}(L_k^0)$ satisfies $0 < w_k < w_{k-1}$, and Lemma 1.3 gives $S_{k+1}^0 > 0$.

Next we prove by induction on $k \ge 0$ that for EVERY $\mu, \mu_1, \mu_2 \in \mathbb{R}^d$ with $0 \le \|\mu_1\| < \|\mu_2\|$:
1. $0 \le L_k^\mu < r_\mu^*$ (with $L_k^\mu > 0$ for $k \ge 1$), $0 < u_k^\mu \coloneqq P(\mathcal{H}_k^\mu) \le w_k$, and $S_{k+1}^\mu > 0$;
2. $L_k^{\mu_2} \ge \psi_{\mu_2, \mu_1}(L_k^{\mu_1})$ (extended continuously by $\psi_{\mu_2, \mu_1}(0) \coloneqq 0$), strictly for all $k \ge 1$, equivalently $u_k^{\mu_2} < u_k^{\mu_1}$ for all $k \ge 1$.

At $k = 0$, $L_0^\mu = 0 < r_\mu^*$, $u_0^\mu = 1 = w_0$, $S_1^\mu = 1 > 0$, and $L_0^{\mu_2} = 0 = \psi_{\mu_2, \mu_1}(L_0^{\mu_1})$. Now let $k \ge 1$ and assume the claims hold at $k - 1$.
- *Upper bound $L_k^\mu < r_\mu^*$:* For any $\mu \in \mathbb{R}^d$, since $u_{k-1}^\mu \le w_{k-1}$ and $r_\mu^\downarrow(s) < r_\mu^*$ on $(0, 1)$, Lemma 1.3 gives
  $$S_k^\mu = \int_0^{u_{k-1}^\mu}\bigl(r_\mu^\downarrow(s) - L_{k-1}^\mu\bigr)\, ds < \bigl(r_\mu^* - L_{k-1}^\mu\bigr) u_{k-1}^\mu \le \bigl(r_\mu^* - L_{k-1}^\mu\bigr) w_{k-1}.$$
  Dividing by $w_{k-1} > 0$ yields $0 \le L_{k-1}^\mu < L_k^\mu = L_{k-1}^\mu + S_k^\mu / w_{k-1} < r_\mu^*$, hence $u_k^\mu = (r_\mu^\downarrow)^{-1}(L_k^\mu) \in (0, 1)$ and $S_{k+1}^\mu > 0$ by Lemma 1.3.
- *Strict radial monotonicity $u_k^{\mu_2} < u_k^{\mu_1}$:* Write $\psi \coloneqq \psi_{\mu_2, \mu_1}$. Because $u_{k-1}^{\mu_i} \le w_{k-1}$ and $r_{\mu_i}^\downarrow(s) \ge L_{k-1}^{\mu_i} \iff s \le u_{k-1}^{\mu_i}$ for $s \in (0, w_{k-1})$,
  $$L_k^{\mu_i} = L_{k-1}^{\mu_i} + \frac{1}{w_{k-1}}\int_0^{u_{k-1}^{\mu_i}}\bigl(r_{\mu_i}^\downarrow(s) - L_{k-1}^{\mu_i}\bigr)\, ds = \frac{1}{w_{k-1}}\int_0^{w_{k-1}} \max\!\bigl(r_{\mu_i}^\downarrow(s),\, L_{k-1}^{\mu_i}\bigr)\, ds \qquad (i = 1, 2).$$
  Because $\psi$ is strictly increasing on $[0, r_{\mu_1}^*)$ with $\psi(r_{\mu_1}^\downarrow(s)) = r_{\mu_2}^\downarrow(s)$ and $L_{k-1}^{\mu_2} \ge \psi(L_{k-1}^{\mu_1})$, for every $s \in (0, w_{k-1})$ we have
  $$\max\!\bigl(r_{\mu_2}^\downarrow(s),\, L_{k-1}^{\mu_2}\bigr) \ge \max\!\bigl(\psi(r_{\mu_1}^\downarrow(s)),\, \psi(L_{k-1}^{\mu_1})\bigr) = \psi\!\bigl(Y(s)\bigr),$$
  where $Y(s) \coloneqq \max(r_{\mu_1}^\downarrow(s), L_{k-1}^{\mu_1}) \in (0, r_{\mu_1}^*)$. Note that $m_0 \coloneqq \frac{1}{w_{k-1}}\int_0^{w_{k-1}} Y(s)\, ds = L_k^{\mu_1} \in (0, r_{\mu_1}^*)$, and $Y(s) = r_{\mu_1}^\downarrow(s)$ is strictly decreasing on $(0, u_{k-1}^{\mu_1})$ with $u_{k-1}^{\mu_1} > 0$, so $\{s \in (0, w_{k-1}) : Y(s) \neq m_0\}$ has positive Lebesgue measure. By Theorem 1(1), $\psi$ is $C^2$ with $\psi'' > 0$ on $(0, r_{\mu_1}^*)$, so $\psi(y) > \psi(m_0) + \psi'(m_0)(y - m_0)$ for all $y \in (0, r_{\mu_1}^*) \setminus \{m_0\}$. Integrating over $(0, w_{k-1})$ (noting both $\psi(Y(s)) \le r_{\mu_2}^\downarrow(s) + L_{k-1}^{\mu_2}$ and $Y(s)$ are integrable) yields
  $$L_k^{\mu_2} \ge \frac{1}{w_{k-1}}\int_0^{w_{k-1}} \psi(Y(s))\, ds > \psi(m_0) = \psi(L_k^{\mu_1}) = r_{\mu_2}^\downarrow(u_k^{\mu_1}).$$
  Applying the strictly decreasing bijection $(r_{\mu_2}^\downarrow)^{-1}$ gives $u_k^{\mu_2} < u_k^{\mu_1}$. Specializing to $\mu_1 = 0$ also establishes $u_k^\mu < w_k$ for every $\mu \neq 0$, completing the induction and proving Theorem 1(2). $\square$

**Continuity of $(L_k^\mu, S_{k+1}^\mu, R_k^\mu)$ in every dimension $d \ge 1$.**
For any $d \ge 1$, induction on $k \ge 0$ shows that $\mu \mapsto L_k^\mu$, $\mu \mapsto S_{k+1}^\mu$, and (for $k \ge 1$) the normalized superlevel radius $\tilde{R}_k^\mu \coloneqq \sqrt{\frac{2}{\lambda}\ln(r_\mu^* / L_k^\mu)} > 0$ are continuous on $\mathbb{R}^d$: at $k = 0$, $L_0^\mu = 0$ and $S_1^\mu = 1$ are constant; given continuity of $L_{k-1}^\mu$ and $S_k^\mu$, $L_k^\mu = L_{k-1}^\mu + S_k^\mu / w_{k-1}$ is continuous with $0 < L_k^\mu < r_\mu^*$ by Theorem 1(2), so $\tilde{R}_k^\mu$ is continuous in $\mu$. Writing $X = m + t Z$ ($Z \sim \mathcal{N}(0, I_d)$) in normalized coordinates, $\|X - \tilde{\nu}\| \le \tilde{R}_k^\mu \iff \|Z - t\tilde{\nu}\| \le \sqrt{1+\lambda}\,\tilde{R}_k^\mu$ (as $\tilde{\nu} - m = t^2\tilde{\nu}$ and $t = (1+\lambda)^{-1/2}$), so
$$P(\mathcal{H}_k^\mu) = u_d(a, \tilde{R}_k^\mu), \qquad Q_\mu(\mathcal{H}_k^\mu) = u_d\!\left(\frac{a}{\sqrt{1+\lambda}},\, \sqrt{1+\lambda}\,\tilde{R}_k^\mu\right),$$
where $a = \|\mu\| s_P / \sigma^2 \ge 0$ is continuous in $\mu$ and $u_d$ is $C^\infty$ on $\mathbb{R} \times (0, \infty)$ by Lemma 1.2(1). Hence $P(\mathcal{H}_k^\mu)$, $Q_\mu(\mathcal{H}_k^\mu)$, $S_{k+1}^\mu = Q_\mu(\mathcal{H}_k^\mu) - L_k^\mu P(\mathcal{H}_k^\mu)$, and $p_k(\mu) = S_k^\mu - S_{k+1}^\mu$ are continuous on $\mathbb{R}^d$ for every $k \ge 1$ and $d \ge 1$.

**Proof of Theorem 1(3).**
Fix $\mu \in \mathbb{R}^d$ (returning to original scale $v = \sigma^2 + \rho^2$). Set $B_1^{\mathrm{ball}}(\mu) = \mathbb{R}^d = \mathcal{H}_0^\mu$. For each $k \ge 2$, $R \mapsto P(B(\nu, R)) = u_d(a, R / s_P)$ is strictly increasing and $C^\infty$ from $(0, \infty)$ onto $(0, 1)$, so $\tilde{R}_k(\mu) = s_P\, R(a, w_{k-1})$ is uniquely defined and continuous in $\mu$ (since $a = \|\mu\| s_P / \sigma^2$ is continuous in $\mu$ and $R(\cdot, w_{k-1})$ is $C^\infty$). Since $w_1 > w_2 > \cdots > 0$, strict monotonicity gives $\tilde{R}_k(\mu) < \tilde{R}_{k-1}(\mu)$ for all $k \ge 3$, so $B_k^{\mathrm{ball}}(\mu) \subsetneq B_{k-1}^{\mathrm{ball}}(\mu)$ for all $k \ge 2$. For $k \ge 2$, $\mathcal{H}_{k-1}^\mu = B(\nu, R_{k-1}^\mu)$ is concentric with $B_k^{\mathrm{ball}}(\mu) = B(\nu, \tilde{R}_k(\mu))$ and satisfies $P(B(\nu, R_{k-1}^\mu)) = P(\mathcal{H}_{k-1}^\mu) \le w_{k-1} = P(B(\nu, \tilde{R}_k(\mu)))$ (strictly for $\mu \neq 0$) by Part 2, so $R_{k-1}^\mu \le \tilde{R}_k(\mu)$ (strictly for $\mu \neq 0$), giving $\mathcal{H}_{k-1}^\mu \subseteq B_k^{\mathrm{ball}}(\mu)$ for all $k \ge 1$. Finally, $\{(\mu, x) : x \in B_1^{\mathrm{ball}}(\mu)\} = \mathbb{R}^d \times \mathbb{R}^d$ and $\{(\mu, x) : \|x - \frac{v}{\sigma^2}\mu\| \le \tilde{R}_k(\mu)\}$ ($k \ge 2$) are closed in $\mathbb{R}^d \times \mathbb{R}^d$ by continuity of $\tilde{R}_k(\mu)$, hence Borel-measurable. $\square$

**Proof of Theorem 1(4).**
Set $d = 1$ and $c_1(\mu) \coloneqq 0$ so $B_1^{\mathrm{cdf}}(\mu) = \mathbb{R}$ and $W_1(\mu) \coloneqq \Phi_P(B_1^{\mathrm{cdf}}(\mu)) = (0, 1)$. By the continuity induction established above, for each $k \ge 2$, the superlevel radius $R_{k-1}^\mu = s_P \tilde{R}_{k-1}^\mu = \kappa\sqrt{2\ln(r_\mu^* / L_{k-1}^\mu)} > 0$ is continuous in $\mu$. Hence $\Phi_P(\mathcal{H}_{k-1}^0) = \left[\frac{1 - w_{k-1}}{2}, \frac{1 + w_{k-1}}{2}\right] \subset (0, 1)$ and $I_{k-1}(\mu) \coloneqq \Phi_P(\mathcal{H}_{k-1}^\mu) = [p_{k-1}(\mu), q_{k-1}(\mu)] \subset (0, 1)$ is a compact interval whose endpoints $p_{k-1}(\mu) = \Phi_P(\nu - R_{k-1}^\mu)$ and $q_{k-1}(\mu) = \Phi_P(\nu + R_{k-1}^\mu)$ depend continuously on $\mu$, with length $q_{k-1}(\mu) - p_{k-1}(\mu) = u_{k-1}^\mu \le w_{k-1}$ (strict for $\mu \neq 0$) and $I_k(\mu) \subsetneq I_{k-1}(\mu)$.

Construct $W_k(\mu) = [\ell_k(\mu), \ell_k(\mu) + w_{k-1}] \subset (0, 1)$ inductively by the midpoint rule:
- For $k = 2$: define $\ell_2(\mu) \coloneqq \frac{1}{2}\bigl(\max(0, q_1(\mu) - w_1) + \min(p_1(\mu), 1 - w_1)\bigr)$. Because $0 < p_1(\mu) < q_1(\mu) < 1$ and $q_1(\mu) - p_1(\mu) \le w_1 < 1$, we have $\max(0, q_1(\mu) - w_1) \le \min(p_1(\mu), 1 - w_1)$, with equality if and only if $\mu = 0$ (where $p_1(0) = \frac{1-w_1}{2}$ and $q_1(0) = \frac{1+w_1}{2}$, giving $\ell_2(0) = \frac{1-w_1}{2}$). When $\mu \neq 0$, the strict inequalities $0 < p_1(\mu)$, $0 < 1 - w_1$, $q_1(\mu) - w_1 < p_1(\mu)$, and $q_1(\mu) - w_1 < 1 - w_1$ give $0 < \ell_2(\mu) < \ell_2(\mu) + w_1 < 1$ and $I_1(\mu) \subseteq W_2(\mu) \subset (0, 1)$.
- For $k \ge 3$: given $W_{k-1}(\mu) = [\ell_{k-1}(\mu), r_{k-1}(\mu)] \subset (0, 1)$ with $r_{k-1}(\mu) = \ell_{k-1}(\mu) + w_{k-2}$ and $I_{k-2}(\mu) \subseteq W_{k-1}(\mu)$, define
  $$\ell_k(\mu) \coloneqq \frac{1}{2}\bigl(\max(\ell_{k-1}(\mu),\, q_{k-1}(\mu) - w_{k-1}) + \min(p_{k-1}(\mu),\, r_{k-1}(\mu) - w_{k-1})\bigr).$$
  The four inequalities $\ell_{k-1} \le p_{k-1}$ (as $I_{k-1} \subset I_{k-2} \subseteq W_{k-1}$), $\ell_{k-1} < r_{k-1} - w_{k-1}$ (as $w_{k-1} < w_{k-2}$), $q_{k-1} - w_{k-1} \le p_{k-1}$ (as $u_{k-1}^\mu \le w_{k-1}$), and $q_{k-1} - w_{k-1} \le r_{k-1} - w_{k-1}$ (as $q_{k-1} \le r_{k-1}$) ensure $\max(\ell_{k-1}, q_{k-1} - w_{k-1}) \le \min(p_{k-1}, r_{k-1} - w_{k-1})$, so $I_{k-1}(\mu) \subseteq W_k(\mu) \subseteq W_{k-1}(\mu) \subset (0, 1)$. At $\mu = 0$, $p_{k-1}(0) = \frac{1-w_{k-1}}{2}$ and $q_{k-1}(0) = \frac{1+w_{k-1}}{2}$ force $\ell_k(0) = \frac{1-w_{k-1}}{2}$.

Setting $c_k(\mu) \coloneqq \ell_k(\mu) - \frac{1 - w_{k-1}}{2}$ for $k \ge 2$ gives $c_k(\mu)$ continuous in $\mu$, $c_k(0) = 0$, $c_k(\mu) + \Phi_P(\mathcal{H}_{k-1}^0) = W_k(\mu) \subset (0, 1)$, and $B_k^{\mathrm{cdf}}(\mu) \coloneqq \Phi_P^{-1}(W_k(\mu))$ satisfies $P(B_k^{\mathrm{cdf}}(\mu)) = w_{k-1}$, $\mathcal{H}_{k-1}^\mu \subseteq B_k^{\mathrm{cdf}}(\mu)$ for all $k \ge 1$, and $B_k^{\mathrm{cdf}}(\mu) \subseteq B_{k-1}^{\mathrm{cdf}}(\mu)$ for all $k \ge 2$. Since $\{(\mu, x) : \ell_k(\mu) \le \Phi_P(x) \le \ell_k(\mu) + w_{k-1}\}$ is closed in $\mathbb{R} \times \mathbb{R}$ for $k \ge 2$ (and $\mathbb{R} \times \mathbb{R}$ for $k = 1$), $(B_k^{\mathrm{cdf}}(\mu))_{k \ge 1}$ is Borel-measurable in $(\mu, x)$. $\square$

**The centered shift is forced to be zero (§1.2(2) of `target.md`).**
Let $d = 1$, $j \ge 0$ and $c \in \mathbb{R}$, and suppose that $\mathcal{H}_j^0 \subseteq \Phi_P^{-1}(c + \Phi_P(\mathcal{H}_j^0))$. Applying $\Phi_P$ gives $\Phi_P(\mathcal{H}_j^0) \subseteq c + \Phi_P(\mathcal{H}_j^0)$. The set $\Phi_P(\mathcal{H}_j^0)$ is an interval with finite end points $p < q$: it is $(0, 1)$ for $j = 0$ and $\left[\frac{1 - w_j}{2}, \frac{1 + w_j}{2}\right]$ for $j \ge 1$. The inclusion gives $p + c \le p$ and $q \le q + c$, so $c = 0$. As $\Phi_P$ is injective, the translate $\Phi_P^{-1}(0 + \Phi_P(\mathcal{H}_j^0))$ is then $\mathcal{H}_j^0$ itself. $\square$

**Proof of Theorem 1(5).**
Let $(B_k)_{k \ge 1}$ be ANY sequence of Borel sets in $\mathbb{R}^d$ with $P(B_k) = w_{k-1}$ and $\mathcal{H}_{k-1}^\mu \subseteq B_k$ for all $k \ge 1$. Since $P(B_k) = w_{k-1}$, the recursion $L_k = L_{k-1} + S_k/P(B_k)$ of Algorithm 1 has the starting values and the steps of the recursion for $(L_k^\mu, S_{k+1}^\mu)$, so by induction on $k$ the levels and survival masses of Algorithm 1 are $L_k^\mu$ and $S_{k+1}^\mu$ for all $k \ge 0$. Because $(X_k, U_k) \sim P|_{B_k} \otimes \mathrm{Unif}([0, 1])$ is mutually independent across $k \ge 1$, we prove by induction on $k \ge 0$ that for every Borel set $A \subseteq \mathbb{R}^d$:
$$\mathbb{P}[K \ge k + 1] = S_{k+1}^\mu \quad\text{and}\quad \Delta_k(A) \coloneqq Q_\mu(A) - \mathbb{P}[K \le k,\, X_K \in A] = Q_\mu(\mathcal{H}_k^\mu \cap A) - L_k^\mu P(\mathcal{H}_k^\mu \cap A). \tag{1.10}$$
At $k = 0$, $\mathbb{P}[K \ge 1] = 1 = S_1^\mu$ and $\Delta_0(A) = Q_\mu(A) = Q_\mu(\mathcal{H}_0^\mu \cap A) - 0 \cdot P(\mathcal{H}_0^\mu \cap A)$. Assume (1.10) holds at $k - 1$ ($k \ge 1$). Since $S_k^\mu > 0$, $(X_k, U_k)$ is independent of $\{K \ge k\}$ with $U_k \perp X_k$, $\beta_k^\mu(x) \in [0, 1]$ gives $\mathbb{P}[U_k \le \beta_k^\mu(x)] = \beta_k^\mu(x)$, and $\mathcal{H}_k^\mu \subseteq \mathcal{H}_{k-1}^\mu \subseteq B_k$, the sub-probability density of $(K = k, X_k)$ with respect to $P$ is
$$\alpha_k^\mu(x) \coloneqq \frac{d\mathbb{P}(K=k,\,X_k\in\cdot)}{dP}(x) = S_k^\mu \cdot \frac{\mathbf{1}_{B_k}(x)}{w_{k-1}}\,\beta_k^\mu(x) = \mathbf{1}_{\mathcal{H}_{k-1}^\mu}(x)\,\min\!\left(r_\mu(x) - L_{k-1}^\mu,\, \frac{S_k^\mu}{w_{k-1}}\right), \tag{1.11}$$
using that $\beta_k^\mu(x) = 0$ for $x \notin \mathcal{H}_{k-1}^\mu$ and $\mathcal{H}_{k-1}^\mu \subseteq B_k$. Since $L_k^\mu - L_{k-1}^\mu = S_k^\mu / w_{k-1}$ and $\{x : r_\mu(x) = L_k^\mu\}$ is a sphere of $P$-measure $0$, integrating (1.11) over $A$ yields
$$\begin{aligned}
\mathbb{P}[K = k,\, X_k \in A]
&= \int_{(\mathcal{H}_{k-1}^\mu \setminus \mathcal{H}_k^\mu) \cap A} (r_\mu(x) - L_{k-1}^\mu)\, dP(x) + \int_{\mathcal{H}_k^\mu \cap A} (L_k^\mu - L_{k-1}^\mu)\, dP(x) \\
&= \Delta_{k-1}(A) - \bigl(Q_\mu(\mathcal{H}_k^\mu \cap A) - L_k^\mu P(\mathcal{H}_k^\mu \cap A)\bigr).
\end{aligned}$$
Adding to $\mathbb{P}[K \le k - 1, X_K \in A] = Q_\mu(A) - \Delta_{k-1}(A)$ yields the second identity of (1.10), and taking $A = \mathbb{R}^d$ yields $\mathbb{P}[K \ge k + 1] = 1 - \mathbb{P}[K \le k] = S_{k+1}^\mu$.

Finally, by Theorem 2(1) below (whose proof uses only the centered sequence $(w_k)$ already established in Theorem 1(2)), $w_k < M_d\, e^{-\gamma_d (k-1)} \to 0$ as $k \to \infty$. For every Borel set $A \subseteq \mathbb{R}^d$, $0 \le \Delta_k(A) \le \Delta_k(\mathbb{R}^d) = S_{k+1}^\mu \le Q_\mu(\mathcal{H}_k^\mu) \le r_\mu^* P(\mathcal{H}_k^\mu) \le r_\mu^* w_k \to 0$. Hence $\mathbb{P}[K < \infty] = 1 - \lim_{k\to\infty} S_{k+1}^\mu = 1$ and $\mathbb{P}[X_K \in A] = \lim_{k\to\infty} \mathbb{P}[K \le k, X_K \in A] = Q_\mu(A)$, so $X_K \sim Q_\mu$. $\square$

---

## Section 2: Proof of Theorem 2 ($d$-Dimensional Contraction and Sharp Constant $1/\gamma_d$)

Maintain normalized coordinates $P = \mathcal{N}(0, I_d)$ and $Q_0 = \mathcal{N}(0, (1+\lambda)^{-1} I_d)$. For $k \ge 1$, write $\mathcal{H}_k^0 = B(0, R_k)$, where $L_k^0 = (1+\lambda)^{d/2} e^{-\lambda R_k^2 / 2}$ and
$$w_k = P(B(0, R_k)) = \frac{1}{2^{d/2 - 1}\Gamma(d/2)} \int_0^{R_k} r^{d-1} e^{-r^2/2}\, dr.$$

### 2.1 Proof of Theorem 2(1)

1. **Initial radius $R_1$.** Since $L_1^0 = 1$, we have $(1+\lambda)^{d/2} e^{-\lambda R_1^2/2} = 1$, so $R_1^2 = \frac{d}{\lambda}\ln(1 + \lambda) < d$ (using $\ln(1+\lambda) < \lambda$ for $\lambda > 0$).

2. **Strict $\frac{d}{d+2}$ contraction.** For every $k \ge 1$, from $L_{k+1}^0 = Q_0(\mathcal{H}_k^0) / P(\mathcal{H}_k^0)$ and canceling $(1+\lambda)^{d/2}$, we obtain for $Z \sim \mathcal{N}(0, I_d)$:
   $$e^{-\lambda R_{k+1}^2 / 2} = \frac{\int_0^{R_k} r^{d-1} e^{-(1+\lambda)r^2/2}\, dr}{\int_0^{R_k} r^{d-1} e^{-r^2/2}\, dr} = \mathbb{E}\!\left[e^{-\lambda \|Z\|^2 / 2} \,\middle|\, \|Z\| \le R_k\right]. \tag{2.1}$$
   Because $y \mapsto e^{-\lambda y / 2}$ is strictly convex on $[0, \infty)$ and $\|Z\|^2 \mid \{\|Z\| \le R_k\}$ is non-degenerate, strict Jensen's inequality gives
   $$R_{k+1}^2 < \mathbb{E}\!\left[\|Z\|^2 \,\middle|\, \|Z\| \le R_k\right] = \frac{\int_0^{R_k} r^{d+1} e^{-r^2/2}\, dr}{\int_0^{R_k} r^{d-1} e^{-r^2/2}\, dr}.$$
   Because $r \mapsto r^2$ is strictly increasing and $r \mapsto e^{-r^2/2}$ is strictly decreasing on $[0, R_k]$, symmetrizing the double integral with positive weight $r^{d-1} s^{d-1}$ yields
   $$0 > \frac{1}{2}\int_0^{R_k}\!\!\int_0^{R_k} (r^2 - s^2)\bigl(e^{-r^2/2} - e^{-s^2/2}\bigr) r^{d-1} s^{d-1}\, dr\, ds = \left(\int_0^{R_k} r^{d+1} e^{-r^2/2}\, dr\right)\frac{R_k^d}{d} - \frac{R_k^{d+2}}{d+2}\left(\int_0^{R_k} r^{d-1} e^{-r^2/2}\, dr\right),$$
   whence
   $$R_{k+1}^2 < \frac{d}{d + 2}\, R_k^2 \qquad \forall k \ge 1. \tag{2.2}$$
   By induction, $R_k^2 \le R_1^2 \left(\frac{d}{d+2}\right)^{k-1} < d\left(\frac{d}{d+2}\right)^{k-1}$ for all $k \ge 1$ (with strict inequality in the first bound for $k \ge 2$). Using $e^{-r^2/2} < 1$ on $(0, R_k]$ and $d\,\Gamma(d/2) = 2\,\Gamma(d/2 + 1)$,
   $$w_k < \frac{R_k^d}{2^{d/2}\Gamma(d/2 + 1)} \le \frac{(d/2)^{d/2}}{\Gamma(d/2 + 1)}\left(\frac{\ln(1+\lambda)}{\lambda}\right)^{d/2}\left(\frac{d}{d+2}\right)^{d(k-1)/2} = M_d\left(\frac{\ln(1+\lambda)}{\lambda}\right)^{d/2} e^{-\gamma_d(k-1)} < M_d\, e^{-\gamma_d(k-1)}. \tag{2.3}$$

3. **Positive asymptotic limit $C_*(d, \lambda)$.** Using $1 - x \le e^{-x} \le 1 - x + \frac{1}{2}x^2$ for all $x \ge 0$ in (2.1):
   $$\int_0^R r^{d-1} e^{-(1+\lambda)r^2/2}\, dr \le \frac{R^d}{d}\!\left(1 - \frac{(1+\lambda)d}{2(d+2)} R^2 + \frac{(1+\lambda)^2 d}{8(d+4)} R^4\right),$$
   $$\int_0^R r^{d-1} e^{-r^2/2}\, dr \ge \frac{R^d}{d}\!\left(1 - \frac{d}{2(d+2)} R^2\right).$$
   For $R=R_k$ with $k\ge1$ and $0<R^2\le1$, we have $1-\frac{d}{2(d+2)}R^2\in(\frac12,1)$. Set $A_{d,\lambda} \coloneqq \frac{(1+\lambda)^2(d+2)}{4\lambda(d+4)} > 0$. Because $R_k \to 0$, there exists $k_0 = k_0(d, \lambda) \ge 1$ such that $R_k^2 \le 1$ and $A_{d,\lambda} R_k^2 \le \frac{1}{2}$ for all $k \ge k_0$. For all $k \ge k_0$, substituting into (2.1) and using $1 - \frac{\lambda}{2} R_{k+1}^2 \le e^{-\lambda R_{k+1}^2/2}$ gives
   $$\frac{\lambda}{2} R_{k+1}^2 \ge 1 - \frac{1 - \frac{(1+\lambda)d}{2(d+2)} R_k^2 + \frac{(1+\lambda)^2 d}{8(d+4)} R_k^4}{1 - \frac{d}{2(d+2)} R_k^2} = \frac{\frac{\lambda d}{2(d+2)} R_k^2\bigl(1 - A_{d,\lambda} R_k^2\bigr)}{1 - \frac{d}{2(d+2)} R_k^2} \ge \frac{\lambda d}{2(d+2)} R_k^2\bigl(1 - A_{d,\lambda} R_k^2\bigr),$$
   hence
   $$R_{k+1}^2 \ge \frac{d}{d + 2}\, R_k^2\bigl(1 - A_{d,\lambda} R_k^2\bigr) \qquad \forall k \ge k_0. \tag{2.4}$$
   By (2.2), the positive sequence $b_k \coloneqq \left(\frac{d+2}{d}\right)^{k/2} R_k$ is strictly decreasing for $k \ge 1$, so $L_*(d, \lambda) \coloneqq \lim_{k\to\infty} b_k \ge 0$ exists. Using $\ln(1 - x) \ge -2x$ on $[0, 1/2]$ and $\sum_{j=k_0}^\infty R_j^2 < \infty$ in (2.4), we obtain for all $k \ge k_0$:
   $$b_k \ge b_{k_0} \prod_{j=k_0}^{k-1} \sqrt{1 - A_{d,\lambda} R_j^2} \ge b_{k_0} \exp\!\left(-A_{d,\lambda}\sum_{j=k_0}^\infty R_j^2\right) > 0,$$
   so $L_*(d, \lambda) > 0$. Finally, since $e^{-R_k^2/2}\,\frac{R_k^d}{2^{d/2}\Gamma(d/2+1)} \le w_k \le \frac{R_k^d}{2^{d/2}\Gamma(d/2+1)}$ and $R_k \to 0$,
   $$\lim_{k\to\infty} e^{\gamma_d k}\, w_k = \frac{L_*(d, \lambda)^d}{2^{d/2}\Gamma(d/2 + 1)} \eqqcolon C_*(d, \lambda) \in (0, \infty). \qquad \square$$

### 2.2 Proof of Theorem 2(2)

Fix $d \ge 1$, $\sigma > 0$, $\rho > 0$, $\mu \in \mathbb{R}^d$, and covering equal-mass bounds $(B_k)_{k \ge 1}$ with $P(B_k) = w_{k-1}$ and $\mathcal{H}_{k-1}^\mu \subseteq B_k$. By Theorem 1(5), $X_K \sim Q_\mu$, $p_k \coloneqq \mathbb{P}[K = k] = S_k^\mu - S_{k+1}^\mu$, and the sub-probability densities $\alpha_k^\mu \ge 0$ in (1.11) satisfy $\sum_{k=1}^\infty \alpha_k^\mu(x) = r_\mu(x)$ for $P$-a.e. $x \in \mathbb{R}^d$.

For every $k \ge 2$, $\alpha_k^\mu$ is supported on $\mathcal{H}_{k-1}^\mu$, where $r_\mu(x) \ge L_{k-1}^\mu \ge L_1^\mu = 1$ and hence $\alpha_k^\mu(x)\ln r_\mu(x) \ge 0$. For $k = 1$, $\alpha_1^\mu(x) = \min(r_\mu(x), 1)$ satisfies $\alpha_1^\mu(x)\ln r_\mu(x) \ge -e^{-1}\mathbf{1}_{\{r_\mu < 1\}}(x)$ since $s\ln s \ge -e^{-1}$ for $s > 0$ and $\ln s \ge 0$ for $s \ge 1$. Integrating over $\mathbb{R}^d$ gives $\int_{\mathbb{R}^d} \alpha_1^\mu \ln r_\mu\, dP \ge -e^{-1}$. Since $r_\mu |\ln r_\mu| \in L^1(P)$, applying Monotone Convergence to $\sum_{k=2}^\infty \alpha_k^\mu \ln r_\mu \ge 0$ yields
$$D_{\mathrm{KL}}[Q_\mu \,\Vert\, P] = \int_{\mathbb{R}^d} \alpha_1^\mu\ln r_\mu\, dP + \sum_{k=2}^\infty \int_{\mathcal{H}_{k-1}^\mu} \alpha_k^\mu\ln r_\mu\, dP \ge -e^{-1} + \sum_{k=3}^\infty \int_{\mathcal{H}_{k-1}^\mu} \alpha_k^\mu\ln r_\mu\, dP. \tag{2.5}$$

For every $k \ge 3$ and $x \in \mathcal{H}_{k-1}^\mu$, keeping the $(k-1)$-st term of $L_{k-1}^\mu$ and applying (2.3) at index $k - 2 \ge 1$ gives
$$r_\mu(x) \ge L_{k-1}^\mu \ge \frac{S_{k-1}^\mu}{w_{k-2}} > \frac{S_{k-1}^\mu}{M_d}\, e^{\gamma_d(k - 3)} \ge \frac{S_k^\mu}{M_d}\, e^{\gamma_d(k - 3)}.$$
Taking logarithms and integrating against $\alpha_k^\mu\, dP$ over any finite prefix $3 \le k \le N$ yields
$$\sum_{k=3}^N \int_{\mathcal{H}_{k-1}^\mu} \alpha_k^\mu\ln r_\mu\, dP \ge \gamma_d \sum_{k=3}^N p_k(k - 3) + \sum_{k=3}^N p_k\ln S_k^\mu - \left(\sum_{k=3}^N p_k\right)\ln^+ M_d.$$
Because $S_k^\mu$ is decreasing with $S_1^\mu = 1$ and $S_k^\mu \to 0$, $p_k = S_k^\mu - S_{k+1}^\mu$, and $s \mapsto -\ln s$ is decreasing on $(0, 1]$, we have the universal integral estimate
$$-\sum_{k=1}^\infty p_k \ln S_k^\mu = \sum_{k=1}^\infty (S_k^\mu - S_{k+1}^\mu)(-\ln S_k^\mu) \le \sum_{k=1}^\infty \int_{S_{k+1}^\mu}^{S_k^\mu} (-\ln s)\, ds = \int_0^1 (-\ln s)\, ds = 1. \tag{2.6}$$
Combining with (2.5) and $\sum_{k=3}^N p_k \le 1$, for every finite $N \ge 3$:
$$\gamma_d \sum_{k=3}^N p_k(k - 3) \le D_{\mathrm{KL}}[Q_\mu \,\Vert\, P] + 1 + e^{-1} + \ln^+ M_d.$$
Letting $N \to \infty$ via Monotone Convergence proves $\mathbb{E}[K \mid \mu] < \infty$ and (since $\sum_{k=3}^\infty p_k(k - 3) = \sum_{j=4}^\infty S_j^\mu = \mathbb{E}[K \mid \mu] - S_1^\mu - S_2^\mu - S_3^\mu \ge \mathbb{E}[K \mid \mu] - 3$):
$$\mathbb{E}[K \mid \mu] \le \frac{1}{\gamma_d}\, D_{\mathrm{KL}}[Q_\mu \,\Vert\, P] + 3 + \frac{1 + e^{-1} + \ln^+ M_d}{\gamma_d}.$$
For $d = 1$, $\gamma_1 = \frac{1}{2}\ln 3$ and $M_1 = \sqrt{2/\pi} < 1$ so $\ln^+ M_1 = 0$, giving $\mathbb{E}[K \mid \mu] \le \frac{2}{\ln 3} D_{\mathrm{KL}}[Q_\mu \,\Vert\, P] + C_1$ with $C_1 \coloneqq 3 + \frac{2(1+e^{-1})}{\ln 3}$. Two distinct consequences follow immediately: (a) for every fixed $D_0 > 0$, setting $C(D_0) \coloneqq \frac{2}{\ln 3} + \frac{C_1}{D_0}$ (independent of $\sigma, \rho, \mu$) yields $\mathbb{E}[K \mid \mu] \le C(D_0)\, D_{\mathrm{KL}}[Q_\mu \,\Vert\, P]$ whenever $D_{\mathrm{KL}}[Q_\mu \,\Vert\, P] \ge D_0$; and (b) for any fixed scales $(\sigma, \rho)$, since $\inf_{\mu \in \mathbb{R}} D_{\mathrm{KL}}[Q_\mu \,\Vert\, P] = D_{\mathrm{KL}}[Q_0 \,\Vert\, P] > 0$, setting $C_{\sigma, \rho} \coloneqq \frac{2}{\ln 3} + \frac{C_1}{D_{\mathrm{KL}}[Q_0 \,\Vert\, P]}$ yields $\mathbb{E}[K \mid \mu] \le C_{\sigma, \rho}\, D_{\mathrm{KL}}[Q_\mu \,\Vert\, P]$ for all $\mu \in \mathbb{R}$. $\square$

### 2.3 Proof of Theorem 2(3)

Fix $d \ge 1$, $\sigma > 0$, and $\rho > 0$. By Theorem 2(1), $c_*(d, \lambda) \coloneqq \inf_{n \ge 0} e^{\gamma_d n} w_n > 0$. Hence for every $k \ge 1$ and every $\mu \in \mathbb{R}^d$,
$$L_k^\mu = \sum_{j=1}^k \frac{S_j^\mu}{w_{j-1}} \le \frac{1}{c_*(d, \lambda)} \sum_{j=1}^k e^{\gamma_d(j - 1)} = \frac{e^{\gamma_d k} - 1}{c_*(d, \lambda)(e^{\gamma_d} - 1)} \le C'(d, \lambda)\, e^{\gamma_d k}, \tag{2.7}$$
where $C'(d, \lambda) \coloneqq \bigl(c_*(d, \lambda)(e^{\gamma_d} - 1)\bigr)^{-1} > 0$, and (2.7) holds trivially at $k = 0$ since $L_0^\mu = 0$.

For any $k \ge 0$, using $dP = r_\mu^{-1}\, dQ_\mu$ gives
$$S_{k+1}^\mu = \int_{\{r_\mu \ge L_k^\mu\}} \left(1 - \frac{L_k^\mu}{r_\mu(x)}\right) dQ_\mu(x) = \mathbb{E}_{X \sim Q_\mu}\!\left[\left(1 - \frac{L_k^\mu}{r_\mu(X)}\right)_+\right]. \tag{2.8}$$
Write $X = \mu + \rho Z$ with $Z \sim \mathcal{N}(0, I_d)$ and set $D(\mu) \coloneqq D_{\mathrm{KL}}[Q_\mu \,\Vert\, P] = \frac{d}{2}\ln(1+\lambda) + \frac{d\rho^2 + \|\mu\|^2}{2v} - \frac{d}{2}$. Expanding $\ln r_\mu(\mu + \rho Z)$ gives
$$\ln r_\mu(\mu + \rho Z) = D(\mu) + \frac{\sigma^2}{2v}\bigl(d - \|Z\|^2\bigr) + \frac{\rho}{v}\,\mu^\top Z.$$
Because $\mathbb{E}[d - \|Z\|^2] = 0$, $\mathbb{E}[\mu^\top Z] = 0$, $\mathbb{E}[(d - \|Z\|^2)(\mu^\top Z)] = 0$ (by symmetry $Z \stackrel{d}{=} -Z$), $\mathrm{Var}(\|Z\|^2) = 2d$, and $\mathrm{Var}(\mu^\top Z) = \|\mu\|^2$,
$$\mathrm{Var}_{Q_\mu}\!\bigl(\ln r_\mu(X)\bigr) = \frac{d\sigma^4}{2 v^2} + \frac{\rho^2 \|\mu\|^2}{v^2}.$$
Fix any $\varepsilon \in (0, 1)$ and set $\mathcal{E}_\mu \coloneqq \{x \in \mathbb{R}^d : \ln r_\mu(x) \ge (1 - \frac{\varepsilon}{2}) D(\mu)\}$. As $\|\mu\| \to \infty$ at fixed $(d, \sigma, \rho)$, $D(\mu) = \frac{\|\mu\|^2}{2v} + \mathcal{O}(1) \to \infty$ while $\mathrm{Var}_{Q_\mu}(\ln r_\mu(X)) = \mathcal{O}(D(\mu))$, so by Chebyshev's inequality $Q_\mu(\mathcal{E}_\mu^c) \le \frac{\mathrm{Var}_{Q_\mu}(\ln r_\mu(X))}{(\frac{\varepsilon}{2} D(\mu))^2} \to 0$.

Set $k(\mu) \coloneqq \left\lfloor \frac{1}{\gamma_d}\bigl((1 - \varepsilon) D(\mu) - \ln C'(d, \lambda)\bigr)\right\rfloor$. For all sufficiently large $\|\mu\|$, $k(\mu) \ge 1$ and every $0 \le k \le k(\mu)$ satisfies $L_k^\mu \le C'(d, \lambda)\, e^{\gamma_d k(\mu)} \le \exp((1 - \varepsilon) D(\mu))$, so (2.8) yields
$$S_{k+1}^\mu \ge \bigl(1 - e^{-\frac{\varepsilon}{2} D(\mu)}\bigr)\, Q_\mu(\mathcal{E}_\mu) \qquad \forall k \in \{0, 1, \dots, k(\mu)\}.$$
Summing over $k = 0, \dots, k(\mu)$ gives $\mathbb{E}[K \mid \mu] \ge (k(\mu) + 1)(1 - e^{-\frac{\varepsilon}{2} D(\mu)}) Q_\mu(\mathcal{E}_\mu)$, hence $\liminf_{\|\mu\|\to\infty} \mathbb{E}[K \mid \mu]/D(\mu) \ge \frac{1-\varepsilon}{\gamma_d}$. Letting $\varepsilon \downarrow 0$ and combining with Part 2 yields $\lim_{\|\mu\|\to\infty} \mathbb{E}[K \mid \mu]/D_{\mathrm{KL}}[Q_\mu \,\Vert\, P] = 1/\gamma_d$. Finally, since $x \mapsto \frac{1}{x}\ln(1 + 2x)$ is strictly decreasing on $(0, \infty)$ with $\lim_{x \downarrow 0} \frac{1}{x}\ln(1 + 2x) = 2$ (as $\ln(1+u)/u$ decreases on $(0, \infty)$), setting $x = 1/d$ shows that $\gamma_d = \frac{d}{2}\ln(1 + 2/d)$ strictly increases to $1$ as $d \to \infty$, so $1/\gamma_d$ strictly decreases from $2/\ln 3$ to $1$. $\square$

---

## Section 3: Crossover-Index Synthesis Argument and Proof of Theorem 3 (Uniform Two-Sided Iterated-Logarithm Runtime Law in 1D)

The synthesis underlying Theorems 3 and 4 splits the 1D centered width schedule at the deterministic crossover index $J(t) \coloneqq \min\{j \ge 1 : R_j \le 2 t\}$:
1. **Before crossover ($1 \le j < J(t)$):** the scaled squared radius $W_j = (R_j / t)^2$ collapses at an iterated-logarithm rate, pinning $J(t)$ within $[-2, +1]$ of $\log^*(1/t)$ uniformly over all $t \in (0, 1)$ (Theorem 3(1)).
2. **At and after crossover ($k = J(t) + n$, $n \ge 0$):** the geometric contraction rate $3^{-1/2}$ from Theorem 2 kicks in with uniform two-sided multiplicative constants $\frac{3}{20}\, t\, 3^{-n/2} < w_{J+n} < \frac{8}{5}\, t\, 3^{-n/2}$ (Lemma 3.1).
3. **Two-sided coupling control of $K - J(t)$:** connecting these uniform post-crossover width bounds to the exact accepted-layer coupling $(\widetilde{K}, X)$ (Lemma 3.2) bounds both $(J(t) - K)_+$ and $(K - J(t))_+$ simultaneously (Lemma 3.3), yielding both the uniform two-sided runtime law (Theorem 3) and the bounded marginal entropy $H[K] = H[K - J(t)]$ plus ideal bound-mass cost bounds (Theorem 4).

Fix $d = 1$ and work in normalized coordinates $P = \mathcal{N}(0, 1)$, $Q_\mu = \mathcal{N}(m, t^2)$ with $t = \rho / \sqrt{\sigma^2 + \rho^2} \in (0, 1)$, $I = \ln(1/t) > 0$, $m = \mu / \sqrt{\sigma^2 + \rho^2} \in \mathbb{R}$, and $r_\mu(x) = \frac{1}{t}\exp\!\left(\frac{x^2}{2} - \frac{(x - m)^2}{2t^2}\right)$. For $k \ge 1$, let $R_k > 0$ satisfy $\mathcal{H}_k^0 = [-R_k, R_k]$ and $w_k = 2\Phi(R_k) - 1 = \sqrt{\frac{2}{\pi}}\int_0^{R_k} e^{-u^2/2}\, du$ (with $w_0 = 1$). Define the scaled radii
$$y_k \coloneqq \frac{R_k}{t} > 0, \qquad W_k \coloneqq y_k^2 = \frac{R_k^2}{t^2} > 0 \qquad (k \ge 1).$$

### 3.1 Scaled Recursion, Crossover Bounds, and Proof of Theorem 3(1)

From $L_1^0 = 1 = \frac{1}{t} e^{-(1-t^2) y_1^2 / 2}$, we have
$$W_1 = y_1^2 = \frac{2\ln(1/t)}{1 - t^2} = \frac{-\ln(t^2)}{1 - t^2} > 1, \qquad R_1^2 = t^2 W_1 = \frac{2 t^2\ln(1/t)}{1 - t^2} < 1, \tag{3.1}$$
where $W_1 > 1$ follows from $-\ln u > 1 - u$ for $u = t^2 \in (0, 1)$, and $R_1 < 1$ from Theorem 2(1). For every $k \ge 1$, substituting $s = t u$ in $P([-R_k, R_k]) = \sqrt{\frac{2}{\pi}}\int_0^{t y_k} e^{-s^2/2}\, ds$ transforms $L_{k+1}^0 = Q_0([-R_k, R_k]) / P([-R_k, R_k]) = \frac{1}{t} e^{-(1-t^2) y_{k+1}^2 / 2}$ into the exact scaled recursion $y_{k+1} = G_t(y_k)$, where $G_t : (0, \infty) \to (0, \infty)$ is defined by
$$\exp\!\left(\frac{1 - t^2}{2}\, G_t(y)^2\right) = \frac{\int_0^y e^{-t^2 u^2 / 2}\, du}{\int_0^y e^{-u^2 / 2}\, du} \eqqcolon \frac{N_t(y)}{D(y)}. \tag{3.2}$$

**Lemma 3.1 (Properties of $G_t$, Crossover $J(t)$, and Uniform Post-Crossover Mass Bounds).**
*Recall $J = J(t) \coloneqq \min\{j \ge 1 : y_j \le 2\}$ (well-defined because $y_j = R_j / t < t^{-1} 3^{-(j-1)/2} \to 0$).*
1. *For every $t \in (0, 1)$, $G_t$ is strictly increasing on $(0, \infty)$.*
2. *For every $t \in (0, 1)$ and every $y \in (0, 1]$, $G_t(y)^2 \ge \frac{y^2}{3}\bigl(1 - \frac{2}{3} y^2\bigr)$.*
3. *For every $t \in (0, 1)$, $y_J \in (1/\sqrt{2},\, 2]$.*
4. *For every $t \in (0, 1)$ and every integer $n \ge 0$,*
   $$\frac{3}{20}\, t\, 3^{-n/2} < w_{J+n} < \frac{8}{5}\, t\, 3^{-n/2}. \tag{3.3}$$

*Proof.*
1. Differentiating $N_t(y) / D(y)$ gives
   $$D(y)^2\,\frac{d}{dy}\!\left(\frac{N_t(y)}{D(y)}\right) = e^{-t^2 y^2/2}\int_0^y e^{-u^2/2}\, du - e^{-y^2/2}\int_0^y e^{-t^2 u^2/2}\, du = e^{-y^2/2}\int_0^y e^{-t^2 u^2/2}\!\left(e^{(1-t^2)(y^2 - u^2)/2} - 1\right) du > 0$$
   because $t \in (0, 1)$ and $u \in [0, y)$. Hence $G_t$ is strictly increasing.

2. Fix $t \in (0, 1)$ and $y \in (0, 1]$, and let $\theta \coloneqq \frac{1-t^2}{2} \in (0, \frac{1}{2})$. Let $U$ be a random variable on $[0, y]$ with density $e^{-t^2 u^2/2} / N_t(y)$. By (3.2) and $1 - x \le e^{-x} \le 1 - x + \frac{1}{2}x^2$ ($x \ge 0$),
   $$1 - \theta G_t(y)^2 \le e^{-\theta G_t(y)^2} = \mathbb{E}\!\left[e^{-\theta U^2}\right] \le 1 - \theta\,\mathbb{E}[U^2] + \frac{1}{2}\theta^2\,\mathbb{E}[U^4].$$
   Since $u \mapsto u^4$ is increasing and $u \mapsto e^{-t^2 u^2/2}$ is decreasing on $[0, y]$, Chebyshev's integral inequality gives $\mathbb{E}[U^4] < \frac{1}{y}\int_0^y u^4\, du = \frac{y^4}{5}$. For $\mathbb{E}[U^2]$, using $\int_0^y (\frac{y^2}{3} - u^2)\, du = 0$ gives
   $$\frac{y^2}{3} - \mathbb{E}[U^2] = \frac{1}{N_t(y)}\int_0^y \left(u^2 - \frac{y^2}{3}\right)\!\left(1 - e^{-t^2 u^2/2}\right) du.$$
   On $[0, y/\sqrt{3}]$ the integrand is $\le 0$; on $[y/\sqrt{3}, y]$ we have $0 \le u^2 - y^2/3 \le u^2$ and $0 \le 1 - e^{-t^2 u^2/2} \le t^2 u^2 / 2$, so the integral is at most $\frac{t^2}{2}\int_0^y u^4\, du = \frac{t^2 y^5}{10}$. Moreover $t y < 1$, so $e^{-t^2 u^2/2} \ge e^{-1/2}$ on $[0, y]$ and $N_t(y) \ge e^{-1/2} y$. Thus $\frac{y^2}{3} - \mathbb{E}[U^2] \le \frac{e^{1/2} t^2}{10} y^4 < \frac{e^{1/2}}{10} y^4$. Substituting both bounds (and using $\theta < 1/2$) gives
   $$1 - \theta G_t(y)^2 \le 1 - \theta\frac{y^2}{3}\!\left(1 - \frac{6 e^{1/2} + 3}{20}\, y^2\right) \le 1 - \theta\frac{y^2}{3}\!\left(1 - \frac{2}{3} y^2\right),$$
   since $6 e^{1/2} + 3 < \frac{40}{3} \iff 18\sqrt{e} < 31 \iff 324 e < 961$ (true as $e < \frac{68}{25} \implies 324 e < \frac{22032}{25} < 961$). Rearranging gives $G_t(y)^2 \ge \frac{y^2}{3}(1 - \frac{2}{3} y^2)$.

3. By definition of $J$, $y_J \le 2$. If $J = 1$, then $y_1 > 1 > 1/\sqrt{2}$ by (3.1). If $J \ge 2$, then $y_{J-1} > 2$ and $t y_{J-1} = R_{J-1} < 1$, which implies $t < 1/2$. By Part 1, $y_J = G_t(y_{J-1}) > G_t(2)$. Using $t < 1/2$ and $e^{-x} \ge 1 - x$ gives $N_t(2) > \int_0^2 (1 - u^2/8)\, du = \frac{5}{3}$, while $D(2) < \int_0^\infty e^{-u^2/2}\, du = \sqrt{\pi/2}$. Hence
   $$e^{\frac{1-t^2}{2} y_J^2} > \frac{5/3}{\sqrt{\pi/2}} = \sqrt{\frac{50}{9\pi}}.$$
   Because $\pi < \frac{22}{7}$, $\frac{50}{9\pi} > \frac{350}{198} = \frac{175}{99} > \frac{7}{4}$ (as $700 > 693$); and because $e < 3 < \frac{49}{16} = (\frac{7}{4})^2$, we have $e^{1/2} < \frac{7}{4} < \frac{50}{9\pi}$, whence $\ln(\frac{50}{9\pi}) > \frac{1}{2}$. Therefore $(1 - t^2) y_J^2 > \ln(\frac{50}{9\pi}) > \frac{1}{2}$, so $y_J^2 > \frac{1}{2(1-t^2)} > \frac{1}{2}$, giving $y_J > 1/\sqrt{2}$.

4. *Upper bound in (3.3):* By (2.2) at $d = 1$, $R_{J+n} \le R_J\, 3^{-n/2} \le 2 t\, 3^{-n/2}$ for all $n \ge 0$, so
   $$w_{J+n} = \sqrt{\frac{2}{\pi}}\int_0^{R_{J+n}} e^{-u^2/2}\, du < \sqrt{\frac{2}{\pi}}\, R_{J+n} \le 2\sqrt{\frac{2}{\pi}}\, t\, 3^{-n/2} < \frac{8}{5}\, t\, 3^{-n/2},$$
   since $\frac{8}{\pi} < \frac{64}{25} \iff 80000 < 256 \cdot 100\pi$ (true as $\pi > \frac{314}{100}$ and $256 \cdot 314 = 80384 > 80000$).

   *Lower bound in (3.3):* By Parts 1–3, $y_J > 1/\sqrt{2}$, so
   $$y_{J+1}^2 = G_t(y_J)^2 > G_t(1/\sqrt{2})^2 \ge \frac{1/2}{3}\!\left(1 - \frac{2}{3}\cdot\frac{1}{2}\right) = \frac{1}{9} \implies y_{J+1} > \frac{1}{3},$$
   and similarly
   $$y_{J+2}^2 = G_t(y_{J+1})^2 > G_t(1/3)^2 \ge \frac{1/9}{3}\!\left(1 - \frac{2}{3}\cdot\frac{1}{9}\right) = \frac{25}{729} \implies y_{J+2} > \frac{5}{27}.$$
   For every $m \ge 2$, $y_{J+m} \le y_J\, 3^{-m/2} \le 2\cdot 3^{-m/2} \le 2/3 < 1$, so $\frac{2}{3} y_{J+m}^2 \le \frac{8}{3} 3^{-m} \le \frac{8}{27} < \frac{1}{2}$. Applying Part 2 inductively for $n \ge 2$ and using $1 - x \ge e^{-2x}$ on $[0, 1/2]$ yields
   $$3^n y_{J+n}^2 \ge 3^2 y_{J+2}^2 \prod_{m=2}^{n-1}\!\left(1 - \frac{8}{3}\, 3^{-m}\right) > 9\left(\frac{5}{27}\right)^2 \exp\!\left(-\frac{16}{3}\sum_{m=2}^\infty 3^{-m}\right) = \left(\frac{5}{9}\right)^2 e^{-8/9},$$
   so $3^{n/2} y_{J+n} > \frac{5}{9} e^{-4/9}$. Because $e < 3$ and $3^4 \cdot 3^9 = 1594323 < 1953125 = 5^9$, we have $e^{4/9} < 3^{4/9} < \frac{5}{3}$, whence $\frac{5}{9} e^{-4/9} > \frac{1}{3}$. Checking $n = 0$ ($y_J > 1/\sqrt{2} > 1/3$) and $n = 1$ ($\sqrt{3}\, y_{J+1} > 1/\sqrt{3} > 1/3$) shows that $3^{n/2} y_{J+n} > \frac{1}{3}$ for ALL $n \ge 0$. Since $R_{J+n} = t y_{J+n} < 1$, $e^{-u^2/2} \ge e^{-1/2}$ on $[0, R_{J+n}]$, giving
   $$w_{J+n} \ge \sqrt{\frac{2}{\pi e}}\, R_{J+n} = \sqrt{\frac{2}{\pi e}}\, t\, y_{J+n} > \frac{1}{3}\sqrt{\frac{2}{\pi e}}\, t\, 3^{-n/2} > \frac{3}{20}\, t\, 3^{-n/2},$$
   since $\frac{2}{9\pi e} > \frac{9}{400} \iff 81\pi e < 800$ (true as $\pi < \frac{315}{100}$ and $e < \frac{272}{100} \implies 81 \cdot 315 \cdot 272 = 6940080 < 8000000$). $\square$

**Proof of Theorem 3(1).**
First observe that $\log^* : (0, \infty) \to \mathbb{Z}_{\ge 0}$ is nondecreasing (by induction on $\log^*(x)$, since $\ln$ is increasing on $(0, \infty)$) and satisfies $\log^*(1/t) \ge 1$ for all $t \in (0, 1)$.

*Case $J = 1$:* Then $J = 1 \le \log^*(1/t) + 1$ trivially. Also $W_1 \le 4$ implies $2\ln(1/t) = (1 - t^2) W_1 < 4$, so $\ln(1/t) < 2 < e$ and $\ln(\ln(1/t)) < 1$, giving $\log^*(1/t) \le 2$ and hence $J = 1 > 0 \ge \log^*(1/t) - 2$.

*Case $J \ge 2$:* Then $W_1 > 4$. Because $u \mapsto \frac{-\ln u}{1 - u}$ is strictly decreasing on $(0, 1)$ and evaluates to $\frac{2}{1 - e^{-2}} < 4$ at $u = e^{-2}$ (since $e^2 > 4 \implies 1 - e^{-2} > \frac{3}{4} > \frac{1}{2}$) and to $\frac{\ln 4}{3/4} < 4$ at $u = 1/4$ (since $e^3 > 8 > 4 \implies \ln 4 < 3$), we necessarily have $t < 1/e < 1/2$, hence $1 - t^2 > 3/4$ and $\ln(1/t) > 1$.

Now consider any integer $j$ with $1 \le j \le J - 1$. Then $y_j > 2$ ($W_j > 4$) and $t y_j = R_j < 1$, so $t^2 < 1/W_j$. In (3.2):
- *Upper bound on $W_{j+1}$:* $N_t(y_j) < y_j$, while
  $$D(y_j) > D(2) = \int_0^1 e^{-u^2/2}\, du + \int_1^{\sqrt{2}} e^{-u^2/2}\, du + \int_{\sqrt{2}}^2 e^{-u^2/2}\, du \ge \int_0^1\!\left(1 - \frac{u^2}{2}\right) du + (\sqrt{2} - 1)e^{-1} + (2 - \sqrt{2})e^{-2}.$$
  Using $\frac{141}{100} < \sqrt{2} < \frac{142}{100}$, $e < \frac{272}{100}$, and $e^2 < \frac{740}{100}$, this is at least $\frac{5}{6} + \frac{41}{272} + \frac{58}{740} > \frac{5}{6} + \frac{41}{272} + \frac{1}{13} > 1$ (since $\frac{41}{272} + \frac{1}{13} = \frac{805}{3536} > \frac{1}{6}$, as $4830 > 3536$). Therefore $\frac{1-t^2}{2} W_{j+1} < \ln y_j = \frac{1}{2}\ln W_j$, giving
  $$W_{j+1} < \frac{\ln W_j}{1 - t^2} = \ln W_j + \frac{t^2}{1 - t^2}\ln W_j < \ln W_j + \frac{4}{3}\,\frac{\ln W_j}{W_j} < \ln W_j + 1,$$
  since $\frac{\ln x}{x} \le e^{-1}$ for all $x > 0$ and $\frac{4}{3e} < 1$ (as $e > 2$).
- *Lower bound on $W_{j+1}$:* Since $t y_j < 1$, $N_t(y_j) \ge e^{-1/2} y_j$, while $D(y_j) < \sqrt{\pi/2}$. Since $\pi/2 < e$, $\frac{1}{2} + \frac{1}{2}\ln(\pi/2) < 1$, so $\frac{1-t^2}{2} W_{j+1} > \frac{1}{2}\ln W_j - 1$. Multiplying by $\frac{2}{1-t^2} \in (2, \frac{8}{3})$ (and noting $\ln W_j > 0$) gives
  $$W_{j+1} > \frac{1}{1 - t^2}\ln W_j - \frac{2}{1 - t^2} > \ln W_j - \frac{8}{3} > \ln W_j - 3.$$

Combining these with $W_j > 4$ gives the two shift-invariant comparisons for every $1 \le j \le J - 1$:
- Since $4 > \frac{2e}{e-1}$ (as $e > 2$), we have $W_j / e < W_j - 2$, so
  $$W_{j+1} - 2 < \ln W_j - 1 = \ln(W_j / e) < \ln(W_j - 2).$$
  For $J \ge 3$ and every $1 \le j \le J - 2$, both $W_{j+1} - 2 > 2 > 1$ and $W_j - 2 > 2 > 1$, so monotonicity of $\log^*$ on $(0, \infty)$ gives $\log^*(W_{j+1} - 2) \le \log^*(\ln(W_j - 2)) = \log^*(W_j - 2) - 1$. Telescoping from $j = 1$ to $J - 2$ yields
  $$\log^*(W_1) \ge \log^*(W_1 - 2) \ge (J - 2) + \log^*(W_{J-1} - 2) \ge J - 1,$$
  since $W_{J-1} - 2 > 2 > 1 \implies \log^*(W_{J-1} - 2) \ge 1$. For $J = 2$, $W_1 > 4 > e$ gives $\log^*(W_1) \ge 2 > J - 1$. Moreover, since $x \mapsto \frac{8}{3}\ln x - x$ attains its global maximum on $(0, \infty)$ at $x = 8/3$ with value $\frac{8}{3}(\ln(8/3) - 1) < 0$ (as $8/3 < 2.7 < e$), we have $W_1 < \frac{8}{3}\ln(1/t) < 1/t$, hence $\log^*(1/t) \ge \log^*(W_1) \ge J - 1$, proving $J \le \log^*(1/t) + 1$.
- Since $4 > \frac{4}{e-1}$ (as $e > 2$), we have $e W_j > W_j + 4$, so for every $1 \le j \le J - 1$,
  $$W_{j+1} + 4 > \ln W_j + 1 = \ln(e W_j) > \ln(W_j + 4) > 0.$$
  Because $W_j + 4 > 8 > 1$ and $\log^*$ is nondecreasing on $(0, \infty)$, this yields
  $$\log^*(W_j + 4) = 1 + \log^*\!\bigl(\ln(W_j + 4)\bigr) \le 1 + \log^*(W_{j+1} + 4) \qquad \forall\, 1 \le j \le J - 1$$
  (avoiding any iterated-logarithm domain issue past the stopping threshold). Telescoping from $j = 1$ to $J - 1$ gives
  $$\log^*(W_1 + 4) \le (J - 1) + \log^*(W_J + 4) \le (J - 1) + \log^*(8) = J + 1,$$
  since $W_J \le 4 \implies W_J + 4 \le 8$, and $e^{0.7} > 1 + 0.7 + \frac{0.49}{2} + \frac{0.343}{6} > 2.002 > 2 \implies \ln 8 = 3\ln 2 < 2.1 < e \implies \ln(\ln 8) < 1 \implies \log^*(8) = 2$. Finally, since $t < 1/e$, we have $1 < \ln(1/t) < W_1 + 4$, whence $\log^*(1/t) = 1 + \log^*(\ln(1/t)) \le 1 + \log^*(W_1 + 4) \le J + 2$, proving $J \ge \log^*(1/t) - 2$. $\square$

### 3.2 Coupling Representation, Uniform Level Bounds, and Proof of Theorem 3(2)–(4)

**Lemma 3.2 (Exact Accepted-Layer $(X, U)$ Coupling and Universal Level Bounds).**
1. *For every integer $d \ge 1$, reals $\sigma > 0$, $\rho > 0$, and $\mu \in \mathbb{R}^d$ (in arbitrary dimension, relaxing the $d = 1$ and normalization conventions of Section 3 for this part), let $X \sim Q_\mu$ and $U \sim \mathrm{Unif}([0, 1])$ be independent, and define $\widetilde{K} \coloneqq \min\{k \ge 1 : L_k^\mu \ge U\, r_\mu(X)\}$ (with $\min \emptyset \coloneqq \infty$). Under any covering equal-mass bounds $(B_k)_{k \ge 1}$ in $\mathbb{R}^d$ with $P(B_k) = w_{k-1}$ and $\mathcal{H}_{k-1}^\mu \subseteq B_k$, we have $\mathbb{P}[\widetilde{K} < \infty] = 1$ and the pair $(\widetilde{K}, X)$ has the exact same joint distribution on $\mathbb{Z}_{\ge 1} \times \mathbb{R}^d$ as $(K, X_K)$.*
2. *For $d = 1$, every $t \in (0, 1)$, $\mu \in \mathbb{R}$, and $k \ge 1$,*
   $$L_k^\mu < \frac{33}{10\, w_{k-1}}. \tag{3.4}$$
3. *Consequently, for $d = 1$, every $t \in (0, 1)$, and $\mu \in \mathbb{R}$:*
   $$t L_k^\mu \le 6 \cdot 3^{-(J - k)/2} \quad (1 \le k \le J), \qquad t L_k^\mu \le 13 \cdot 3^{(k - J)_+ / 2} \quad (\forall k \ge 1). \tag{3.5}$$

*Proof.*
1. Fix any $d \ge 1$, $\sigma > 0$, $\rho > 0$, and $\mu \in \mathbb{R}^d$. By Theorem 1(2), $0 = L_0^\mu < L_1^\mu < L_2^\mu < \cdots$ is strictly increasing, and $r_\mu(x) > 0$ for every $x \in \mathbb{R}^d$. Thus for every $k \ge 1$, $\{\widetilde{K} > k\} = \{U\, r_\mu(X) > L_k^\mu\} = \{U > L_k^\mu / r_\mu(X)\}$, while at $k = 0$ both $\{\widetilde{K} > 0\}$ and $\{U > 0\}$ hold almost surely. By Theorem 1(5), $\mathbb{P}[K < \infty] = 1$, $X_K \sim Q_\mu$, and (1.10) holds for every $k \ge 0$ and every Borel set $A \subseteq \mathbb{R}^d$. Using $\mathbb{P}[K > k,\, X_K \in A] = Q_\mu(A) - \mathbb{P}[K \le k,\, X_K \in A] = \Delta_k(A)$, $dP = r_\mu^{-1}\, dQ_\mu$, and independence of $X \sim Q_\mu$ and $U \sim \mathrm{Unif}([0, 1])$:
   $$\mathbb{P}[K > k,\, X_K \in A] = Q_\mu(\mathcal{H}_k^\mu \cap A) - L_k^\mu P(\mathcal{H}_k^\mu \cap A) = \int_A \left(1 - \frac{L_k^\mu}{r_\mu(x)}\right)_+ dQ_\mu(x) = \mathbb{P}\!\left[U > \frac{L_k^\mu}{r_\mu(X)},\, X \in A\right] = \mathbb{P}[\widetilde{K} > k,\, X \in A].$$
   Taking $A = \mathbb{R}^d$ and letting $k \to \infty$ gives $\mathbb{P}[\widetilde{K} = \infty] = \lim_{k \to \infty} \mathbb{P}[K > k] = \lim_{k \to \infty} S_{k+1}^\mu = 0$, so $\mathbb{P}[\widetilde{K} < \infty] = 1$. Subtracting the identity at $k$ from the identity at $k - 1$ gives $\mathbb{P}[K = k,\, X_K \in A] = \mathbb{P}[\widetilde{K} = k,\, X \in A]$ for every $k \ge 1$ and every Borel set $A \subseteq \mathbb{R}^d$. Since every measurable set $E \subseteq \mathbb{Z}_{\ge 1} \times \mathbb{R}^d$ is the countable disjoint union $\bigsqcup_{k=1}^\infty (\{k\} \times E_k)$ of its Borel sections $E_k$, countable additivity gives $\mathbb{P}[(K, X_K) \in E] = \mathbb{P}[(\widetilde{K}, X) \in E]$, so $(\widetilde{K}, X)$ and $(K, X_K)$ have the same joint distribution.

2. At $k = 1$, $L_1^\mu = 1 < \frac{33}{10\, w_0}$. For $k \ge 2$, since $R_j < 1$ for all $j \ge 1$, we have $\sqrt{\frac{2}{\pi e}} R_j \le w_j \le \sqrt{\frac{2}{\pi}} R_j$. For every $1 \le j \le k - 2$, (2.2) gives $R_{k-1} \le R_j\, 3^{-(k-1-j)/2}$, so $w_{k-1} / w_j \le \sqrt{e}\, 3^{-(k-1-j)/2}$. For $j = 0$, $w_0 = 1$ and $w_{k-1} < \sqrt{\frac{2}{\pi}} R_{k-1} < \sqrt{\frac{2}{\pi}} 3^{-(k-2)/2} = \sqrt{\frac{6}{\pi}} 3^{-(k-1)/2} < \sqrt{e}\, 3^{-(k-1)/2}$ (since $\pi > 3 \implies \frac{6}{\pi} < 2 < e$). Using $S_j^\mu \le 1$:
   $$w_{k-1} L_k^\mu \le w_{k-1}\sum_{j=0}^{k-1} \frac{1}{w_j} < 1 + \sqrt{e}\sum_{i=1}^{\infty} 3^{-i/2} = 1 + \frac{\sqrt{e}}{\sqrt{3} - 1} < \frac{33}{10},$$
   since $e < \frac{27225}{10000} = 1.65^2 \implies \sqrt{e} < 1.65$ and $1.732^2 = 2.999824 < 3 \implies \sqrt{3} - 1 > 0.732$, giving $1 + \frac{1.65}{0.732} = \frac{2382}{732} < \frac{33}{10}$ (as $23820 < 24156$).

3. For $1 \le k \le J$: if $k = 1$, $t L_1^\mu = t < \sqrt{2} R_J \le \sqrt{2}\, 3^{-(J-1)/2} < 6 \cdot 3^{-(J-1)/2}$ by Lemma 3.1(3) and $R_J \le R_1 3^{-(J-1)/2} < 3^{-(J-1)/2}$. If $2 \le k \le J$, then $w_{k-1} \ge \sqrt{\frac{2}{\pi e}} R_{k-1} \ge \sqrt{\frac{2}{\pi e}} R_J\, 3^{(J - k + 1)/2} > \sqrt{\frac{1}{\pi e}}\, t\, 3^{(J - k + 1)/2}$, so (3.4) gives
   $$t L_k^\mu < \frac{3.3\, t}{w_{k-1}} < 3.3\sqrt{\frac{\pi e}{3}}\, 3^{-(J - k)/2} < 6 \cdot 3^{-(J - k)/2},$$
   since $\frac{3.3^2}{3} \pi e = 3.63\pi e < 3.63 \cdot 3.15 \cdot 2.72 = 31.10184 < 36$.

   For $k \ge J + 1$: write $k = J + 1 + n$ with $n \ge 0$, so $k - J = n + 1$. By (3.4) and Lemma 3.1(4) ($w_{J+n} > \frac{3}{20} t 3^{-n/2}$),
   $$t L_{J+1+n}^\mu < \frac{3.3\, t}{w_{J+n}} < \frac{22}{\sqrt{3}}\, 3^{(n+1)/2} < 13 \cdot 3^{(k - J)/2},$$
   since $(22/\sqrt{3})^2 = 484/3 < 507/3 = 169 = 13^2$. Together with $t L_k^\mu \le 6 < 13$ for $k \le J$, this proves the second inequality in (3.5) for all $k \ge 1$. $\square$

**Lemma 3.3 (Uniform Two-Sided Concentration of $K$ Around $J(t)$).**
*For every $\sigma > 0$, $\rho > 0$, and $\mu \in \mathbb{R}$, under any covering equal-mass bounds $(B_k)_{k \ge 1}$ with $P(B_k) = w_{k-1}$ and $\mathcal{H}_{k-1}^\mu \subseteq B_k$:*
$$\mathbb{E}\!\left[\,(J(t) - K)_+ \,\middle|\, \mu\,\right] < 6, \qquad \frac{m^2}{\ln 3} - \frac{3 + 2\ln 13}{\ln 3} < \mathbb{E}\!\left[\,(K - J(t))_+ \,\middle|\, \mu\,\right] < \frac{m^2}{\ln 3} + 5.6. \tag{3.6}$$

*Proof.* Represent $(K, X_K)$ via the coupling $(\widetilde{K}, X)$ of Lemma 3.2(1), writing $X = m + t Z$ with $Z \sim \mathcal{N}(0, 1)$ independent of $U \sim \mathrm{Unif}([0, 1])$. Then
$$\ln\bigl(t r_\mu(X)\bigr) = \frac{X^2}{2} - \frac{Z^2}{2}, \qquad -\frac{Z^2}{2} \le \ln\bigl(t r_\mu(X)\bigr) \le \frac{X^2}{2}, \qquad \mathbb{E}\!\left[\ln\bigl(t r_\mu(X)\bigr)\right] = \frac{m^2 - (1 - t^2)}{2}. \tag{3.7}$$

1. *Early-stopping bound $\mathbb{E}[(J - K)_+ \mid \mu] < 6$:* On the event $\{\widetilde{K} < J\}$, the definition of $\widetilde{K}$ and (3.5) give $U\, t r_\mu(X) \le t L_{\widetilde{K}}^\mu \le 6 \cdot 3^{-(J - \widetilde{K})/2}$ a.s. Taking logarithms (both sides are strictly positive a.s.) and applying $-\ln(t r_\mu(X)) \le Z^2/2$ from (3.7) yields, on $\{\widetilde{K} < J\}$:
   $$\frac{\ln 3}{2}\,(J - \widetilde{K}) \le \ln 6 - \ln U - \ln\bigl(t r_\mu(X)\bigr) \le \ln 6 - \ln U + \frac{Z^2}{2} \qquad \text{a.s. on } \{\widetilde{K} < J\}.$$
   On the complementary event $\{\widetilde{K} \ge J\}$, $(J - \widetilde{K})_+ = 0$ whereas $\ln 6 > 0$, $-\ln U \ge 0$ a.s., and $Z^2 / 2 \ge 0$ (note that the intermediate expression $\ln 6 - \ln U - \ln(t r_\mu(X))$ can be negative on $\{\widetilde{K} \ge J\}$ and is therefore restricted strictly to $\{\widetilde{K} < J\}$). Combining both events gives the global almost-sure inequality
   $$\frac{\ln 3}{2}\,(J - \widetilde{K})_+ \le \ln 6 - \ln U + \frac{Z^2}{2} \qquad \text{a.s.}$$
   Taking expectations (using $\mathbb{E}[-\ln U] = 1$ and $\mathbb{E}[Z^2] = 1$) gives
   $$\mathbb{E}\!\left[\,(J - K)_+ \,\middle|\, \mu\,\right] \le \frac{2\ln 6 + 3}{\ln 3} < 6,$$
   since $2\ln 6 + 3 < 6\ln 3 \iff e^3 < \frac{3^6}{6^2} = \frac{81}{4} = 20.25$ (true as $e < 2.72 \implies e^3 < 2.72^3 = 20.123648 < 20.25$).

2. *Lower bound on $\mathbb{E}[(K - J)_+ \mid \mu]$:* By definition of $\widetilde{K}$ and the second inequality of (3.5), $U\, t r_\mu(X) \le t L_{\widetilde{K}}^\mu \le 13 \cdot 3^{(\widetilde{K} - J)_+ / 2}$ a.s. Taking logarithms and expectations via (3.7) yields
   $$\frac{\ln 3}{2}\,\mathbb{E}\!\left[\,(K - J)_+ \,\middle|\, \mu\,\right] \ge \frac{m^2 - (1 - t^2)}{2} - 1 - \ln 13 > \frac{m^2 - 3 - 2\ln 13}{2},$$
   proving the left-hand inequality of (3.6).

3. *Upper bound on $\mathbb{E}[(K - J)_+ \mid \mu]$:* On $\{K = k\}$ with $k \ge J + 2$, writing $k = J + 2 + n$ ($n \ge 0$), acceptance implies $r_\mu(X_K) \ge L_{k-1}^\mu \ge S_{k-1}^\mu / w_{k-2} \ge S_k^\mu / w_{J+n}$ a.s. (since $U_k > 0$ a.s., so $\beta_k^\mu(X_k) > 0$ a.s.). Applying Lemma 3.1(4) ($w_{J+n} < \frac{8}{5}\, t\, 3^{-n/2}$) yields $t r_\mu(X_K) > \frac{5}{8} S_K^\mu\, 3^{(K - J - 2)/2}$ a.s. on $\{K \ge J + 2\}$. Taking logarithms gives
   $$\frac{\ln 3}{2}\,(K - J - 2)_+ \le \ln^+\!\bigl(t r_\mu(X_K)\bigr) - \ln S_K^\mu + \ln(8/5) \qquad \text{a.s.},$$
   which holds trivially on $\{K \le J + 1\}$ where the left-hand side is $0$ and every term on the right-hand side is nonnegative. By (3.7), $\ln^+(t r_\mu(X_K)) \le X_K^2 / 2$, so $\mathbb{E}[\ln^+(t r_\mu(X_K))] \le \mathbb{E}[(m + t Z)^2 / 2] = \frac{m^2 + t^2}{2} < \frac{m^2 + 1}{2}$. Combined with $\mathbb{E}[-\ln S_K^\mu] \le 1$ from (2.6),
   $$\mathbb{E}\!\left[\,(K - J)_+ \,\middle|\, \mu\,\right] \le 2 + \mathbb{E}\!\left[\,(K - J - 2)_+ \,\middle|\, \mu\,\right] < \frac{m^2}{\ln 3} + 2 + \frac{3 + 2\ln(8/5)}{\ln 3} < \frac{m^2}{\ln 3} + 5.6,$$
   using $\ln(8/5) = 2\operatorname{artanh}(3/13) < 2\left(\frac{3}{13} + \frac{9}{2197}\cdot\frac{1}{1 - 9/169}\right) = \frac{489}{1040} < 0.4702$ and $\ln 3 = 2\operatorname{artanh}(1/2) > 1 + \frac{1}{12} + \frac{1}{80} + \frac{1}{448} > 1.098$, whence $2 + \frac{3 + 2(0.4702)}{1.098} < 5.59 < 5.6$. $\square$

**Proof of Theorem 3(2)–(4).**
- *Part 2:* Using $K - J = (K - J)_+ - (J - K)_+$, Lemma 3.3 and Theorem 3(1) yield
  $$\mathbb{E}[K \mid \mu] < J(t) + \frac{m^2}{\ln 3} + 5.6 \le \log^*\!\left(\frac{1}{t}\right) + \frac{m^2}{\ln 3} + 6.6 < \log^*\!\left(\frac{1}{t}\right) + \frac{m^2}{\ln 3} + 7,$$
  and (using $\ln 13 = \ln 8 + \ln(13/8) < 3(0.6932) + 0.486 = 2.5656$, $\ln 3 > 1.0986 \implies \frac{3 + 2\ln 13}{\ln 3} < \frac{8.1312}{1.0986} < 7.41$)
  $$\mathbb{E}[K \mid \mu] > J(t) + \frac{m^2}{\ln 3} - 6 - \frac{3 + 2\ln 13}{\ln 3} > \log^*\!\left(\frac{1}{t}\right) + \frac{m^2}{\ln 3} - 15.41 > \log^*\!\left(\frac{1}{t}\right) + \frac{m^2}{\ln 3} - 16.$$
- *Part 3:* By the continuity induction in Section 1.4, each term $\mu \mapsto S_k^\mu$ is continuous on $\mathbb{R}$. On every compact interval $[-M, M] \subset \mathbb{R}$, $C_M \coloneqq \sup_{|\mu| \le M} r_\mu^* = \frac{s_P}{\rho}\exp\!\left(\frac{M^2}{2\sigma^2}\right) < \infty$ satisfies $0 \le S_{k+1}^\mu \le Q_\mu(\mathcal{H}_k^\mu) \le r_\mu^* P(\mathcal{H}_k^\mu) \le C_M w_k$ for all $k \ge 1$, with $\sum_{k=1}^\infty w_k < \infty$ by (2.3). By the Weierstrass M-test, $\mu \mapsto \mathbb{E}[K \mid \mu] = \sum_{k=1}^\infty S_k^\mu$ converges uniformly on every compact interval $[-M, M]$ and is therefore continuous (hence Borel measurable, and independent of the measurable covering bounds chosen). Under $\mu \sim \mathcal{N}(0, \sigma^2)$, $\mathbb{E}[m^2] = \frac{\sigma^2}{\sigma^2+\rho^2} = 1 - t^2 \in (0, 1)$, so $0 < \frac{\mathbb{E}[m^2]}{\ln 3} < \frac{1}{\ln 3} < 0.92$. Taking expectations in Part 2 (and noting $1/t = e^{I[X;\mu]}$) gives
  $$\log^*\!\left(e^{I[X;\mu]}\right) - 16 < \mathbb{E}_{\mu}\!\left[\mathbb{E}[K \mid \mu]\right] < \log^*\!\left(e^{I[X;\mu]}\right) + 6.6 + 0.92 < \log^*\!\left(e^{I[X;\mu]}\right) + 8.$$
  The averaged runtime diverges as $I[X;\mu] \to \infty$, uniformly in $(\sigma, \rho)$ and in the bounds. Set $e_0 \coloneqq 1$ and $e_{n+1} \coloneqq \exp(e_n)$, so that $\log^*(e_n) = n$ by induction on $n$. Given $M \in \mathbb{R}$, take an integer $n \ge \max(M + 16, 0)$ and $I_0 \coloneqq \ln e_n$. If $I[X;\mu] \ge I_0$, then $\log^*(e^{I[X;\mu]}) \ge \log^*(e_n) = n$ as $\log^*$ is nondecreasing, and the lower bound gives $\mathbb{E}_\mu[\mathbb{E}[K \mid \mu]] > n - 16 \ge M$.
- *Part 4:* First we prove the elementary uniform bound
  $$\log^*(e^I) \le 2 + \ln^+ I \qquad \forall I > 0. \tag{3.8}$$
  Indeed, $\log^*(y) \le y$ for all $y > 0$ by induction on $\log^*(y)$: if $0 < y \le 1$, then $\log^*(y) = 0 < y$; if $y > 1$, then $\ln y \in (0, y - 1]$ (since $e^{y-1} \ge y$) has $\log^*(\ln y) = \log^*(y) - 1$, so by induction $\log^*(y) = 1 + \log^*(\ln y) \le 1 + \ln y \le y$. Now let $I > 0$. If $I \le 1$, then $\log^*(e^I) = 1 + \log^*(I) = 1 \le 2 + \ln^+ I$; if $I > 1$, then $\ln I > 0$ and $\log^*(e^I) = 2 + \log^*(\ln I) \le 2 + \ln I = 2 + \ln^+ I$, proving (3.8).

  Now let $(\sigma_n, \rho_n, \mu_n)$ be ANY sequence with $D_n \coloneqq D_{\mathrm{KL}}[Q_{\mu_n} \,\Vert\, P_n] \to \infty$ and $r_n \coloneqq m_n^2 / (2 I_n) \to \theta \in [0, \infty]$, where $I_n \coloneqq \ln(1/t_n) > 0$. Since $D_n = I_n + \frac{m_n^2 - (1 - t_n^2)}{2}$ with $1 - t_n^2 \in (0, 1)$, we have
  $$0 < I_n \le I_n + \frac{m_n^2}{2} = D_n + \frac{1 - t_n^2}{2} < D_n + \frac{1}{2}.$$
  Hence for every $n$ with $D_n \ge 1$, (3.8) yields
  $$0 \le \frac{\log^*(1/t_n)}{D_n} = \frac{\log^*(e^{I_n})}{D_n} \le \frac{2 + \ln^+ I_n}{D_n} \le \frac{2 + \ln(D_n + 1/2)}{D_n} \xrightarrow{n \to \infty} 0,$$
  covering all bounded, diverging, and oscillating $(I_n)$ sequences uniformly without case-splitting. Dividing Part 2 by $D_n$ and using $\frac{I_n + m_n^2 / 2}{D_n} = 1 + \frac{1 - t_n^2}{2 D_n} \to 1$ gives
  $$\frac{\mathbb{E}[K \mid \mu_n]}{D_n} = \frac{m_n^2 / \ln 3}{I_n + m_n^2 / 2}\cdot\frac{I_n + m_n^2 / 2}{D_n} + o(1) = \frac{2}{\ln 3}\cdot\frac{r_n}{1 + r_n}\cdot(1 + o(1)) + o(1) \xrightarrow{n\to\infty} \frac{2}{\ln 3}\cdot\frac{\theta}{1 + \theta},$$
  by continuity of $r \mapsto \frac{r}{1+r}$ on $[0, \infty]$ (with $\frac{\infty}{1+\infty} = 1$).

  Finally, for $\mu = 0$ as $t \uparrow 1$ ($\lambda = \frac{1-t^2}{t^2} \downarrow 0$):
  $$D_{\mathrm{KL}}[Q_0 \,\Vert\, P] = \frac{1}{2}\!\left(\ln(1+\lambda) - \frac{\lambda}{1+\lambda}\right) = \frac{\lambda^2}{4} + \mathcal{O}(\lambda^3) = \frac{1}{4}(1 - t^2)^2 + \mathcal{O}\bigl((1 - t)^3\bigr) = (1 - t)^2 + \mathcal{O}\bigl((1 - t)^3\bigr),$$
  while $R_1 = \sqrt{\frac{\ln(1+\lambda)}{\lambda}} \to 1$ and $L_1^0 = 1$, so by the Mean Value Theorem,
  $$S_2^0 = Q_0([-R_1, R_1]) - P([-R_1, R_1]) = 2\Phi(R_1/t) - 2\Phi(R_1) = 2\phi(\xi_t)\, R_1\,\frac{1 - t}{t}$$
  for some $\xi_t \in (R_1, R_1/t)$. As $t \uparrow 1$, $\xi_t \to 1$ and $2\phi(\xi_t) R_1 / t \to 2\phi(1) = \sqrt{\frac{2}{\pi e}}$. Because $\mathbb{E}[K \mid 0] - 1 = \sum_{k=2}^\infty S_k^0 \ge S_2^0$, we obtain
  $$\frac{\mathbb{E}[K \mid 0] - 1}{D_{\mathrm{KL}}[Q_0 \,\Vert\, P]} \ge \frac{S_2^0}{D_{\mathrm{KL}}[Q_0 \,\Vert\, P]} \sim \sqrt{\frac{2}{\pi e}}\,(1 - t)^{-1} \xrightarrow{t \uparrow 1} +\infty,$$
  ruling out any uniform bound $\mathbb{E}[K \mid \mu] \le 1 + C\, D_{\mathrm{KL}}[Q_\mu \,\Vert\, P]$. $\square$

---

## Section 4: Proof of Theorem 4 (Bounded Marginal Index Entropy, Exact Excess Decomposition, and Ideal Bound-Mass Cost)

The key observation linking Theorems 3 and 4 is that the 1D crossover index $J(t)$ is **deterministic** (depending only on $\sigma, \rho$, not on $\mu$): translating the accepted index $K$ to $Z \coloneqq K - J(t)$ shifts its mean by $J(t) = \log^*(e^{I[X;\mu]}) + \mathcal{O}(1)$ while leaving its marginal Shannon entropy **unchanged** ($H[K] = H[Z]$). Because Lemma 3.3 controls both $(J(t) - K)_+$ and $(K - J(t))_+$, the centered variable $Z$ has uniformly bounded first absolute moment $\mathbb{E}[|Z|] < 12.6$ under the Gaussian prior $\mu \sim \mathcal{N}(0, \sigma^2)$, forcing $\sup_{\sigma, \rho} H[K] < 4.3$ nats even as $\mathbb{E}[K] \to \infty$. Simultaneously, the accepted-layer joint density (1.11) yields an exact four-term nonnegative excess decomposition of $H[K] + \mathbb{E}[-\ln P(B_K)] - I[X; \mu]$ in every dimension $d \ge 1$, eliminating the negative slack in the combined lower bound.

**Proof of Theorem 4(1).**
Let $d = 1$. The pointwise bounds $\mathbb{E}[(J(t) - K)_+ \mid \mu] < 6$ and $\mathbb{E}[(K - J(t))_+ \mid \mu] < \frac{m^2}{\ln 3} + 5.6$ are proved in Lemma 3.3. Adding them gives $\mathbb{E}[|K - J(t)| \mid \mu] < \frac{m^2}{\ln 3} + 11.6$. For each $k \ge 1$, $\mu \mapsto p_k(\mu) \coloneqq S_k^\mu - S_{k+1}^\mu \ge 0$ is continuous (hence Borel measurable) on $\mathbb{R}$, so $\mu \mapsto \mathbb{E}[|K - J(t)| \mid \mu] = \sum_{k=1}^\infty |k - J(t)| p_k(\mu)$ is a countable sum of nonnegative measurable functions, hence Borel measurable (and independent of the measurable covering bounds chosen). Taking expectations over $\mu \sim \mathcal{N}(0, \sigma^2)$ (where $\mathbb{E}[m^2] = 1 - t^2 < 1$ and $\frac{1}{\ln 3} < 0.92$) yields
$$\mathbb{E}_{\mu \sim \mathcal{N}(0, \sigma^2)}\!\left[\,\mathbb{E}\!\left[\,|K - J(t)| \,\middle|\, \mu\,\right]\,\right] < 11.6 + \frac{1}{\ln 3} < 12.6 \qquad \forall \sigma > 0,\; \rho > 0. \qquad \square$$

**Proof of Theorem 4(2).**
Let $d = 1$ and fix $\sigma > 0$ and $\rho > 0$. By Tonelli's theorem, the marginal probabilities $p_k \coloneqq \int_{\mathbb{R}} p_k(\mu)\, d\mathcal{N}(0, \sigma^2)(\mu)$ ($k \ge 1$) satisfy $\sum_{k=1}^\infty p_k = \int_{\mathbb{R}} \sum_{k=1}^\infty p_k(\mu)\, d\mathcal{N}(0, \sigma^2)(\mu) = 1$. Let $Z \coloneqq K - J(t) \in \mathbb{Z}$ under the marginal distribution $p_Z(n) \coloneqq \mathbb{P}[K = J(t) + n]$ ($n \in \mathbb{Z}$, with $p_Z(n) = 0$ for $J(t) + n \le 0$). Because $J(t)$ is deterministic (independent of $\mu$), Shannon entropy is invariant under translation: $H[K] = H[Z]$. By Part 1, $M \coloneqq \mathbb{E}[|Z|] < 12.6$ (if $M = 0$, $Z$ is degenerate and $H[K] = 0 < 4.3$; assume $M > 0$).

Set $\beta \coloneqq \frac{M}{M + 1} \in (0, 1)$ and define the two-sided geometric probability distribution $q_\beta(n) \coloneqq \frac{1 - \beta}{1 + \beta}\,\beta^{|n|}$ on $\mathbb{Z}$ (which sums to $\frac{1-\beta}{1+\beta}\bigl(1 + \frac{2\beta}{1-\beta}\bigr) = 1$). Because $\ln(q/p) \le q/p - 1$ for all $p, q > 0$, we have $p\ln(1/p) \le p\ln(1/q) + q - p$ for every $n \in \mathbb{Z}$ with $p_Z(n) > 0$. Since $\sum_{n \in \mathbb{Z}} p_Z(n) |n| = M < \infty$, the cross-entropy sum $\sum_{n \in \mathbb{Z}} p_Z(n)\ln(1/q_\beta(n))$ is finite, and summing over $n \in \mathbb{Z}$ gives Gibbs' inequality:
$$H[K] = H[Z] = \sum_{n \in \mathbb{Z}} p_Z(n)\ln\!\left(\frac{1}{p_Z(n)}\right) \le \sum_{n \in \mathbb{Z}} p_Z(n)\ln\!\left(\frac{1}{q_\beta(n)}\right) = \ln\!\left(\frac{1 + \beta}{1 - \beta}\right) + M\ln\!\left(\frac{1}{\beta}\right).$$
Substituting $\beta = \frac{M}{M + 1}$ gives $\frac{1 + \beta}{1 - \beta} = 2M + 1$ and $M\ln\bigl(1 + \frac{1}{M}\bigr) < 1$ (since $\ln(1 + u) < u$ for $u > 0$). Therefore, since $M < 12.6$:
$$H[K] < \ln(2 M + 1) + 1 < \ln(26.2) + 1 < 4.3 \text{ nats},$$
using $e > 2.718 \implies e^3 > 20.079$ and $e^{0.3} > 1 + 0.3 + 0.045 + 0.0045 = 1.3495 \implies e^{3.3} > 27.09 > 26.2$. $\square$

**Proof of Theorem 4(3).**
Fix any integer $d \ge 1$ and reals $\sigma > 0$, $\rho > 0$. First note the elementary one-sided geometric entropy bound: for any discrete random variable $N \in \mathbb{Z}_{\ge 1}$ with finite mean $\bar{N} = \mathbb{E}[N] \in [1, \infty)$, $H[N] \le \ln \bar{N} + 1 < \infty$. Indeed, if $\bar{N} = 1$ then $N = 1$ a.s. and $H[N] = 0$; if $\bar{N} > 1$, taking $q(k) \coloneqq \frac{1}{\bar{N}}\bigl(1 - \frac{1}{\bar{N}}\bigr)^{k-1}$ ($k \ge 1$) and summing $p_k\ln(1/p_k) \le p_k\ln(1/q(k)) + q(k) - p_k$ over $k \ge 1$ yields
$$H[N] \le \ln \bar{N} + (\bar{N} - 1)\ln\!\left(1 + \frac{1}{\bar{N} - 1}\right) < \ln \bar{N} + 1 < \infty. \tag{4.1}$$

1. **Pointwise support, positivity, finiteness, and exact decomposition at fixed $\mu_0 \in \mathbb{R}^d$.**
   Fix $\mu_0 \in \mathbb{R}^d$ and any covering equal-mass bounds $(B_k)_{k \ge 1}$ with $P(B_k) = w_{k-1}$ and $\mathcal{H}_{k-1}^{\mu_0} \subseteq B_k$. By Theorem 1(2) and (1.11), for every $k \ge 1$ we have $S_k^{\mu_0} \in (0, 1]$, $w_{k-1} \in (0, 1]$, $P(\mathcal{H}_k^{\mu_0}) > 0$, and the sub-probability density of $(K = k, X_K)$ with respect to $P$ is
   $$\alpha_k^{\mu_0}(x) = \frac{S_k^{\mu_0}}{w_{k-1}}\,\mathbf{1}_{B_k}(x)\,\beta_k^{\mu_0}(x) = \mathbf{1}_{\mathcal{H}_{k-1}^{\mu_0}}(x)\,\min\!\left(r_{\mu_0}(x) - L_{k-1}^{\mu_0},\, \frac{S_k^{\mu_0}}{w_{k-1}}\right), \tag{4.2}$$
   where $\beta_k^{\mu_0}(x) = \operatorname{clip}_{[0, 1]}\!\left(w_{k-1}\,\frac{r_{\mu_0}(x) - L_{k-1}^{\mu_0}}{S_k^{\mu_0}}\right)$ is independent of the choice of covering set $B_k$ (since $P(B_k) = w_{k-1}$).
   - *Strict positivity of $p_k(\mu_0)$:* On $\mathcal{H}_k^{\mu_0}$, $r_{\mu_0}(x) \ge L_k^{\mu_0} = L_{k-1}^{\mu_0} + S_k^{\mu_0}/w_{k-1}$, so $\alpha_k^{\mu_0}(x) = S_k^{\mu_0}/w_{k-1} > 0$. Integrating over $\mathcal{H}_k^{\mu_0}$ gives $p_k(\mu_0) = \int_{\mathbb{R}^d} \alpha_k^{\mu_0}\, dP \ge \frac{S_k^{\mu_0}}{w_{k-1}} P(\mathcal{H}_k^{\mu_0}) > 0$ for every $k \ge 1$. Since $\sum_{k=1}^\infty p_k(\mu_0) = 1$, every $p_k(\mu_0) \in (0, 1)$.
   - *Support and clipped acceptance:* Define the open set $E_k^{\mu_0} \coloneqq \{x \in \mathbb{R}^d : r_{\mu_0}(x) > L_{k-1}^{\mu_0}\} = \{x \in \mathbb{R}^d : \alpha_k^{\mu_0}(x) > 0\}$ ($E_1^{\mu_0} = \mathbb{R}^d$ and $E_k^{\mu_0} \subseteq \mathcal{H}_{k-1}^{\mu_0} \subseteq B_k$ for all $k \ge 1$, with equality in the first inclusion at $k=1$). Because $\alpha_k^{\mu_0}$ vanishes outside $E_k^{\mu_0}$, $\mathbb{P}[K = k, X_K \notin E_k^{\mu_0} \mid \mu = \mu_0] = 0$ for every $k \ge 1$. Summing over $k \ge 1$ shows that almost surely $X_K \in E_K^{\mu_0} \subseteq B_K$, $S_K^{\mu_0} \in (0, 1]$, and $\beta_K^{\mu_0}(X_K) \in (0, 1]$.
   - *Finiteness of LHS terms:* By Theorem 2(2), $\mathbb{E}[K \mid \mu = \mu_0] < \infty$, so (4.1) gives $H[K \mid \mu = \mu_0] < \infty$. By Theorem 2(1), $c_*(d, \lambda) \coloneqq \inf_{n \ge 0} e^{\gamma_d n} w_n > 0$, whence $0 \le -\ln w_{k-1} \le -\ln c_*(d, \lambda) + \gamma_d(k - 1)$ for every $k \ge 1$, giving
     $$0 \le \mathbb{E}\!\left[-\ln P(B_K) \,\middle|\, \mu = \mu_0\right] \le -\ln c_*(d, \lambda) + \gamma_d\bigl(\mathbb{E}[K \mid \mu = \mu_0] - 1\bigr) < \infty. \tag{4.3}$$
   - *Per-layer KL identity and finiteness:* For each fixed $k \ge 1$, the conditional law $Q_{\mu_0, k} = \mathcal{L}(X_K \mid K = k, \mu = \mu_0)$ has Radon–Nikodym derivative with respect to $P$ given by
     $$g_k^{\mu_0}(x) \coloneqq \frac{dQ_{\mu_0, k}}{dP}(x) = \frac{\alpha_k^{\mu_0}(x)}{p_k(\mu_0)} = \frac{S_k^{\mu_0}\,\mathbf{1}_{B_k}(x)\,\beta_k^{\mu_0}(x)}{p_k(\mu_0)\, w_{k-1}} \le \frac{S_k^{\mu_0}}{p_k(\mu_0)\, w_{k-1}} \eqqcolon M_{k, \mu_0} < \infty.$$
     Since $s|\ln s| \le e^{-1}$ on $(0, 1]$ and $s|\ln s| \le s\ln^+ M_{k, \mu_0}$ on $[1, M_{k, \mu_0}]$, we have $\int g_k^{\mu_0} |\ln g_k^{\mu_0}|\, dP \le e^{-1} + \ln^+ M_{k, \mu_0} < \infty$, so $D_{\mathrm{KL}}[Q_{\mu_0, k} \,\Vert\, P] = \int_{E_k^{\mu_0}} g_k^{\mu_0}\ln g_k^{\mu_0}\, dP \in [0, \infty)$ is finite (nonnegative since $s\ln s - s + 1 \ge 0$ and $\int g_k^{\mu_0}\, dP = 1$). On $E_k^{\mu_0}$ (which has $Q_{\mu_0, k}$-measure $1$), taking logarithms in $g_k^{\mu_0}(x) = \frac{S_k^{\mu_0}\beta_k^{\mu_0}(x)}{p_k(\mu_0) w_{k-1}}$ gives
     $$-\ln \beta_k^{\mu_0}(x) = -\ln p_k(\mu_0) - \ln w_{k-1} + \ln S_k^{\mu_0} - \ln g_k^{\mu_0}(x) \ge 0.$$
     Because the right-hand side is a constant minus an $L^1(Q_{\mu_0, k})$ function, $-\ln \beta_k^{\mu_0} \in L^1(Q_{\mu_0, k})$ and integrating against $dQ_{\mu_0, k}$ gives, for every $k \ge 1$,
     $$-\ln p_k(\mu_0) - \ln w_{k-1} = D_{\mathrm{KL}}[Q_{\mu_0, k} \,\Vert\, P] + \bigl(-\ln S_k^{\mu_0}\bigr) + \mathbb{E}\!\left[-\ln \beta_k^{\mu_0}(X_K) \,\middle|\, K = k,\, \mu = \mu_0\right].$$
     Multiplying by $p_k(\mu_0) > 0$ and summing over $k \ge 1$: the left-hand sum equals $H[K \mid \mu = \mu_0] + \mathbb{E}[-\ln P(B_K) \mid \mu = \mu_0] < \infty$, while every term on the right-hand side is nonnegative. Hence all three right-hand series converge to finite nonnegative limits and satisfy
     $$H[K \mid \mu = \mu_0] + \mathbb{E}\!\left[-\ln P(B_K) \,\middle|\, \mu = \mu_0\right] = \sum_{k=1}^\infty p_k(\mu_0)\, D_{\mathrm{KL}}[Q_{\mu_0, k} \,\Vert\, P] + \mathbb{E}\!\left[-\ln S_K^{\mu_0} \,\middle|\, \mu = \mu_0\right] + \mathbb{E}\!\left[-\ln \beta_K^{\mu_0}(X_K) \,\middle|\, \mu = \mu_0\right]. \tag{4.4}$$
   - *Splitting $\sum_k p_k(\mu_0) D_{\mathrm{KL}}[Q_{\mu_0, k} \,\Vert\, P]$ into $D_{\mathrm{KL}}[Q_{\mu_0} \,\Vert\, P] + I(X_K; K \mid \mu = \mu_0)$:* Because $r_{\mu_0}(x) > 0$ everywhere on $\mathbb{R}^d$, $Q_{\mu_0, k} \ll Q_{\mu_0}$ with density $h_k^{\mu_0}(x) \coloneqq \frac{dQ_{\mu_0, k}}{dQ_{\mu_0}}(x) = \frac{\alpha_k^{\mu_0}(x)}{p_k(\mu_0) r_{\mu_0}(x)}$. Since $\sum_{k=1}^\infty \alpha_k^{\mu_0}(x) = r_{\mu_0}(x)$ $P$-a.e., we have $0 \le h_k^{\mu_0}(x) \le 1/p_k(\mu_0)$ $Q_{\mu_0}$-a.e., so $h_k^{\mu_0} |\ln h_k^{\mu_0}| \in L^1(Q_{\mu_0})$ and $0 \le D_{\mathrm{KL}}[Q_{\mu_0, k} \,\Vert\, Q_{\mu_0}] \le \ln(1/p_k(\mu_0)) < \infty$. Furthermore, $p_k(\mu_0)\, dQ_{\mu_0, k} \le dQ_{\mu_0}$ and $\ln r_{\mu_0} \in L^1(Q_{\mu_0})$ (quadratic in $x$ under Gaussian $Q_{\mu_0}$), so $\ln r_{\mu_0} \in L^1(Q_{\mu_0, k})$. Integrating $\ln g_k^{\mu_0} = \ln h_k^{\mu_0} + \ln r_{\mu_0}$ over $E_k^{\mu_0}$ against $dQ_{\mu_0, k}$ yields
     $$D_{\mathrm{KL}}[Q_{\mu_0, k} \,\Vert\, P] = D_{\mathrm{KL}}[Q_{\mu_0, k} \,\Vert\, Q_{\mu_0}] + \int_{\mathbb{R}^d} \ln r_{\mu_0}(x)\, dQ_{\mu_0, k}(x).$$
     Multiplying by $p_k(\mu_0)$ and summing over $k \ge 1$: we have $\sum_{k=1}^\infty p_k(\mu_0)\int |\ln r_{\mu_0}|\, dQ_{\mu_0, k} = \int (\sum_{k=1}^\infty \alpha_k^{\mu_0}) |\ln r_{\mu_0}|\, dP = \int |\ln r_{\mu_0}|\, dQ_{\mu_0} < \infty$, so Fubini's theorem gives $\sum_{k=1}^\infty p_k(\mu_0)\int \ln r_{\mu_0}\, dQ_{\mu_0, k} = \int \ln r_{\mu_0}\, dQ_{\mu_0} = D_{\mathrm{KL}}[Q_{\mu_0} \,\Vert\, P]$, while the first sum converges to $I(X_K; K \mid \mu = \mu_0) \in [0, H[K \mid \mu = \mu_0]]$. Substituting into (4.4) yields the exact finite pointwise identity:
     $$H[K \mid \mu = \mu_0] + \mathbb{E}\!\left[-\ln P(B_K) \,\middle|\, \mu = \mu_0\right] - D_{\mathrm{KL}}[Q_{\mu_0} \,\Vert\, P] = I(X_K; K \mid \mu = \mu_0) + \mathbb{E}\!\left[-\ln S_K^{\mu_0} \,\middle|\, \mu = \mu_0\right] + \mathbb{E}\!\left[-\ln \beta_K^{\mu_0}(X_K) \,\middle|\, \mu = \mu_0\right]. \tag{4.5}$$
   - *Strict positivity:* Since $p_1(\mu_0), p_2(\mu_0) \in (0, 1)$, we have $S_2^{\mu_0} = 1 - p_1(\mu_0) \in (0, 1)$, so $\mathbb{E}[-\ln S_K^{\mu_0} \mid \mu = \mu_0] \ge p_2(\mu_0)(-\ln S_2^{\mu_0}) > 0$. Likewise, at $k = 1$, $E_1^{\mu_0} \setminus \mathcal{H}_1^{\mu_0} = \{x \in \mathbb{R}^d : r_{\mu_0}(x) < 1\}$ is nonempty and open (since $r_{\mu_0}(x) \to 0$ as $\|x\| \to \infty$), so it has positive $P$-measure, and on it $\alpha_1^{\mu_0}(x) = r_{\mu_0}(x) > 0$ and $-\ln \beta_1^{\mu_0}(x) = -\ln r_{\mu_0}(x) > 0$; thus $\mathbb{E}[-\ln \beta_K^{\mu_0}(X_K) \mid \mu = \mu_0] > 0$. Hence the right-hand side of (4.5) is strictly positive.

2. **Gaussian-prior marginal decomposition under $\mu \sim \pi = \mathcal{N}(0, \sigma^2 I_d)$.**
   If $\mu \sim \mathcal{N}(0, \sigma^2 I_d)$ and $Z \sim \mathcal{N}(0, \rho^2 I_d)$ are independent, then $X = \mu + Z$ has $X \mid \mu \sim Q_\mu$, and marginally $X \sim \mathcal{N}(0, (\sigma^2 + \rho^2) I_d) = P$, that is, $\int Q_{\mu_0}(A)\, d\pi(\mu_0) = P(A)$ for every Borel set $A$.
   Let $(B_k(\mu))_{k \ge 1}$ be any Borel-measurable covering equal-mass bounds (such as $B_k^{\mathrm{ball}}(\mu)$ or, for $d = 1$, $B_k^{\mathrm{cdf}}(\mu)$). By the continuity induction in Section 1.4, for every $k \ge 1$ the maps $\mu \mapsto L_k^\mu$, $\mu \mapsto S_k^\mu$, and $\mu \mapsto p_k(\mu) \in (0, 1)$ are continuous on $\mathbb{R}^d$, and $(\mu, x) \mapsto \alpha_k^\mu(x)$ and $(\mu, x) \mapsto \beta_k^\mu(x)$ are jointly Borel measurable on $\mathbb{R}^d \times \mathbb{R}^d$.
   - *Finiteness of marginal LHS:* By Theorem 2(2), $\mathbb{E}[K] = \int \mathbb{E}[K \mid \mu = \mu_0]\, d\pi(\mu_0) \le \frac{1}{\gamma_d} I_d + 3 + \frac{1 + e^{-1} + \ln^+ M_d}{\gamma_d} < \infty$, so (4.1) yields $H[K] < \infty$, and integrating (4.3) yields $0 \le \mathbb{E}[-\ln P(B_K)] \le -\ln c_*(d, \lambda) + \gamma_d(\mathbb{E}[K] - 1) < \infty$. Also $\int D_{\mathrm{KL}}[Q_{\mu_0} \,\Vert\, P]\, d\pi(\mu_0) = I_d = I[X; \mu] \in (0, \infty)$.
   - *Exact marginal entropy excess $H[K] - \mathbb{E}_\mu[H[K \mid \mu]] = I(K; \mu)$:* Set $p_k \coloneqq \int_{\mathbb{R}^d} p_k(\mu_0)\, d\pi(\mu_0) \in (0, 1)$. By concavity of $s \mapsto -s\ln s$ on $(0, 1)$ and Jensen's inequality, $0 \le \int p_k(\mu_0)(-\ln p_k(\mu_0))\, d\pi(\mu_0) \le p_k(-\ln p_k)$ for every $k \ge 1$. Summing via Tonelli's theorem gives $0 \le \mathbb{E}_\mu[H[K \mid \mu]] \le H[K] < \infty$. Because $x\ln(x/y) + y - x \ge 0$ for all $x, y > 0$ and $\sum_{k=1}^\infty p_k(\mu_0) = \sum_{k=1}^\infty p_k = 1$, subtracting termwise and applying Tonelli's theorem yields
     $$H[K] - \mathbb{E}_\mu\!\left[H[K \mid \mu]\right] = \sum_{k=1}^\infty \int_{\mathbb{R}^d} \left(p_k(\mu_0)\ln\frac{p_k(\mu_0)}{p_k} + p_k - p_k(\mu_0)\right) d\pi(\mu_0) = \int_{\mathbb{R}^d} \sum_{k=1}^\infty p_k(\mu_0)\ln\frac{p_k(\mu_0)}{p_k}\, d\pi(\mu_0) = I(K; \mu) \in [0, H[K]].$$
     For $\pi$-almost every $\mu_0$ the series $\sum_k p_k(\mu_0)\ln\frac{p_k(\mu_0)}{p_k}$ converges absolutely. Indeed, by Tonelli's theorem $\int \sum_k p_k(\mu_0)(-\ln p_k)\, d\pi(\mu_0) = \sum_k p_k(-\ln p_k) = H[K] < \infty$, so $\sum_k p_k(\mu_0)(-\ln p_k) < \infty$ for $\pi$-almost every $\mu_0$, and $\sum_k p_k(\mu_0)(-\ln p_k(\mu_0)) = H[K \mid \mu = \mu_0] < \infty$ for every $\mu_0$; the terms of both series are nonnegative.
   - *Measurability and integrability of the remaining excess terms:*
     - $\mu_0 \mapsto \mathbb{E}[-\ln S_K^{\mu_0} \mid \mu = \mu_0] = \sum_{k=1}^\infty p_k(\mu_0)(-\ln S_k^{\mu_0}) \in (0, 1]$ is a countable sum of nonnegative continuous functions (bounded by $1$ by (2.6)), hence Borel measurable with expectation in $(0, 1]$.
     - For each $k \ge 1$, $(\mu_0, x) \mapsto \alpha_k^{\mu_0}(x)(-\ln \beta_k^{\mu_0}(x))\mathbf{1}_{\{\alpha_k^{\mu_0}(x) > 0\}} \ge 0$ is nonnegative and jointly Borel measurable, so by Tonelli's theorem $\mu_0 \mapsto \mathbb{E}[-\ln \beta_K^{\mu_0}(X_K) \mid \mu = \mu_0]$ is strictly positive and Borel measurable.
     - For each $k \ge 1$, $(\mu_0, x) \mapsto \bigl(h_k^{\mu_0}(x)\ln h_k^{\mu_0}(x) + 1 - h_k^{\mu_0}(x)\bigr) r_{\mu_0}(x) \ge 0$ is nonnegative and jointly Borel measurable and integrates in $x$ against $dP$ to $D_{\mathrm{KL}}[Q_{\mu_0, k} \,\Vert\, Q_{\mu_0}]$, so by Tonelli's theorem $\mu_0 \mapsto I(X_K; K \mid \mu = \mu_0)$ is nonnegative and Borel measurable.
   Integrating (4.5) over $\mu_0 \sim \pi$ (every term on the left-hand side is in $L^1(\pi)$ and every term on the right-hand side is nonnegative and Borel measurable, hence in $L^1(\pi)$) and adding $H[K] - \mathbb{E}_\mu[H[K \mid \mu]] = I(K; \mu)$ to both sides yields the exact finite marginal decomposition
   $$H[K] + \mathbb{E}\!\left[-\ln P(B_K)\right] - I[X; \mu] = I(K; \mu) + I(X_K; K \mid \mu) + \mathbb{E}\!\left[-\ln S_K^\mu\right] + \mathbb{E}\!\left[-\ln \beta_K^\mu(X_K)\right] > 0,$$
   with strict positivity from $\mathbb{E}[-\ln S_K^\mu] > 0$ and $\mathbb{E}[-\ln \beta_K^\mu(X_K)] > 0$. $\square$

**Proof of Theorem 4(4).**
Let $d = 1$. Fix $\sigma > 0$, $\rho > 0$, and $\mu \in \mathbb{R}$, with covering equal-mass bounds $P(B_k) = w_{k-1}$.

1. *Pointwise lower bound:* Using the coupling $(\widetilde{K}, X) \stackrel{d}{=} (K, X_K)$ of Lemma 3.2(1) and (3.4), we have $U\, r_\mu(X) \le L_{\widetilde{K}}^\mu < \frac{33}{10\, P(B_{\widetilde{K}})}$ a.s. Taking logarithms (both sides strictly positive a.s.) gives
   $$-\ln P(B_{\widetilde{K}}) > \ln r_\mu(X) + \ln U - \ln(3.3) \qquad \text{a.s.}$$
   Taking expectations (noting $\mathbb{E}[\ln r_\mu(X)] = D_{\mathrm{KL}}[Q_\mu \,\Vert\, P]$ and $\mathbb{E}[\ln U] = -1$) yields
   $$\mathbb{E}\!\left[\,-\ln P(B_K) \,\middle|\, \mu\,\right] > D_{\mathrm{KL}}[Q_\mu \,\Vert\, P] - 1 - \ln(3.3) > D_{\mathrm{KL}}[Q_\mu \,\Vert\, P] - 2.2,$$
   since $\ln(3.3) < 1.2$, as $e^{1.2} > \sum_{j=0}^{5} \frac{1.2^j}{j!} = 1 + 1.2 + 0.72 + 0.288 + 0.0864 + 0.020736 = 3.315136 > 3.3$.

2. *Pointwise upper bound:* Compare $-\ln P(B_k) = -\ln w_{k-1}$ with $I = \ln(1/t)$ for every $k \ge 1$:
   - If $1 \le k \le J$: since $w_0 > w_1 > \cdots > w_J$ and $w_J > \frac{3}{20}\, t$ by Lemma 3.1(4), we have $w_{k-1} > w_J > \frac{3}{20}\, t$, hence $-\ln w_{k-1} - I = \ln(t / w_{k-1}) < \ln(20/3)$.
   - If $k \ge J + 1$: write $k = J + 1 + n$ ($n \ge 0$). By Lemma 3.1(4), $w_{k-1} = w_{J+n} > \frac{3}{20}\, t\, 3^{-n/2}$, so
     $$-\ln w_{k-1} - I < \ln\!\left(\frac{20}{3}\right) + \frac{\ln 3}{2}\, n < \ln\!\left(\frac{20}{3}\right) + \frac{\ln 3}{2}\,(k - J)_+.$$
   Thus $-\ln P(B_K) \le I + \ln(20/3) + \frac{\ln 3}{2}(K - J)_+$ holds on $\{K<\infty\}$, hence almost surely by Theorem 1(5). Taking expectations and substituting the upper bound $\frac{\ln 3}{2}\mathbb{E}[(K - J)_+ \mid \mu] < \frac{m^2}{2} + \ln 3 + \frac{3}{2} + \ln(8/5)$ from the proof of Lemma 3.3 gives
   $$\begin{aligned}
   \mathbb{E}\!\left[\,-\ln P(B_K) \,\middle|\, \mu\,\right]
   &< I + \frac{m^2}{2} + \ln\!\left(\frac{20}{3}\right) + \ln 3 + \frac{3}{2} + \ln\!\left(\frac{8}{5}\right) \\
   &= D_{\mathrm{KL}}[Q_\mu \,\Vert\, P] + \frac{1 - t^2}{2} + \ln 32 + \frac{3}{2} \\
   &< D_{\mathrm{KL}}[Q_\mu \,\Vert\, P] + 2 + \ln 32 < D_{\mathrm{KL}}[Q_\mu \,\Vert\, P] + 5.5,
   \end{aligned}$$
   where we simplified $\ln(20/3) + \ln 3 + \ln(8/5) = \ln(\frac{20}{3}\cdot 3 \cdot \frac{8}{5}) = \ln 32$, used $\frac{1-t^2}{2} < \frac{1}{2}$, and noted $\ln 32 < 3.5$ since $e > 2.718 \implies e^3 > 20.079$ and $1.648^2 = 2.715904 < 2.718 < e \implies e^{3.5} = e^3 \sqrt{e} > 20.079 \cdot 1.648 > 33.09 > 32$.

3. *Gaussian-prior average and sharpened combined information bound:* Because $\mu \mapsto \mathbb{E}[-\ln P(B_K) \mid \mu] = \sum_{k=1}^\infty (-\ln w_{k-1}) p_k(\mu)$ is a countable sum of nonnegative continuous functions, it is Borel measurable. Averaging both pointwise inequalities over $\mu \sim \mathcal{N}(0, \sigma^2)$ (where $\mathbb{E}_\mu[D_{\mathrm{KL}}[Q_\mu \,\Vert\, P]] = I[X; \mu]$) gives $I[X;\mu] - 2.2 < \mathbb{E}_\mu[-\ln P(B_K)] < I[X;\mu] + 5.5$. Adding $H[K] < 4.3$ from Part 2 gives the upper bound $H[K] + \mathbb{E}_\mu[-\ln P(B_K)] < I[X; \mu] + 9.8$, while Part 3 gives the sharp lower bound $H[K] + \mathbb{E}_\mu[-\ln P(B_K)] > I[X; \mu]$. Together,
   $$I[X; \mu] < H[K] + \mathbb{E}_{\mu \sim \mathcal{N}(0, \sigma^2)}\!\left[-\ln P(B_K)\right] < I[X; \mu] + 9.8 \qquad \forall \sigma > 0,\; \rho > 0. \qquad \square$$
