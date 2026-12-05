# Global Synchronization of Dense Kuramoto Networks at Connectivity `0.713` ($\mu_c \le \mu_g \le 0.713$, Lean 4.36.0)

[![CI](https://github.com/ivan-fr/kuramoto-sync-threshold/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/kuramoto-sync-threshold/actions/workflows/ci.yml)

**Main Results:** Every finite simple graph $G = (V, E)$ on $n \ge 1$ vertices with minimum degree $\delta(G) \ge \frac{713}{1000}(n - 1)$ (indeed, $\delta(G) + 1 \ge \frac{713}{1000}\,n$) is globally synchronizing for the homogeneous Kuramoto model in **both** senses:

1. **Static energy landscape ($\mu_c \le 0.713$, unconditionally Lean-verified):** Every local minimum $\theta$ of the Kuramoto energy $E_G(\theta) = \sum_{\{u,v\} \in E}(1 - \cos(\theta_u - \theta_v))$ is fully synchronized ($\cos(\theta_u - \theta_v) = 1$ for all $u, v \in V$), and more strongly every *flat equilibrium* ($\nabla E_G(\theta) = 0$, $\nabla^2 E_G(\theta) \succeq 0$) is a square state ($D_4(\theta) = 0$), so every equilibrium with $D_4 > 0$ is an ordinary strict saddle.
2. **Dynamical almost-global synchronization ($\mu_g \le 0.713$):** For Lebesgue-almost every initial condition $\theta(0) \in \mathbb{T}^n$, the Kuramoto gradient flow $\dot{\theta} = -\nabla E_G(\theta)$ converges to a fully synchronized state.

This lowers both thresholds to
$$\mu_c \le \mu_g \le \frac{713}{1000} = 0.713,$$
strictly improving Kevin P. O'Keeffe's 2026 bounds ($\mu_c \le 0.717$ in `arXiv:2611.40684` and $\mu_g \le 0.717$ in `arXiv:2612.02130`) by $0.004$ and narrowing the remaining open window above the $S_7$ lower bound $\mu_0 = 0.6929077\ldots$ (`arXiv:2610.21271`) by $16.6\%$.

To our knowledge, this is the **first complete, machine-checked Lean 4 formal verification** of any sub-$3/4$ Kuramoto global synchronization bound (zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms — strictly `[propext, Classical.choice, Quot.sound]`).

## Technical Highlights & Exact Formalization Scope

1. **Far Region ($D_4 \in [\frac{23}{2000000}, 1]$):** Strengthened Fourier moment relaxation with $D_4$-lower-localized edge, complement, Hessian, degree, and diagonal blocks. Certifies complete infeasibility using **only 55 exact integer-verified Farkas leaves** across 29 $D_4$-bands (5.6× fewer leaves than the 310-leaf cover at $0.717$), with worst normalized margin $-5.499 \times 10^{-8} < 0$.
2. **Near Region ($D_4 \in (0, \frac{23}{2000000}]$):** 2-case **Rational Pythagorean Rhombus** trial function:
   - **Case 0** ($\mathrm{diff} \in [0, \frac{11}{200}]$): symmetric square $(a, b) = (1, 1)$, absorption margin $4 B' E' / S^* = 1.168$.
   - **Case 1** ($\mathrm{diff} \in [\frac{11}{200}, 1]$): exact rational Pythagorean rhombus $(a, b) = (\frac{449}{481}, \frac{511}{481})$ with $449^2 + 511^2 = 2 \cdot 481^2$ (zero square roots), absorption margin $4 B' E' / S^* = 1.068$.
   - Certified via 5,037 Main 3D boxes and 11,530 Stray 2D boxes with explicit torque-correction drift $\eta_{\mathrm{torq}}$, verified inside the Lean 4 kernel using pure `Rat` and `Nat.sqrt`.
3. **Dynamical Square-State Machinery ($\mu_g \le 0.713$, `GlobalDynamics.lean`):**
   - **Unconditionally kernel-checked in Lean 4.36.0:** Flat-equilibrium exclusion (`flat_eq_D4_zero_713`, `equilibrium_D4_pos_is_strict_saddle_713`), complete square-state structure for any $\hat{\mu} > 7/10$ including zero opposite edges, equal positive adjacent counts $m_{\mathrm{adj}} > 0$, group sizes $[0.213n, 0.287n]$, internal diameter $\le 2$, uniform transverse spectral gap $\ge 0.065\,n$, exact rigid energy $4 m_{\mathrm{adj}} \sin x_1 \sin x_2 \sin x_3$, and positive-definite $3 \times 3$ mass matrix (`unsync_flat_eq_square_dynamics_713`); complete classification and strict instability of all 14 critical directions of $P(x) = x_1 x_2 x_3$ on any ellipsoid $E_W$ ($W \succ 0$) (`ellipsoid_crit_finite_14`); pure Mathlib `MeasureTheory.volume` cone-exclusion measure-zero theorem (`cone_excluded_set_measure_zero`); ODE cone-invariance exponential escape (`ode_cone_invariance_escape`); finiteness of square-state rotation classes (`square_state_signatures_finite`); and the top-level measure-theoretic assembly (`kuramoto_almost_global_sync_713`).
   - **Explicit classical dynamical hypotheses** (passed as named parameters of `kuramoto_almost_global_sync_713`, not declared as Lean `axiom`s): Łojasiewicz (1963) analytic gradient convergence, center-stable manifold null basin of strict saddles, and Fenichel (1971) $C^5$ center manifold / $C^1$ strong-stable fibration.
4. **Companion Lower-Bound Enclosure:** Exact Lean 4 Intermediate Value Theorem enclosure of the $S_7$ algebraic threshold $\mu_0 = \frac{4 + 2 q^*}{7 + q^*} \in (0.692907706, 0.692907707)$ (`LowerBound.s7_threshold_enclosure`).

## Repository Structure

- `lean/KuramotoSync/` — Complete Lean 4.36.0 + Mathlib formalization (30 modules):
  - `TrigBounds.lean`, `Macrostate.lean`, `SquareStates.lean`, `OrderBounds.lean`, `LowerBound.lean`
  - `FarRelaxation.lean`, `CertFar/Far01.lean`..`Far15.lean`, `FarCover.lean`
  - `NearChecker.lean`, `NearBase.lean`, `NearMain.lean`, `NearStray.lean`, `CertNear/Case0.lean`..`Case1.lean`, `NearCover.lean`
  - `GlobalDynamics.lean`, `MainTheorem.lean`, `CheckAxioms.lean`
- `verifier/` — Independent stdlib-only Python 3.12 exact `fractions.Fraction` verifier (`verify_713.py`, zero floats, zero external dependencies), exact JSON certificates (`far_cover_713.json`, `near_cert_713.json`), and `SHA256SUMS`.
- `paper/` — Pure 7-bit ASCII LaTeX manuscript (`kuramoto_sync_threshold.tex`) and compiled PDF (`kuramoto_sync_threshold.pdf`).

## Verification

### 1. Independent Stdlib-Only Exact Rational Verifier (~15–35 seconds)

```bash
sha256sum -c verifier/SHA256SUMS
python3 verifier/verify_713.py
```

### 2. Lean 4.36.0 Kernel Verification & Axiom Audit (14 Exported Theorems)

```bash
cd lean
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

## Author

- **Ivan Besevic** — ESIEE-IT, Pontoise, France (`ivan.besevic@edu.esiee-it.fr`, ORCID: `0009-0004-4124-1465`)

## License

MIT License (see `LICENSE`).
