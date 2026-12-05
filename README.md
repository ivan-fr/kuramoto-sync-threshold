# Global Synchronization of Dense Kuramoto Networks at Connectivity `0.707`

[![CI](https://github.com/ivan-fr/kuramoto-sync-threshold/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/kuramoto-sync-threshold/actions/workflows/ci.yml)

**Main Results:** For every finite simple graph $G = (V, E)$ on $n \ge 1$ vertices with minimum degree $\delta(G) \ge \frac{707}{1000}(n - 1)$ (indeed, $\delta(G) + 1 \ge \frac{707}{1000}\,n$):

1. **Static landscape & flat-equilibrium exclusion ($\mu_c \le 0.707$, unconditionally verified in Lean 4.36.0):**
   - Every local minimum $\theta$ of the Kuramoto energy $E_G(\theta) = \sum_{\{u,v\} \in E}(1 - \cos(\theta_u - \theta_v))$ is fully synchronized ($\cos(\theta_u - \theta_v) = 1$ for all $u, v \in V$).
   - More strongly, every *flat equilibrium* ($\nabla E_G(\theta) = 0$, $\nabla^2 E_G(\theta) \succeq 0$) is a square state ($D_4(\theta) = 0$), so every equilibrium with $D_4(\theta) > 0$ is an ordinary strict saddle.
2. **Dynamical almost-global synchronization ($\mu_g \le 0.707$, formally proved in Lean 4.36.0 on the actual Kuramoto flow modulo classical Łojasiewicz 1963 & Fenichel 1971):**
   - Independently formalizes the entire dynamical pipeline (following O'Keeffe's center-manifold/product-cubic strategy in `arXiv:2612.02130`) directly on `KuramotoODE.kuramotoFlow G`: global Picard–Lindelöf + Grönwall ODE flow, Vitali-covering null-set preservation, **unconditional** strict-saddle null-basin exclusion (no Panageas–Piliouras assumption), complete 5-step proof of the 3D product-cubic saddle theorem for all 14 ellipsoid critical directions (including the 6 non-isolated axis curves), exact integral-remainder reduced cubic center field, and shadowing null-set pullback.
   - Zero dependence on unrefereed preprints or Panageas–Piliouras; only classical **Łojasiewicz (1963)** and **Fenichel (1971)** appear as explicit hypotheses.

Together with O'Keeffe's $S_7$ lower bound $\mu_0 = 0.6929077\ldots$ (`arXiv:2610.21271`), this narrows both thresholds to
$$0.6929077\ldots \le \mu_c \le \mu_g \le \frac{707}{1000} = 0.707,$$
improving O'Keeffe's bounds ($\mu_c \le 0.717$ in `arXiv:2611.40684`, $\mu_g \le 0.717$ in `arXiv:2612.02130`) by $0.010$ ($41.51\%$ reduction of the open window, narrowing the remaining interval to width $0.0141$).

## Exact Scope of Formal Verification (Lean 4.36.0)

Every Lean theorem uses pure kernel checking with zero `sorry`, `admit`, `native_decide`, `unsafe`, `partial`, or custom axioms (strictly `[propext, Classical.choice, Quot.sound]`):

| Result | Lean 4 Theorem(s) | Status |
|---|---|---|
| Static bound $\mu_c \le 0.707$ | `kuramoto_global_sync_707`, `kuramoto_global_sync_707_plus_one` | **Unconditional (Lean 4)** |
| Flat eq $\implies D_4 = 0$; $D_4 > 0 \implies$ strict saddle | `flat_eq_D4_zero_707`, `equilibrium_D4_pos_is_strict_saddle_707` | **Unconditional (Lean 4)** |
| Square-state structure, $\frac{7}{200}\,n = 0.035\,n$ gap, rigid energy $4 m_{\mathrm{adj}} \sin x_1 \sin x_2 \sin x_3$, $M \succ 0$, finiteness $\le 4^{n-1}$ | `unsync_flat_eq_square_dynamics_707`, `GlobalDynamics.square_state_signatures_finite` | **Unconditional (Lean 4)** |
| Companion $S_7$ algebraic enclosure $\mu_0 \in (0.692907706, 0.692907707)$ | `s7_threshold_enclosure_707` | **Unconditional (Lean 4)** |
| Global Kuramoto ODE flow & Lipschitz null-set pullback | `KuramotoODE.kuramotoFlow_add`, `kuramotoFlow_preimage_null` | **Unconditional (Lean 4)** |
| Strict saddles have Lebesgue-null global basin (no Panageas–Piliouras) | `StrictSaddleNull.strict_saddle_basin_measure_zero` | **Unconditional (Lean 4)** |
| Product-cubic saddles (all 5 steps, all 14 directions, any ellipsoid $W \succ 0$) | `ProductCubicSaddle.product_cubic_saddle_null_basin` | **Unconditional (Lean 4)** |
| Reduced 3D center ODE cubic expansion & shadowing null-set pullback | `CenterShadowing.reduced_center_field_blowUp`, `flat_square_class_basin_null` | **Unconditional (Lean 4)** (pullback takes Fenichel data) |
| Dynamical bound $\mu_g \le 0.707$ on actual `KuramotoODE.kuramotoFlow G` | `kuramoto_almost_global_sync_707` | **Lean 4.36.0 modulo classical Łojasiewicz (1963) & Fenichel (1971)** |

## Technical Highlights

1. **Far Region ($D_4 \in [\frac{1}{1250000}, 1]$):** Strengthened two-tier Fourier moment relaxation with $D_4$-lower-localized edge, complement, Hessian, degree, and diagonal blocks. Certifies complete gap-free infeasibility across 37 atomic $D_4$-strips using **74 exact integer-verified Farkas leaves** (44 leaves at order $(4,5,4,7,8)$ and 30 at $(5,7,5,8,8)$; $4.2\times$ fewer leaves than the 310-leaf cover at $0.717$), with worst normalized margin $-1.449 \times 10^{-11} < 0$.
2. **Near Region ($D_4 \in (0, \frac{1}{1250000}]$):** 3-case **Rational Pythagorean Rhombus** trial family $(a(t), b(t)) = (\frac{1 - 2t - t^2}{1 + t^2}, \frac{1 + 2t - t^2}{1 + t^2})$ satisfying $a^2 + b^2 = 2$ with zero square roots (core threshold $h = \frac{7}{125}$, cubic virial parameter $k = \frac{7}{5}$):
   - **Case 0** ($\mathrm{diff} \in [0, \frac{4}{125}]$, $t = \frac{1}{120}$): $(\frac{14159}{14401}, \frac{14639}{14401})$, $5{,}146$ Main + $5{,}947$ Stray boxes, absorption $4 B' E' / S^* = 1.028$.
   - **Case 1** ($\mathrm{diff} \in [\frac{4}{125}, \frac{41}{500}]$, $t = \frac{1}{50}$): $(\frac{2399}{2501}, \frac{2599}{2501})$, $2{,}597$ Main + $7{,}100$ Stray boxes, absorption $4 B' E' / S^* = 1.023$.
   - **Case 2** ($\mathrm{diff} \in [\frac{41}{500}, 1]$, $t = \frac{1}{25}$): $(\frac{287}{313}, \frac{337}{313})$, $1{,}434$ Main + $6{,}878$ Stray boxes, absorption $4 B' E' / S^* = 1.128$.
   - Certified via **9,177 Main 3D boxes and 19,925 Stray 2D boxes (29,102 boxes total)** with explicit torque-correction drift $\eta_{\mathrm{torq}}$, verified inside the Lean 4 kernel using pure `Rat` and `Nat.sqrt`.

## Repository Structure

- `lean/KuramotoSync/` — Modular Lean 4.36.0 + Mathlib formalization:
  - `TrigBounds.lean`, `Macrostate.lean`, `SquareStates.lean`, `OrderBounds.lean`, `LowerBound.lean`
  - `FarRelaxation.lean`, `CertFar/` (sharded certificates for all 74 Farkas leaves), `FarCover.lean`
  - `NearChecker.lean`, `NearBase.lean`, `NearMain.lean`, `NearStray.lean`, `CertNear/Case0.lean`..`Case2.lean`, `NearCover.lean`
  - `GlobalDynamics.lean`, `KuramotoODE.lean`, `StrictSaddleNull.lean`, `ProductCubicSaddle.lean`, `CenterShadowing.lean`
  - `MainTheorem.lean`, `CheckAxioms.lean`
- `verifier/` — Independent stdlib-only Python 3.12 exact `fractions.Fraction` verifier (`verify_707.py`, zero floats in any check, zero external dependencies), exact JSON certificates (`far_cover_707.json`, `near_cert_707.json`), and `SHA256SUMS`.
- `paper/` — Pure 7-bit ASCII LaTeX manuscript (`kuramoto_sync_threshold.tex`) and compiled PDF (`kuramoto_sync_threshold.pdf`).

## Verification

### 1. Independent Stdlib-Only Exact Rational Verifier (~25–45 seconds)

```bash
sha256sum -c verifier/SHA256SUMS
python3 verifier/verify_707.py
```

### 2. Lean 4.36.0 Kernel Verification & Axiom Audit (20 Exported Theorems)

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
