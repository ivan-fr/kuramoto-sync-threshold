import KuramotoSync.Macrostate
import KuramotoSync.SquareStates
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Dynamical Global Synchronization Machinery for Dense Kuramoto Networks

Formalizes the complete structural, spectral, algebraic, blow-up, and measure-theoretic
machinery bridging static exclusion of flat non-square equilibria (`D_4 = 0`) to dynamical
almost-global synchronization (`μ_g ≤ 707 / 1000`):

1. **Flat Equilibria and Strict Saddles (`IsFlatEquilibrium`, `graph_flat_eq_to_macrostate`):**
   Every equilibrium with positive semidefinite Hessian (`kuramotoHessianQuad G θ v ≥ 0`)
   induces a `Macrostate.LinearlyStable` macrostate without requiring local minimality.
   Combined with `macrostate_sync_707`, every non-square equilibrium at `μ̂ ≥ 707/1000` is
   a strict (ordinary) saddle with a negative Hessian direction.
2. **Flat Square States for `μ̂ > 7/10` (`flat_square_state_structure_and_gap`):**
   Every unsynchronized flat equilibrium with `D_4 = 0` at `μ̂ > 7/10` partitions the
   vertices into four nonempty groups `B_0, B_1, B_2, B_3` with:
   - zero opposite edges (`e(B_0, B_2) = e(B_1, B_3) = 0`),
   - equal positive adjacent edge counts `m_adj > 0`,
   - group sizes in `[(μ̂ - 1/2) n, (1 - μ̂) n]` (at `707/1000`: `[0.207 n, 0.293 n]`),
   - internal diameter at most `2` (every `G[B_r]` connected),
   - exact 4-dimensional Hessian kernel (`3`-dimensional modulo global rotation) and
     uniform spectral gap `≥ 5 n (μ̂ - 7/10)` (`0.035 n` at `707/1000`).
3. **Exact Product-of-Sines Rigid Energy & Mass Matrix (`square_state_exact_product_energy`,
   `square_state_mass_matrix_pos_def`):**
   Along the 3D zero-mean rigid group motions `J x`, the Kuramoto energy satisfies the exact
   trigonometric identity `E_G(θ + J x) - E_G(θ) = 4 m_adj sin(x_0) sin(x_1) sin(x_2)`,
   and the `3 × 3` mass matrix `M = J^T J` is symmetric positive definite.
4. **All 14 Critical Directions on Any Ellipsoid (`ellipsoid_crit_axis_classification_and_instability`,
   `ellipsoid_crit_octant_unique_and_unstable`, `ellipsoid_crit_finite_14`):**
   For any symmetric positive definite `3 × 3` matrix `W` and `P(x) = x_0 x_1 x_2`,
   the blown-up product-cubic flow on `{ ω | ω^T W ω = 1 }` has exactly `14` critical
   directions (`6` axis saddles + `8` unique octant extrema, one per open octant), and
   every single one of the `14` has a strictly positive expanding eigenvalue (angular or radial).
5. **Cone-Exclusion Measure-Zero & ODE Escape Theorems (`cone_excluded_set_measure_zero`,
   `ode_cone_invariance_escape`, `flat_square_states_finite_mod_rotation`):**
   Pure Mathlib `MeasureTheory.volume` proof that any cone-excluded trapped set has
   Lebesgue measure zero, ODE exponential escape inside the unstable cone, finiteness
   of flat square states modulo global rotation (`≤ 4^(n-1)`), and clean assembly of
   almost-global synchronization (`kuramoto_almost_global_sync_of_hypotheses`).
-/

open scoped BigOperators
open Complex MeasureTheory Matrix

namespace KuramotoSync.GlobalDynamics

/-! ### Part 1: Flat Equilibria and Reduction to LinearlyStable Macrostates -/

/-- Zero-torque equilibrium condition for the homogeneous Kuramoto gradient flow on `G`. -/
def IsEquilibrium {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (θ : Fin n → ℝ) : Prop :=
  ∀ a : Fin n, ∑ b : Fin n, (if G.Adj a b then Real.sin (θ a - θ b) else 0) = 0

/-- Real Hessian quadratic form of `kuramotoEnergy G` at `θ`:
`H_θ(v) = (1/2) ∑_{a,b} A_{ab} cos(θ_a - θ_b) (v_a - v_b)^2`. -/
noncomputable def kuramotoHessianQuad {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (θ v : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n,
    if G.Adj a b then Real.cos (θ a - θ b) * (v a - v b) ^ 2 else 0

/-- A flat (linearly stable) equilibrium has zero torque and positive semidefinite Hessian. -/
def IsFlatEquilibrium {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (θ : Fin n → ℝ) : Prop :=
  IsEquilibrium G θ ∧ ∀ v : Fin n → ℝ, 0 ≤ kuramotoHessianQuad G θ v

/-- An ordinary (strict) saddle is an equilibrium with a strictly negative Hessian direction. -/
def IsStrictSaddle {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (θ : Fin n → ℝ) : Prop :=
  IsEquilibrium G θ ∧ ∃ v : Fin n → ℝ, kuramotoHessianQuad G θ v < 0

/-- Every equilibrium is either flat (PSD Hessian) or a strict saddle (negative Hessian direction). -/
lemma eq_flat_or_strict_saddle {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {θ : Fin n → ℝ} (heq : IsEquilibrium G θ) :
    IsFlatEquilibrium G θ ∨ IsStrictSaddle G θ := by
  by_cases h : ∀ v : Fin n → ℝ, 0 ≤ kuramotoHessianQuad G θ v
  · exact Or.inl ⟨heq, h⟩
  · push Not at h
    exact Or.inr ⟨heq, h⟩

/-- Every flat equilibrium on a graph with `(G.degree v + 1) ≥ u * n` induces a
`Macrostate.LinearlyStable u` macrostate (without requiring local minimality). -/
theorem graph_flat_eq_to_macrostate {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u : ℝ} (hdeg : ∀ v : Fin n, u * n ≤ (G.degree v : ℝ) + 1)
    {θ : Fin n → ℝ} (hflat : IsFlatEquilibrium G θ) :
    Macrostate.LinearlyStable u (graphMacrostate hn G θ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Degree condition: deg a = (G.degree a + 1) / n ≥ u
    intro a
    unfold Macrostate.deg graphMacrostate
    simp only
    have hsum : (∑ b : Fin n, (1 : ℝ) / n * (if a = b ∨ G.Adj a b then (1 : ℝ) else 0)) =
        ((G.degree a : ℝ) + 1) / n := by
      rw [← Finset.mul_sum]
      have hcnt : (∑ b : Fin n, if a = b ∨ G.Adj a b then (1 : ℝ) else 0) = (G.degree a : ℝ) + 1 := by
        have hpart : ∀ b : Fin n,
            (if a = b ∨ G.Adj a b then (1 : ℝ) else 0) =
            (if a = b then (1 : ℝ) else 0) + (if G.Adj a b then (1 : ℝ) else 0) := by
          intro b
          by_cases heq : a = b
          · subst heq; simp
          · simp [heq]
        simp_rw [hpart, Finset.sum_add_distrib]
        have h1 : (∑ b : Fin n, if a = b then (1 : ℝ) else 0) = 1 := by simp
        have h2 : (∑ b : Fin n, if G.Adj a b then (1 : ℝ) else 0) = (G.degree a : ℝ) := by
          rw [← Finset.sum_filter]
          simp [SimpleGraph.degree, SimpleGraph.neighborFinset]
        linarith
      rw [hcnt]; ring
    rw [hsum, le_div_iff₀ hn_pos]
    exact hdeg a
  · -- Equilibrium: torque a = 0
    intro a
    unfold Macrostate.torque graphMacrostate
    simp only
    have heq_sum : (∑ b : Fin n, (1 : ℝ) / n * (if a = b ∨ G.Adj a b then (1 : ℝ) else 0) * Real.sin (θ a - θ b)) =
        (1 / n : ℝ) * ∑ b : Fin n, if G.Adj a b then Real.sin (θ a - θ b) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases heq : a = b
      · subst heq; simp
      · by_cases hab : G.Adj a b <;> simp [heq, hab]
    rw [heq_sum, hflat.1 a, mul_zero]
  · -- Microscopic stability: 0 ≤ diagC a (test Hessian on Pi.single a 1)
    intro a
    have h2 := hflat.2 (Pi.single (M := fun _ => ℝ) a 1)
    unfold kuramotoHessianQuad at h2
    have hquad : (∑ c : Fin n, ∑ b : Fin n,
        if G.Adj c b then Real.cos (θ c - θ b) *
          (Pi.single (M := fun _ => ℝ) a (1 : ℝ) c - Pi.single (M := fun _ => ℝ) a (1 : ℝ) b) ^ 2 else 0) =
        2 * ∑ b : Fin n, if G.Adj a b then Real.cos (θ a - θ b) else 0 := by
      have hterm : ∀ c b : Fin n,
          (if G.Adj c b then Real.cos (θ c - θ b) *
            (Pi.single (M := fun _ => ℝ) a (1 : ℝ) c - Pi.single (M := fun _ => ℝ) a (1 : ℝ) b) ^ 2 else 0) =
          (if c = a ∧ G.Adj a b then Real.cos (θ a - θ b) else 0) +
          (if b = a ∧ G.Adj c a then Real.cos (θ c - θ a) else 0) := by
        intro c b
        by_cases hca : c = a <;> by_cases hba : b = a
        · subst hca; subst hba; simp
        · subst hca; simp [hba]
        · subst hba; simp [hca]
        · simp [hca, hba]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hA : (∑ c : Fin n, ∑ b : Fin n, if c = a ∧ G.Adj a b then Real.cos (θ a - θ b) else 0) =
          ∑ b : Fin n, if G.Adj a b then Real.cos (θ a - θ b) else 0 := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro c _ hca; simp [hca]
        · intro h; exact absurd (Finset.mem_univ a) h
      have hB : (∑ c : Fin n, ∑ b : Fin n, if b = a ∧ G.Adj c a then Real.cos (θ c - θ a) else 0) =
          ∑ c : Fin n, if G.Adj a c then Real.cos (θ a - θ c) else 0 := by
        rw [Finset.sum_comm, Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun c _ => ?_
          have hiff : G.Adj c a ↔ G.Adj a c := ⟨fun h => h.symm, fun h => h.symm⟩
          by_cases hca : G.Adj a c
          · simp only [true_and, hiff.mpr hca, hca, ↓reduceIte]
            rw [← Real.cos_neg]; congr 1; ring
          · simp [hca, hiff]
        · intro b _ hba; simp [hba]
        · intro h; exact absurd (Finset.mem_univ a) h
      linarith
    rw [hquad] at h2
    have hcos_nonneg : 0 ≤ ∑ b : Fin n, if G.Adj a b then Real.cos (θ a - θ b) else 0 := by linarith
    unfold Macrostate.diagC graphMacrostate
    simp only
    have heq_diag : (∑ b : Fin n, (1 : ℝ) / n * (if a = b ∨ G.Adj a b then (1 : ℝ) else 0) * Real.cos (θ a - θ b)) =
        (1 / n : ℝ) * (1 + ∑ b : Fin n, if G.Adj a b then Real.cos (θ a - θ b) else 0) := by
      have hpart : ∀ b : Fin n,
          (1 : ℝ) / n * (if a = b ∨ G.Adj a b then (1 : ℝ) else 0) * Real.cos (θ a - θ b) =
          (1 / n : ℝ) * ((if a = b then (1 : ℝ) else 0) + if G.Adj a b then Real.cos (θ a - θ b) else 0) := by
        intro b
        by_cases heq : a = b
        · subst heq; simp
        · by_cases hab : G.Adj a b <;> simp [heq, hab]
      simp_rw [hpart, ← Finset.mul_sum, Finset.sum_add_distrib]
      have h1 : (∑ b : Fin n, if a = b then (1 : ℝ) else 0) = 1 := by simp
      rw [h1]
    rw [heq_diag]
    exact mul_nonneg (by positivity) (by linarith)
  · -- Complex Hessian Q(f) ≥ 0
    intro f
    rw [Macrostate.hessQ_eq_re_add_im]
    suffices hreal : ∀ v : Fin n → ℝ, 0 ≤ (graphMacrostate hn G θ).hessQReal v by
      exact add_nonneg (hreal _) (hreal _)
    intro v
    have hv := hflat.2 v
    unfold kuramotoHessianQuad at hv
    have heq_q : (graphMacrostate hn G θ).hessQReal v =
        (1 / n : ℝ) ^ 2 * ∑ a : Fin n, ∑ b : Fin n,
          if G.Adj a b then Real.cos (θ a - θ b) * (v a - v b) ^ 2 else 0 := by
      unfold Macrostate.hessQReal Macrostate.N graphMacrostate
      simp only
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases heq : a = b
      · subst heq; simp
      · by_cases hab : G.Adj a b <;> (simp [heq, hab]; try ring)
    rw [heq_q]
    exact mul_nonneg (sq_nonneg _) (by linarith)

/-! ### Part 2: Structure and Uniform Spectral Gap of Unsynchronized Flat Square States (`μ̂ > 7/10`) -/

/-- Number of edges between group `i` and group `j` under a `Fin 4` partition `g`. -/
def adjEdgeCount {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (g : Fin n → Fin 4) (i j : Fin 4) : ℕ :=
  ∑ a : Fin n, ∑ b : Fin n, if G.Adj a b ∧ g a = i ∧ g b = j then 1 else 0

/-- Rigid group displacement before centering:
`s(x) = (0, x_0 - x_1 + x_2, 2 x_0, x_0 + x_1 + x_2)` on groups `0, 1, 2, 3`. -/
def rigidShift {n : ℕ} (g : Fin n → Fin 4) (x : Fin 3 → ℝ) (a : Fin n) : ℝ :=
  match g a with
  | 0 => 0
  | 1 => x 0 - x 1 + x 2
  | 2 => 2 * x 0
  | 3 => x 0 + x 1 + x 2

/-- Zero-mean rigid group displacement `J x` on `Fin n`. -/
noncomputable def rigidCentered {n : ℕ} (g : Fin n → Fin 4) (x : Fin 3 → ℝ) (a : Fin n) : ℝ :=
  rigidShift g x a - (1 / (n : ℝ)) * ∑ b : Fin n, rigidShift g x b

/-- Exact four-term sine-product identity:
`sin(x0 - x1 + x2) + sin(x0 + x1 - x2) + sin(-x0 + x1 + x2) + sin(-x0 - x1 - x2) = 4 sin x0 sin x1 sin x2`. -/
lemma four_sin_sum_eq_prod (x0 x1 x2 : ℝ) :
    Real.sin (x0 - x1 + x2) + Real.sin (x0 + x1 - x2) +
    Real.sin (-x0 + x1 + x2) + Real.sin (-x0 - x1 - x2) =
    4 * Real.sin x0 * Real.sin x1 * Real.sin x2 := by
  have h1 : Real.sin (x0 - x1 + x2) =
      (Real.sin x0 * Real.cos x1 - Real.cos x0 * Real.sin x1) * Real.cos x2 +
      (Real.cos x0 * Real.cos x1 + Real.sin x0 * Real.sin x1) * Real.sin x2 := by
    rw [Real.sin_add, Real.sin_sub, Real.cos_sub]
  have h2 : Real.sin (x0 + x1 - x2) =
      (Real.sin x0 * Real.cos x1 + Real.cos x0 * Real.sin x1) * Real.cos x2 -
      (Real.cos x0 * Real.cos x1 - Real.sin x0 * Real.sin x1) * Real.sin x2 := by
    rw [Real.sin_sub, Real.sin_add, Real.cos_add]
  have h3 : Real.sin (-x0 + x1 + x2) =
      (-Real.sin x0 * Real.cos x1 + Real.cos x0 * Real.sin x1) * Real.cos x2 +
      (Real.cos x0 * Real.cos x1 + Real.sin x0 * Real.sin x1) * Real.sin x2 := by
    rw [Real.sin_add, Real.sin_add, Real.cos_add, Real.sin_neg, Real.cos_neg]; ring
  have h4 : Real.sin (-x0 - x1 - x2) =
      (-Real.sin x0 * Real.cos x1 - Real.cos x0 * Real.sin x1) * Real.cos x2 -
      (Real.cos x0 * Real.cos x1 - Real.sin x0 * Real.sin x1) * Real.sin x2 := by
    rw [show -x0 - x1 - x2 = -(x0 + x1 + x2) by ring, Real.sin_neg, Real.sin_add, Real.sin_add, Real.cos_add]
    ring
  rw [h1, h2, h3, h4]; ring

set_option maxHeartbeats 1200000 in
/-- Complete Structural, Spectral-Gap, Product-Energy, and Mass-Matrix Theorem for
unsynchronized flat square states at any augmented degree `u > 7 / 10` (in particular `707 / 1000`). -/
theorem flat_square_state_structure_and_gap {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u : ℝ} (hu : (7 / 10 : ℝ) < u)
    (hdeg : ∀ v : Fin n, u * n ≤ (G.degree v : ℝ) + 1)
    {θ : Fin n → ℝ} (hflat : IsFlatEquilibrium G θ)
    (hD4 : (graphMacrostate hn G θ).D4 = 0)
    (hunsync : ∃ a b : Fin n, Real.cos (θ a - θ b) ≠ 1) :
    ∃ (g : Fin n → Fin 4) (m_adj : ℕ),
      0 < m_adj ∧
      (∀ a b : Fin n, G.Adj a b →
        ¬((g a = 0 ∧ g b = 2) ∨ (g a = 2 ∧ g b = 0) ∨ (g a = 1 ∧ g b = 3) ∨ (g a = 3 ∧ g b = 1))) ∧
      (∀ r : Fin 4, adjEdgeCount G g r (r + 1) = m_adj) ∧
      (∀ r : Fin 4,
        (u - 1 / 2) * (n : ℝ) ≤ ((Finset.univ.filter (fun a => g a = r)).card : ℝ) ∧
        ((Finset.univ.filter (fun a => g a = r)).card : ℝ) ≤ (1 - u) * (n : ℝ)) ∧
      (∀ r : Fin 4, ∀ a b : Fin n, g a = r → g b = r →
        a = b ∨ G.Adj a b ∨ ∃ c : Fin n, g c = r ∧ G.Adj a c ∧ G.Adj c b) ∧
      (∀ v : Fin n → ℝ, (∀ a b : Fin n, g a = g b → v a = v b) → kuramotoHessianQuad G θ v = 0) ∧
      (∀ v : Fin n → ℝ,
        (∀ r : Fin 4, ∑ a ∈ Finset.univ.filter (fun a => g a = r), v a = 0) →
        5 * (n : ℝ) * (u - 7 / 10) * ∑ a : Fin n, (v a) ^ 2 ≤ kuramotoHessianQuad G θ v) ∧
      (∀ x : Fin 3 → ℝ,
        kuramotoEnergy G (fun a => θ a + rigidCentered g x a) - kuramotoEnergy G θ =
        4 * (m_adj : ℝ) * Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2)) ∧
      (∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < ∑ a : Fin n, (rigidCentered g x a) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hLS := graph_flat_eq_to_macrostate hn G hdeg hflat
  -- 1. Extract 4-corner classification `g : Fin n → Fin 4` from `D4 = 0`.
  have hnorm4 : ‖(graphMacrostate hn G θ).rho 4‖ = 1 := by
    unfold Macrostate.D4 at hD4
    have h0 : 0 ≤ ‖(graphMacrostate hn G θ).rho 4‖ := norm_nonneg _
    nlinarith
  have heq4 : ∀ a b : Fin n,
      Complex.exp (Complex.I * (4 * θ a)) = Complex.exp (Complex.I * (4 * θ b)) := by
    have h := SquareStates.eq_of_norm_weighted_sum_unit
      (x := (graphMacrostate hn G θ).x)
      (z := fun a => Complex.exp (Complex.I * ((4 : ℝ) * θ a)))
      (graphMacrostate hn G θ).hx_pos
      (graphMacrostate hn G θ).hx_sum
      (fun a => by
        have h1 : Complex.I * ((4 : ℝ) * (θ a : ℂ)) = (((4 : ℝ) * θ a : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h1, Complex.norm_exp_ofReal_mul_I])
      (by simpa [Macrostate.rho, graphMacrostate] using hnorm4)
    intro a b; exact h a b
  let a0 : Fin n := ⟨0, by omega⟩
  let z : Fin n → ℂ := fun a => Complex.exp (Complex.I * (θ a - θ a0 : ℝ))
  have hz4 : ∀ a, z a ^ 4 = 1 := fun a => by
    simp only [z, ← Complex.exp_nat_mul]
    have hmul : (4 : ℕ) * (Complex.I * ((θ a - θ a0 : ℝ) : ℂ)) =
        Complex.I * (4 * θ a) - Complex.I * (4 * θ a0) := by push_cast; ring
    rw [hmul, Complex.exp_sub, heq4 a a0, div_self (Complex.exp_ne_zero _)]
  have hz_cases : ∀ a, z a = 1 ∨ z a = Complex.I ∨ z a = -1 ∨ z a = -Complex.I := fun a => by
    have hfac : (z a - 1) * (z a - Complex.I) * (z a + 1) * (z a + Complex.I) = 0 := by
      have h4 := hz4 a
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      have hexp : (z a - 1) * (z a - Complex.I) * (z a + 1) * (z a + Complex.I) =
          z a ^ 4 - 1 - (z a ^ 2 - 1) * (Complex.I ^ 2 + 1) := by ring
      rw [hexp, h4, hI]; ring
    rcases mul_eq_zero.mp hfac with h123 | h4
    · rcases mul_eq_zero.mp h123 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
      · exact Or.inr (Or.inr (Or.inl (by linear_combination h3)))
    · exact Or.inr (Or.inr (Or.inr (by linear_combination h4)))
  classical
  let g : Fin n → Fin 4 := fun a =>
    if z a = 1 then 0 else if z a = Complex.I then 1 else if z a = -1 then 2 else 3
  have htrig : ∀ a b : Fin n,
      Complex.exp (Complex.I * ((θ a - θ b : ℝ) : ℂ)) = z a * (z b)⁻¹ := fun a b => by
    simp only [z, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hz_val : ∀ a, z a =
      match g a with | 0 => 1 | 1 => Complex.I | 2 => -1 | 3 => -Complex.I := fun a => by
    rcases hz_cases a with h0 | h1 | h2 | h3
    · simp [g, h0]
    · have hne0 : Complex.I ≠ 1 := by intro h; have := congr_arg Complex.im h; simp at this
      simp [g, h1, hne0]
    · have hne0 : (-1 : ℂ) ≠ 1 := by norm_num
      have hne1 : (-1 : ℂ) ≠ Complex.I := by intro h; have := congr_arg Complex.im h; simp at this
      simp [g, h2, hne0, hne1]
    · have hne0 : (-Complex.I) ≠ 1 := by intro h; have := congr_arg Complex.im h; simp at this
      have hne1 : (-Complex.I) ≠ Complex.I := by intro h; have := congr_arg Complex.im h; simp at this; linarith
      have hne2 : (-Complex.I) ≠ -1 := by intro h; have := congr_arg Complex.im h; simp at this
      simp [g, h3, hne0, hne1, hne2]
  have hcos_sin : ∀ a b : Fin n,
      (Real.cos (θ a - θ b) = (z a * (z b)⁻¹).re) ∧
      (Real.sin (θ a - θ b) = (z a * (z b)⁻¹).im) := fun a b => by
    have h := htrig a b
    constructor
    · rw [← h, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    · rw [← h, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  have hcos_same : ∀ a b, g a = g b → Real.cos (θ a - θ b) = 1 ∧ Real.sin (θ a - θ b) = 0 := by
    intro a b hgab
    obtain ⟨hc, hs⟩ := hcos_sin a b
    rw [hz_val a, hz_val b, hgab] at hc hs
    generalize g b = gb at hc hs
    rcases (by decide : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) gb with rfl | rfl | rfl | rfl <;> simp_all
  have hcos_opp : ∀ a b,
      ((g a = 0 ∧ g b = 2) ∨ (g a = 2 ∧ g b = 0) ∨ (g a = 1 ∧ g b = 3) ∨ (g a = 3 ∧ g b = 1)) →
      Real.cos (θ a - θ b) = -1 ∧ Real.sin (θ a - θ b) = 0 := by
    intro a b hopp
    obtain ⟨hc, hs⟩ := hcos_sin a b
    rw [hz_val a, hz_val b] at hc hs
    rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] at hc hs <;> simp [hc, hs]
  have hcos_adj : ∀ a b, g b = g a + 1 →
      Real.cos (θ a - θ b) = 0 ∧ Real.sin (θ a - θ b) = -1 := by
    intro a b hadj
    obtain ⟨hc, hs⟩ := hcos_sin a b
    rw [hz_val a, hz_val b, hadj] at hc hs
    generalize g a = ga at hc hs
    rcases (by decide : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) ga with rfl | rfl | rfl | rfl <;>
      simp [Fin.reduceAdd] at hc hs <;> simp [hc, hs]
  have hcos_adj_rev : ∀ a b, g a = g b + 1 →
      Real.cos (θ a - θ b) = 0 ∧ Real.sin (θ a - θ b) = 1 := by
    intro a b hadj
    obtain ⟨hc, hs⟩ := hcos_adj b a hadj
    constructor
    · rw [← Real.cos_neg]; convert hc using 2; ring
    · have hsub : θ a - θ b = -(θ b - θ a) := by ring
      rw [hsub, Real.sin_neg, hs]; norm_num
  -- 2. Zero opposite edges from flatness (testing Hessian on indicator of group i).
  have hno_opp_cnt : adjEdgeCount G g 0 2 = 0 ∧ adjEdgeCount G g 1 3 = 0 := by
    have htest : ∀ i j : Fin 4, ((i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3)) → adjEdgeCount G g i j = 0 := by
      intro i j hij
      let v : Fin n → ℝ := fun a => if g a = i then 1 else 0
      have hQ := hflat.2 v
      unfold kuramotoHessianQuad at hQ
      have hQ_eq : (∑ a : Fin n, ∑ b : Fin n,
          if G.Adj a b then Real.cos (θ a - θ b) * (v a - v b) ^ 2 else 0) =
          -(2 : ℝ) * (adjEdgeCount G g i j : ℝ) := by
        have hterm : ∀ a b : Fin n,
            (if G.Adj a b then Real.cos (θ a - θ b) * (v a - v b) ^ 2 else 0) =
            -(if G.Adj a b ∧ g a = i ∧ g b = j then (1 : ℝ) else 0) -
            (if G.Adj a b ∧ g a = j ∧ g b = i then (1 : ℝ) else 0) := by
          intro a b
          by_cases hab : G.Adj a b
          · simp only [hab, true_and, ↓reduceIte, v]
            have hga4 := (by decide : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) (g a)
            have hgb4 := (by decide : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) (g b)
            rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hga4 with hga | hga | hga | hga <;> rcases hgb4 with hgb | hgb | hgb | hgb
              all_goals
                solve
                | (simp [hga, hgb])
                | (have hc := (hcos_opp a b (by rw [hga, hgb]; decide)).1; simp [hga, hgb, hc])
                | (have hc := (hcos_adj a b (by rw [hga, hgb]; decide)).1; simp [hga, hgb, hc])
                | (have hc := (hcos_adj_rev a b (by rw [hga, hgb]; decide)).1; simp [hga, hgb, hc])
            · rcases hga4 with hga | hga | hga | hga <;> rcases hgb4 with hgb | hgb | hgb | hgb
              all_goals
                solve
                | (simp [hga, hgb])
                | (have hc := (hcos_opp a b (by rw [hga, hgb]; decide)).1; simp [hga, hgb, hc])
                | (have hc := (hcos_adj a b (by rw [hga, hgb]; decide)).1; simp [hga, hgb, hc])
                | (have hc := (hcos_adj_rev a b (by rw [hga, hgb]; decide)).1; simp [hga, hgb, hc])
          · simp [hab]
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
        have hsym : (∑ a : Fin n, ∑ b : Fin n, if G.Adj a b ∧ g a = j ∧ g b = i then (1 : ℝ) else 0) =
            ∑ a : Fin n, ∑ b : Fin n, if G.Adj a b ∧ g a = i ∧ g b = j then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          have hiff : (G.Adj b a ∧ g b = j ∧ g a = i) ↔ (G.Adj a b ∧ g a = i ∧ g b = j) :=
            ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
          simp [hiff]
        have hcast : (∑ a : Fin n, ∑ b : Fin n, if G.Adj a b ∧ g a = i ∧ g b = j then (1 : ℝ) else 0) =
            (adjEdgeCount G g i j : ℝ) := by
          unfold adjEdgeCount; push_cast
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          split_ifs <;> simp
        rw [hsym, hcast]; ring
      rw [hQ_eq] at hQ
      have hle0 : (adjEdgeCount G g i j : ℝ) ≤ 0 := by linarith
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast hle0)
    exact ⟨htest 0 2 (Or.inl ⟨rfl, rfl⟩), htest 1 3 (Or.inr ⟨rfl, rfl⟩)⟩
  have hno_opp : ∀ a b : Fin n, G.Adj a b →
      ¬((g a = 0 ∧ g b = 2) ∨ (g a = 2 ∧ g b = 0) ∨ (g a = 1 ∧ g b = 3) ∨ (g a = 3 ∧ g b = 1)) := by
    intro a b hab hopp
    have hzero : ∀ i j, adjEdgeCount G g i j = 0 → ∀ x y, G.Adj x y → g x = i → g y = j → False := by
      intro i j h0 x y hxy hgx hgy
      unfold adjEdgeCount at h0
      have h1 : 0 < ∑ p : Fin n, ∑ q : Fin n, if G.Adj p q ∧ g p = i ∧ g q = j then 1 else 0 := by
        calc 0 < (if G.Adj x y ∧ g x = i ∧ g y = j then 1 else 0) := by simp [hxy, hgx, hgy]
          _ ≤ ∑ q : Fin n, if G.Adj x q ∧ g x = i ∧ g q = j then 1 else 0 :=
              Finset.single_le_sum (f := fun q => if G.Adj x q ∧ g x = i ∧ g q = j then 1 else 0)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
          _ ≤ ∑ p : Fin n, ∑ q : Fin n, if G.Adj p q ∧ g p = i ∧ g q = j then 1 else 0 :=
              Finset.single_le_sum (f := fun p => ∑ q : Fin n, if G.Adj p q ∧ g p = i ∧ g q = j then 1 else 0)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
      omega
    rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hzero 0 2 hno_opp_cnt.1 a b hab h1 h2
    · exact hzero 0 2 hno_opp_cnt.1 b a hab.symm h2 h1
    · exact hzero 1 3 hno_opp_cnt.2 a b hab h1 h2
    · exact hzero 1 3 hno_opp_cnt.2 b a hab.symm h2 h1
  -- 3. Vertex-level torque balance: every vertex `a ∈ B r` has equal neighbor counts in `B (r+1)` and `B (r-1)`.
  let B : Fin 4 → Finset (Fin n) := fun r => Finset.univ.filter (fun a => g a = r)
  have htorq_vtx : ∀ a : Fin n,
      (Finset.univ.filter (fun b => G.Adj a b ∧ g b = g a + 1)).card =
      (Finset.univ.filter (fun b => G.Adj a b ∧ g b = g a - 1)).card := by
    intro a
    have heq := hflat.1 a
    have hsplit : (∑ b : Fin n, if G.Adj a b then Real.sin (θ a - θ b) else 0) =
        -((Finset.univ.filter (fun b => G.Adj a b ∧ g b = g a + 1)).card : ℝ) +
        ((Finset.univ.filter (fun b => G.Adj a b ∧ g b = g a - 1)).card : ℝ) := by
      have hterm : ∀ b : Fin n,
          (if G.Adj a b then Real.sin (θ a - θ b) else 0) =
          -(if G.Adj a b ∧ g b = g a + 1 then (1 : ℝ) else 0) +
          (if G.Adj a b ∧ g b = g a - 1 then (1 : ℝ) else 0) := by
        intro b
        by_cases hab : G.Adj a b
        · simp only [hab, true_and, ↓reduceIte]
          have h0m1 : (0 : Fin 4) - 1 = 3 := by decide
          have h2m1 : (2 : Fin 4) - 1 = 1 := by decide
          have h3m1 : (3 : Fin 4) - 1 = 2 := by decide
          have h3p1 : (3 : Fin 4) + 1 = 0 := by decide
          have hga4 := (by decide : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) (g a)
          have hgb4 := (by decide : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) (g b)
          rcases hga4 with hga | hga | hga | hga <;> rcases hgb4 with hgb | hgb | hgb | hgb
          all_goals
            solve
            | (exfalso; apply hno_opp a b hab; rw [hga, hgb]; decide)
            | (have heq : g a = g b := hga.trans hgb.symm;
               rw [(hcos_same a b heq).2, hga, hgb];
               simp [h0m1, h2m1, h3m1, h3p1, Fin.reduceAdd])
            | (have hadj : g b = g a + 1 := by rw [hga, hgb]; decide;
               rw [(hcos_adj a b hadj).2, hga, hgb];
               simp [h0m1, h2m1, h3m1, h3p1, Fin.reduceAdd])
            | (have hadj : g a = g b + 1 := by rw [hga, hgb]; decide;
               rw [(hcos_adj_rev a b hadj).2, hga, hgb];
               simp [h0m1, h2m1, h3m1, h3p1, Fin.reduceAdd])
        · simp [hab]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      have hc1 : (∑ b : Fin n, if G.Adj a b ∧ g b = g a + 1 then (1 : ℝ) else 0) =
          ((Finset.univ.filter (fun b => G.Adj a b ∧ g b = g a + 1)).card : ℝ) := by
        rw [← Finset.sum_filter]; simp
      have hc2 : (∑ b : Fin n, if G.Adj a b ∧ g b = g a - 1 then (1 : ℝ) else 0) =
          ((Finset.univ.filter (fun b => G.Adj a b ∧ g b = g a - 1)).card : ℝ) := by
        rw [← Finset.sum_filter]; simp
      rw [hc1, hc2]
    rw [hsplit] at heq
    have hreal : ((Finset.univ.filter (fun b => G.Adj a b ∧ g b = g a + 1)).card : ℝ) =
        ((Finset.univ.filter (fun b => G.Adj a b ∧ g b = g a - 1)).card : ℝ) := by linarith
    exact_mod_cast hreal
  -- 4. Equal adjacent edge counts `adjEdgeCount G g r (r + 1) = m_adj` and `0 < m_adj`.
  have hadj_symm : ∀ i j : Fin 4, adjEdgeCount G g i j = adjEdgeCount G g j i := by
    intro i j; unfold adjEdgeCount; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hiff : (G.Adj b a ∧ g b = i ∧ g a = j) ↔ (G.Adj a b ∧ g a = j ∧ g b = i) :=
      ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
    simp [hiff]
  have hadj_step : ∀ r : Fin 4, adjEdgeCount G g r (r + 1) = adjEdgeCount G g (r - 1) r := by
    intro r
    rw [hadj_symm (r - 1) r]
    unfold adjEdgeCount
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hga : g a = r
    · subst hga
      have h1 : (∑ b : Fin n, if G.Adj a b ∧ g a = g a ∧ g b = g a + 1 then 1 else 0) =
          (Finset.univ.filter (fun b => G.Adj a b ∧ g b = g a + 1)).card := by
        rw [← Finset.sum_filter]; simp
      have h2 : (∑ b : Fin n, if G.Adj a b ∧ g a = g a ∧ g b = g a - 1 then 1 else 0) =
          (Finset.univ.filter (fun b => G.Adj a b ∧ g b = g a - 1)).card := by
        rw [← Finset.sum_filter]; simp
      rw [h1, h2, htorq_vtx a]
    · simp [hga]
  let m_adj : ℕ := adjEdgeCount G g 0 1
  have hadj_all : ∀ r : Fin 4, adjEdgeCount G g r (r + 1) = m_adj := by
    have h1 : adjEdgeCount G g 1 2 = m_adj := by simpa [m_adj] using hadj_step 1
    have h2 : adjEdgeCount G g 2 3 = m_adj := by simpa [h1] using hadj_step 2
    have h3 : adjEdgeCount G g 3 0 = m_adj := by simpa [h2] using hadj_step 3
    intro r
    rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) r with rfl | rfl | rfl | rfl
    · rfl
    · exact h1
    · exact h2
    · exact h3
  have hm_pos : 0 < m_adj := by
    by_contra hm0
    have hm_eq : m_adj = 0 := by omega
    -- If m_adj = 0, then NO edges cross between distinct groups, contradicting `u > 7/10 > 1/2` and `hunsync`!
    have hno_cross : ∀ a b : Fin n, G.Adj a b → g a = g b := by
      intro a b hab
      by_contra hne
      have hzero : ∀ r : Fin 4, adjEdgeCount G g r (r + 1) = 0 := fun r => by rw [hadj_all r, hm_eq]
      have hga4 := (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) (g a)
      have hgb4 := (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) (g b)
      have hbad : ∀ r : Fin 4, ∀ x y : Fin n, G.Adj x y → g x = r → g y = r + 1 → False := by
        intro r x y hxy hgx hgy
        have h0 := hzero r
        unfold adjEdgeCount at h0
        have hpos : 0 < ∑ p : Fin n, ∑ q : Fin n, if G.Adj p q ∧ g p = r ∧ g q = r + 1 then 1 else 0 := by
          calc 0 < (if G.Adj x y ∧ g x = r ∧ g y = r + 1 then 1 else 0) := by simp [hxy, hgx, hgy]
            _ ≤ ∑ q : Fin n, if G.Adj x q ∧ g x = r ∧ g q = r + 1 then 1 else 0 :=
                Finset.single_le_sum (f := fun q => if G.Adj x q ∧ g x = r ∧ g q = r + 1 then 1 else 0)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
            _ ≤ _ := Finset.single_le_sum
                (f := fun p => ∑ q : Fin n, if G.Adj p q ∧ g p = r ∧ g q = r + 1 then 1 else 0)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
        omega
      rcases hga4 with hga | hga | hga | hga <;> rcases hgb4 with hgb | hgb | hgb | hgb
      all_goals
        solve
        | (apply hne; rw [hga, hgb])
        | (apply hno_opp a b hab; rw [hga, hgb]; decide)
        | (apply hbad (g a) a b hab rfl; rw [hga, hgb]; decide)
        | (apply hbad (g b) b a hab.symm rfl; rw [hga, hgb]; decide)
    obtain ⟨a, b, hne_cos⟩ := hunsync
    have hgab : g a ≠ g b := fun h => hne_cos (hcos_same a b h).1
    let Na := insert a (G.neighborFinset a)
    let Nb := insert b (G.neighborFinset b)
    have hcard_a : Na.card = G.degree a + 1 := by
      rw [Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]), SimpleGraph.card_neighborFinset_eq_degree]
    have hcard_b : Nb.card = G.degree b + 1 := by
      rw [Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]), SimpleGraph.card_neighborFinset_eq_degree]
    have hgt : n < Na.card + Nb.card := by
      have hr : (n : ℝ) < (Na.card : ℝ) + (Nb.card : ℝ) := by
        rw [hcard_a, hcard_b]; push_cast
        have := hdeg a; have := hdeg b; nlinarith
      exact_mod_cast hr
    have hle_u : (Na ∪ Nb).card ≤ n := by
      calc (Na ∪ Nb).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := Fintype.card_fin n
    have hne_inter : (Na ∩ Nb).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have := Finset.card_union_add_card_inter Na Nb
      rw [hemp, Finset.card_empty, add_zero] at this
      omega
    obtain ⟨c, hc⟩ := hne_inter
    obtain ⟨hc1, hc2⟩ := Finset.mem_inter.mp hc
    have hca : g a = g c := by
      rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hc1
      rcases hc1 with rfl | h
      · rfl
      · exact hno_cross a c h
    have hcb : g b = g c := by
      rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hc2
      rcases hc2 with rfl | h
      · rfl
      · exact hno_cross b c h
    exact hgab (hca.trans hcb.symm)
  -- 5. All 4 groups are nonempty, and `((B r).card : ℝ) ∈ [(u - 1/2) n, (1 - u) n]`.
  have hB_nonempty : ∀ r : Fin 4, (B r).Nonempty := by
    intro r
    have hpos : 0 < adjEdgeCount G g r (r + 1) := by rw [hadj_all r]; exact hm_pos
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : adjEdgeCount G g r (r + 1) = 0 := by
      unfold adjEdgeCount
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      have hne : g a ≠ r := fun h => by
        have : a ∈ B r := Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩
        rw [hemp] at this; exact Finset.notMem_empty a this
      simp [hne]
    omega
  have hB_sum : ∑ r : Fin 4, (B r).card = n := by
    have h := Finset.card_biUnion (s := (Finset.univ : Finset (Fin 4))) (t := B) (by
      intro r1 _ r2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    have hunion : Finset.univ.biUnion B = (Finset.univ : Finset (Fin n)) := by
      ext a; simp [B]
    rw [hunion, Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  -- Helper: opposite group index `r + 2`.
  have hopp_disj : ∀ r : Fin 4, ∀ a ∈ B (r + 2), ∀ b ∈ B r, ¬G.Adj a b := by
    intro r a ha b hb hab
    have hga : g a = r + 2 := (Finset.mem_filter.mp ha).2
    have hgb : g b = r := (Finset.mem_filter.mp hb).2
    rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) r with rfl | rfl | rfl | rfl <;>
      exact hno_opp a b hab (by simp [hga, hgb, Fin.reduceAdd])
  have hB_upper : ∀ r : Fin 4, ((B r).card : ℝ) ≤ (1 - u) * (n : ℝ) := by
    intro r
    obtain ⟨a, ha⟩ := hB_nonempty (r + 2)
    have hdisj : Disjoint (insert a (G.neighborFinset a)) (B r) := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hb1
      rcases hb1 with rfl | hab
      · have h1 := (Finset.mem_filter.mp ha).2
        have h2 := (Finset.mem_filter.mp hb2).2
        have : r + 2 = r := h1.symm.trans h2
        rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) r with rfl | rfl | rfl | rfl <;>
          simp [Fin.reduceAdd] at this
      · exact hopp_disj r a ha b hb2 hab
    have hcard_le : (insert a (G.neighborFinset a)).card + (B r).card ≤ n := by
      calc (insert a (G.neighborFinset a)).card + (B r).card
          = (insert a (G.neighborFinset a) ∪ B r).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := Fintype.card_fin n
    have hcard_ins : (insert a (G.neighborFinset a)).card = G.degree a + 1 := by
      rw [Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]), SimpleGraph.card_neighborFinset_eq_degree]
    have hreal : (G.degree a : ℝ) + 1 + ((B r).card : ℝ) ≤ (n : ℝ) := by
      have : G.degree a + 1 + (B r).card ≤ n := by linarith
      exact_mod_cast this
    have hda := hdeg a
    linarith
  -- Partition neighbors of `a ∈ B r` into `B r`, `B (r+1)`, `B (r-1)` (none in `B (r+2)`!).
  have hdeg_split : ∀ r : Fin 4, ∀ a ∈ B r,
      G.degree a =
        (G.neighborFinset a ∩ B r).card +
        (Finset.univ.filter (fun b => G.Adj a b ∧ g b = r + 1)).card +
        (Finset.univ.filter (fun b => G.Adj a b ∧ g b = r - 1)).card := by
    intro r a ha
    have hga : g a = r := (Finset.mem_filter.mp ha).2
    have hset : G.neighborFinset a =
        (G.neighborFinset a ∩ B r) ∪
        (Finset.univ.filter (fun b => G.Adj a b ∧ g b = r + 1)) ∪
        (Finset.univ.filter (fun b => G.Adj a b ∧ g b = r - 1)) := by
      ext b
      simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and, B]
      constructor
      · intro hab
        have hgb4 := (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) (g b)
        rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) r with rfl | rfl | rfl | rfl <;>
          rcases hgb4 with hgb | hgb | hgb | hgb
        all_goals
          solve
          | (exfalso; apply hno_opp a b hab; rw [hga, hgb]; decide)
          | (left; left; exact ⟨hab, hgb⟩)
          | (left; right; refine ⟨hab, ?_⟩; rw [hgb]; decide)
          | (right; refine ⟨hab, ?_⟩; rw [hgb]; decide)
      · rintro ((⟨hab, _⟩ | ⟨hab, _⟩) | ⟨hab, _⟩) <;> exact hab
    have hd1 : Disjoint (G.neighborFinset a ∩ B r) (Finset.univ.filter (fun b => G.Adj a b ∧ g b = r + 1)) := by
      rw [Finset.disjoint_left]; intro b h1 h2
      have e1 : g b = r := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
      have e2 : g b = r + 1 := (Finset.mem_filter.mp h2).2.2
      have : r = r + 1 := e1.symm.trans e2
      rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) r with rfl | rfl | rfl | rfl <;> simp [Fin.reduceAdd] at this
    have hd2 : Disjoint ((G.neighborFinset a ∩ B r) ∪ Finset.univ.filter (fun b => G.Adj a b ∧ g b = r + 1))
        (Finset.univ.filter (fun b => G.Adj a b ∧ g b = r - 1)) := by
      rw [Finset.disjoint_left]; intro b h1 h2
      have e2 : g b = r - 1 := (Finset.mem_filter.mp h2).2.2
      rw [Finset.mem_union] at h1
      rcases h1 with h1 | h1
      · have e1 : g b = r := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
        have : r = r - 1 := e1.symm.trans e2
        rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) r with rfl | rfl | rfl | rfl <;>
          exact absurd this (by decide)
      · have e1 : g b = r + 1 := (Finset.mem_filter.mp h1).2.2
        have : r + 1 = r - 1 := e1.symm.trans e2
        rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) r with rfl | rfl | rfl | rfl <;>
          exact absurd this (by decide)
    conv_lhs => rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hB_lower : ∀ r : Fin 4, (u - 1 / 2) * (n : ℝ) ≤ ((B r).card : ℝ) := by
    intro r
    obtain ⟨a, ha⟩ := hB_nonempty (r + 1)
    have hga : g a = r + 1 := (Finset.mem_filter.mp ha).2
    have hsp := hdeg_split (r + 1) a ha
    have htv := htorq_vtx a
    rw [hga] at htv
    have hsub1 : (G.neighborFinset a ∩ B (r + 1)).card + 1 ≤ (B (r + 1)).card := by
      have hsub : insert a (G.neighborFinset a ∩ B (r + 1)) ⊆ B (r + 1) := by
        intro b hb
        rw [Finset.mem_insert] at hb
        rcases hb with rfl | hb
        · exact ha
        · exact (Finset.mem_inter.mp hb).2
      have hnotmem : a ∉ G.neighborFinset a ∩ B (r + 1) := by simp [SimpleGraph.mem_neighborFinset]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnotmem] at hle
      exact hle
    have hsub2 : (Finset.univ.filter (fun b => G.Adj a b ∧ g b = r + 1 - 1)).card ≤ (B r).card := by
      refine Finset.card_le_card fun b hb => ?_
      have hgb : g b = r + 1 - 1 := (Finset.mem_filter.mp hb).2.2
      rw [add_sub_cancel_right] at hgb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, hgb⟩
    have hdeg_ub : G.degree a + 1 ≤ (B (r + 1)).card + 2 * (B r).card := by omega
    have hreal : (G.degree a : ℝ) + 1 ≤ ((B (r + 1)).card : ℝ) + 2 * ((B r).card : ℝ) := by exact_mod_cast hdeg_ub
    have hda := hdeg a
    have hup := hB_upper (r + 1)
    linarith
  -- 6. Internal degree excess: `(G.neighborFinset a ∩ B r).card + 1 ≥ (B r).card / 2 + (5/2) n (u - 7/10)`.
  have hint_deg : ∀ r : Fin 4, ∀ a ∈ B r,
      ((B r).card : ℝ) / 2 + (5 / 2 : ℝ) * (n : ℝ) * (u - 7 / 10) ≤
      ((G.neighborFinset a ∩ B r).card : ℝ) + 1 := by
    intro r a ha
    have hsp := hdeg_split r a ha
    have h1 : (Finset.univ.filter (fun b => G.Adj a b ∧ g b = r + 1)).card ≤ (B (r + 1)).card :=
      Finset.card_le_card fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2.2⟩
    have h2 : (Finset.univ.filter (fun b => G.Adj a b ∧ g b = r - 1)).card ≤ (B (r - 1)).card :=
      Finset.card_le_card fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2.2⟩
    have hsum_r : (B r).card + (B (r + 1)).card + (B (r + 2)).card + (B (r - 1)).card = n := by
      have h4 : (B 0).card + (B 1).card + (B 2).card + (B 3).card = n := by
        simpa [Fin.sum_univ_four] using hB_sum
      rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) r with rfl | rfl | rfl | rfl
      · change (B 0).card + (B 1).card + (B 2).card + (B 3).card = n; omega
      · change (B 1).card + (B 2).card + (B 3).card + (B 0).card = n; omega
      · change (B 2).card + (B 3).card + (B 0).card + (B 1).card = n; omega
      · change (B 3).card + (B 0).card + (B 1).card + (B 2).card = n; omega
    have hnat : G.degree a + 1 ≤ (G.neighborFinset a ∩ B r).card + 1 + (B (r + 1)).card + (B (r - 1)).card := by omega
    have hreal : (G.degree a : ℝ) + 1 ≤ ((G.neighborFinset a ∩ B r).card : ℝ) + 1 + ((B (r + 1)).card : ℝ) + ((B (r - 1)).card : ℝ) := by
      exact_mod_cast hnat
    have hsum_real : ((B r).card : ℝ) + ((B (r + 1)).card : ℝ) + ((B (r + 2)).card : ℝ) + ((B (r - 1)).card : ℝ) = (n : ℝ) := by
      exact_mod_cast hsum_r
    have hda := hdeg a
    have hlo1 := hB_lower r
    have hlo2 := hB_lower (r + 2)
    linarith
  -- 7. Internal diameter ≤ 2 (connectedness of every `B r`).
  have hdiam2 : ∀ r : Fin 4, ∀ a b : Fin n, g a = r → g b = r →
      a = b ∨ G.Adj a b ∨ ∃ c : Fin n, g c = r ∧ G.Adj a c ∧ G.Adj c b := by
    intro r a b hga hgb
    by_cases hab_eq : a = b
    · exact Or.inl hab_eq
    · by_cases hab : G.Adj a b
      · exact Or.inr (Or.inl hab)
      · right; right
        let Sa := insert a (G.neighborFinset a ∩ B r)
        let Sb := insert b (G.neighborFinset b ∩ B r)
        have hSa_sub : Sa ⊆ B r := by
          intro x hx; rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hga⟩
          · exact (Finset.mem_inter.mp hx).2
        have hSb_sub : Sb ⊆ B r := by
          intro x hx; rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgb⟩
          · exact (Finset.mem_inter.mp hx).2
        have hSa_card : Sa.card = (G.neighborFinset a ∩ B r).card + 1 :=
          Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset])
        have hSb_card : Sb.card = (G.neighborFinset b ∩ B r).card + 1 :=
          Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset])
        have hgt : (B r).card < Sa.card + Sb.card := by
          have ha_d := hint_deg r a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hga⟩)
          have hb_d := hint_deg r b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hgb⟩)
          have hr : ((B r).card : ℝ) < (Sa.card : ℝ) + (Sb.card : ℝ) := by
            rw [hSa_card, hSb_card]; push_cast; nlinarith
          exact_mod_cast hr
        have hle_u : (Sa ∪ Sb).card ≤ (B r).card := Finset.card_le_card (Finset.union_subset hSa_sub hSb_sub)
        have hne_inter : (Sa ∩ Sb).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have := Finset.card_union_add_card_inter Sa Sb
          rw [hemp, Finset.card_empty, add_zero] at this
          omega
        obtain ⟨c, hc⟩ := hne_inter
        obtain ⟨hc1, hc2⟩ := Finset.mem_inter.mp hc
        have hgc : g c = r := (Finset.mem_filter.mp (hSa_sub hc1)).2
        rw [Finset.mem_insert, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hc1 hc2
        rcases hc1 with rfl | ⟨hac, _⟩
        · rcases hc2 with hcb | ⟨hbc, _⟩
          · exact absurd hcb hab_eq
          · exact absurd hbc.symm hab
        · rcases hc2 with rfl | ⟨hbc, _⟩
          · exact absurd hac hab
          · exact ⟨c, hgc, hac, hbc.symm⟩
  -- 8. Exact Hessian decomposition: `kuramotoHessianQuad G θ v = ∑ r, (1/2) ∑_{a,b ∈ B r} A_{ab} (v a - v b)^2`.
  have hhess_decomp : ∀ v : Fin n → ℝ,
      kuramotoHessianQuad G θ v =
      ∑ r : Fin 4, (1 / 2 : ℝ) * ∑ a ∈ B r, ∑ b ∈ B r, if G.Adj a b then (v a - v b) ^ 2 else 0 := by
    intro v
    unfold kuramotoHessianQuad
    have hsplit_a : ∀ f : Fin n → ℝ, ∑ a : Fin n, f a = ∑ r : Fin 4, ∑ a ∈ B r, f a := fun f => by
      have h := Finset.sum_biUnion (s := (Finset.univ : Finset (Fin 4))) (t := B) (f := f) (by
        intro r1 _ r2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro a h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
      have hunion : Finset.univ.biUnion B = (Finset.univ : Finset (Fin n)) := by ext a; simp [B]
      rw [hunion] at h; exact h
    rw [hsplit_a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    have hga : g a = r := (Finset.mem_filter.mp ha).2
    rw [hsplit_a]
    rw [Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun b hb => ?_
      have hgb : g b = r := (Finset.mem_filter.mp hb).2
      by_cases hab : G.Adj a b
      · simp [hab, (hcos_same a b (hga.trans hgb.symm)).1]
      · simp [hab]
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun b hb => ?_
      have hgb : g b = r' := (Finset.mem_filter.mp hb).2
      by_cases hab : G.Adj a b
      · have hga4 := (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) r
        have hgb4 := (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) r'
        rcases hga4 with rfl | rfl | rfl | rfl <;> rcases hgb4 with rfl | rfl | rfl | rfl
        all_goals
          solve
          | (exact absurd rfl hr')
          | (exfalso; exact hno_opp a b hab (by rw [hga, hgb]; decide))
          | (have hc := (hcos_adj a b (by rw [hga, hgb]; decide)).1; simp [hab, hc])
          | (have hc := (hcos_adj_rev a b (by rw [hga, hgb]; decide)).1; simp [hab, hc])
      · simp [hab]
    · intro h; exact absurd (Finset.mem_univ r) h
  -- 9. Exact kernel on rigid group shifts AND uniform spectral gap `≥ 5 n (u - 7/10)` on zero-mean vectors!
  have hker_rigid : ∀ v : Fin n → ℝ, (∀ a b : Fin n, g a = g b → v a = v b) →
      kuramotoHessianQuad G θ v = 0 := by
    intro v hrig
    rw [hhess_decomp]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
    have hgab : g a = g b := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
    simp [hrig a b hgab]
  have hgap : ∀ v : Fin n → ℝ, (∀ r : Fin 4, ∑ a ∈ B r, v a = 0) →
      5 * (n : ℝ) * (u - 7 / 10) * ∑ a : Fin n, (v a) ^ 2 ≤ kuramotoHessianQuad G θ v := by
    intro v hzero_mean
    rw [hhess_decomp]
    have hsplit_v : ∑ a : Fin n, (v a) ^ 2 = ∑ r : Fin 4, ∑ a ∈ B r, (v a) ^ 2 := by
      have h := Finset.sum_biUnion (s := (Finset.univ : Finset (Fin 4))) (t := B) (f := fun a => (v a) ^ 2) (by
        intro r1 _ r2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro a h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
      have hunion : Finset.univ.biUnion B = (Finset.univ : Finset (Fin n)) := by ext a; simp [B]
      rw [hunion] at h; exact h
    rw [hsplit_v, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    -- Complete graph Laplacian minus missing-edge Laplacian on `B r`!
    have hcomp : (1 / 2 : ℝ) * ∑ a ∈ B r, ∑ b ∈ B r, (v a - v b) ^ 2 =
        ((B r).card : ℝ) * ∑ a ∈ B r, (v a) ^ 2 := by
      have hexp : ∑ a ∈ B r, ∑ b ∈ B r, (v a - v b) ^ 2 =
          2 * ((B r).card : ℝ) * (∑ a ∈ B r, (v a) ^ 2) - 2 * (∑ a ∈ B r, v a) ^ 2 := by
        have h1 : ∀ a b : Fin n, (v a - v b) ^ 2 = (v a) ^ 2 + (v b) ^ 2 - 2 * (v a * v b) := fun a b => by ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      rw [hexp, hzero_mean r]; ring
    have hdiff : (1 / 2 : ℝ) * ∑ a ∈ B r, ∑ b ∈ B r, (if G.Adj a b then (v a - v b) ^ 2 else 0) =
        ((B r).card : ℝ) * (∑ a ∈ B r, (v a) ^ 2) -
        (1 / 2 : ℝ) * ∑ a ∈ B r, ∑ b ∈ B r, (if a ≠ b ∧ ¬G.Adj a b then (v a - v b) ^ 2 else 0) := by
      rw [← hcomp]
      have hpt : ∀ a b : Fin n,
          (if G.Adj a b then (v a - v b) ^ 2 else 0) =
          (v a - v b) ^ 2 - (if a ≠ b ∧ ¬G.Adj a b then (v a - v b) ^ 2 else 0) := by
        intro a b
        by_cases heq : a = b
        · subst heq; simp
        · by_cases hab : G.Adj a b <;> simp [heq, hab]
      simp_rw [hpt, Finset.sum_sub_distrib]; ring
    have hmiss_le : (1 / 2 : ℝ) * ∑ a ∈ B r, ∑ b ∈ B r, (if a ≠ b ∧ ¬G.Adj a b then (v a - v b) ^ 2 else 0) ≤
        2 * ∑ a ∈ B r, (((B r).card : ℝ) - (((G.neighborFinset a ∩ B r).card : ℝ) + 1)) * (v a) ^ 2 := by
      have hsq : ∑ a ∈ B r, ∑ b ∈ B r, (if a ≠ b ∧ ¬G.Adj a b then (v a - v b) ^ 2 else 0) ≤
          ∑ a ∈ B r, ∑ b ∈ B r, (if a ≠ b ∧ ¬G.Adj a b then 2 * (v a) ^ 2 + 2 * (v b) ^ 2 else 0) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        split_ifs
        · nlinarith [sq_nonneg (v a + v b)]
        · exact le_refl 0
      have hsym_miss : (∑ a ∈ B r, ∑ b ∈ B r, if a ≠ b ∧ ¬G.Adj a b then 2 * (v a) ^ 2 + 2 * (v b) ^ 2 else 0) =
          4 * ∑ a ∈ B r, (∑ b ∈ B r, if a ≠ b ∧ ¬G.Adj a b then (1 : ℝ) else 0) * (v a) ^ 2 := by
        have hsplit2 : ∀ a b : Fin n,
            (if a ≠ b ∧ ¬G.Adj a b then 2 * (v a) ^ 2 + 2 * (v b) ^ 2 else 0) =
            (if a ≠ b ∧ ¬G.Adj a b then 2 * (v a) ^ 2 else 0) +
            (if a ≠ b ∧ ¬G.Adj a b then 2 * (v b) ^ 2 else 0) := by
          intro a b; split_ifs <;> ring
        simp_rw [hsplit2, Finset.sum_add_distrib]
        have hswap : (∑ a ∈ B r, ∑ b ∈ B r, if a ≠ b ∧ ¬G.Adj a b then 2 * (v b) ^ 2 else 0) =
            ∑ a ∈ B r, ∑ b ∈ B r, if a ≠ b ∧ ¬G.Adj a b then 2 * (v a) ^ 2 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          have hiff : (b ≠ a ∧ ¬G.Adj b a) ↔ (a ≠ b ∧ ¬G.Adj a b) :=
            ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 h.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 h.symm⟩⟩
          simp [hiff]
        rw [hswap, ← two_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> ring
      have hcnt_miss : ∀ a ∈ B r,
          (∑ b ∈ B r, if a ≠ b ∧ ¬G.Adj a b then (1 : ℝ) else 0) =
          ((B r).card : ℝ) - (((G.neighborFinset a ∩ B r).card : ℝ) + 1) := by
        intro a ha
        have hpart : ∀ b ∈ B r,
            (if a ≠ b ∧ ¬G.Adj a b then (1 : ℝ) else 0) +
            (if G.Adj a b then (1 : ℝ) else 0) +
            (if a = b then (1 : ℝ) else 0) = 1 := by
          intro b _
          by_cases heq : a = b
          · subst heq; simp
          · by_cases hab : G.Adj a b <;> simp [heq, hab]
        have hsum1 := Finset.sum_congr rfl hpart
        simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum1
        have hadj_c : (∑ b ∈ B r, if G.Adj a b then (1 : ℝ) else 0) = ((G.neighborFinset a ∩ B r).card : ℝ) := by
          rw [← Finset.sum_filter]
          have hset : (B r).filter (fun b => G.Adj a b) = G.neighborFinset a ∩ B r := by
            ext b; simp [SimpleGraph.mem_neighborFinset, and_comm]
          rw [hset]; simp
        have hself_c : (∑ b ∈ B r, if a = b then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hba; simp [Ne.symm hba]
          · intro h; exact absurd ha h
        rw [hadj_c, hself_c] at hsum1
        linarith
      calc (1 / 2 : ℝ) * ∑ a ∈ B r, ∑ b ∈ B r, (if a ≠ b ∧ ¬G.Adj a b then (v a - v b) ^ 2 else 0)
          ≤ (1 / 2 : ℝ) * (4 * ∑ a ∈ B r, (∑ b ∈ B r, if a ≠ b ∧ ¬G.Adj a b then (1 : ℝ) else 0) * (v a) ^ 2) := by
            rw [← hsym_miss]; linarith
        _ = 2 * ∑ a ∈ B r, (((B r).card : ℝ) - (((G.neighborFinset a ∩ B r).card : ℝ) + 1)) * (v a) ^ 2 := by
            rw [show (1 / 2 : ℝ) * (4 * ∑ a ∈ B r, (∑ b ∈ B r, if a ≠ b ∧ ¬G.Adj a b then (1 : ℝ) else 0) * (v a) ^ 2) =
                2 * ∑ a ∈ B r, (∑ b ∈ B r, if a ≠ b ∧ ¬G.Adj a b then (1 : ℝ) else 0) * (v a) ^ 2 by ring]
            congr 1; refine Finset.sum_congr rfl fun a ha => by rw [hcnt_miss a ha]
    rw [hdiff]
    have hcoeff : ∀ a ∈ B r,
        5 * (n : ℝ) * (u - 7 / 10) * (v a) ^ 2 ≤
        (((B r).card : ℝ) - 2 * (((B r).card : ℝ) - (((G.neighborFinset a ∩ B r).card : ℝ) + 1))) * (v a) ^ 2 := by
      intro a ha
      have hd := hint_deg r a ha
      have hle : 5 * (n : ℝ) * (u - 7 / 10) ≤
          ((B r).card : ℝ) - 2 * (((B r).card : ℝ) - (((G.neighborFinset a ∩ B r).card : ℝ) + 1)) := by linarith
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg (v a))
    have hsum_c := Finset.sum_le_sum hcoeff
    rw [← Finset.mul_sum] at hsum_c
    have hcomb : ∑ a ∈ B r,
        (((B r).card : ℝ) - 2 * (((B r).card : ℝ) - (((G.neighborFinset a ∩ B r).card : ℝ) + 1))) * (v a) ^ 2 =
        ((B r).card : ℝ) * (∑ a ∈ B r, (v a) ^ 2) -
        2 * ∑ a ∈ B r, (((B r).card : ℝ) - (((G.neighborFinset a ∩ B r).card : ℝ) + 1)) * (v a) ^ 2 := by
      have hpt : ∀ a ∈ B r,
          (((B r).card : ℝ) - 2 * (((B r).card : ℝ) - (((G.neighborFinset a ∩ B r).card : ℝ) + 1))) * (v a) ^ 2 =
          ((B r).card : ℝ) * (v a) ^ 2 -
          2 * ((((B r).card : ℝ) - (((G.neighborFinset a ∩ B r).card : ℝ) + 1)) * (v a) ^ 2) := fun a _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  -- 10. Exact Product-of-Sines Rigid Energy Identity!
  have hprod_energy : ∀ x : Fin 3 → ℝ,
      kuramotoEnergy G (fun a => θ a + rigidCentered g x a) - kuramotoEnergy G θ =
      4 * (m_adj : ℝ) * Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2) := by
    intro x
    let d : Fin 4 → ℝ := fun r => match r with
      | 0 => x 0 - x 1 + x 2
      | 1 => x 0 + x 1 - x 2
      | 2 => -x 0 + x 1 + x 2
      | 3 => -x 0 - x 1 - x 2
    have hshift_diff : ∀ a b : Fin n,
        rigidCentered g x a - rigidCentered g x b = rigidShift g x a - rigidShift g x b := fun a b => by
      unfold rigidCentered; ring
    have hd_adj : ∀ a b : Fin n, g b = g a + 1 →
        rigidShift g x b - rigidShift g x a = d (g a) := by
      intro a b hgb
      unfold rigidShift; rw [hgb]
      generalize g a = ga
      rcases (by decide : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) ga with rfl | rfl | rfl | rfl <;>
        simp [Fin.reduceAdd, d] <;> ring
    have hcos_shift : ∀ a b : Fin n, G.Adj a b →
        (1 - Real.cos ((θ a + rigidCentered g x a) - (θ b + rigidCentered g x b))) -
        (1 - Real.cos (θ a - θ b)) =
        (if g b = g a + 1 then Real.sin (d (g a)) else 0) +
        (if g a = g b + 1 then Real.sin (d (g b)) else 0) := by
      intro a b hab
      have harg : (θ a + rigidCentered g x a) - (θ b + rigidCentered g x b) =
          (θ a - θ b) + (rigidShift g x a - rigidShift g x b) := by
        linarith [hshift_diff a b]
      rw [harg, Real.cos_add]
      have hga4 := (by decide : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) (g a)
      have hgb4 := (by decide : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) (g b)
      rcases hga4 with hga | hga | hga | hga <;> rcases hgb4 with hgb | hgb | hgb | hgb
      all_goals
        solve
        | (exfalso; exact hno_opp a b hab (by rw [hga, hgb]; decide))
        | (have hs := hcos_same a b (by rw [hga, hgb]);
           have hrs : rigidShift g x a - rigidShift g x b = 0 := by simp [rigidShift, hga, hgb]
           rw [hs.1, hs.2, hrs, hga, hgb]; simp)
        | (have ha1 : g b = g a + 1 := by rw [hga, hgb]; decide;
           have hs := hcos_adj a b ha1;
           have hrs : rigidShift g x a - rigidShift g x b = -d (g a) := by linarith [hd_adj a b ha1];
           rw [hs.1, hs.2, hrs, Real.sin_neg, hga, hgb]; simp)
        | (have ha2 : g a = g b + 1 := by rw [hga, hgb]; decide;
           have hs := hcos_adj_rev a b ha2;
           have hrs : rigidShift g x a - rigidShift g x b = d (g b) := hd_adj b a ha2;
           rw [hs.1, hs.2, hrs, hga, hgb]; simp)
    unfold kuramotoEnergy
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hsum_eq : (∑ a : Fin n, ((∑ b : Fin n, if G.Adj a b then 1 - Real.cos (θ a + rigidCentered g x a - (θ b + rigidCentered g x b)) else 0) -
        ∑ b : Fin n, if G.Adj a b then 1 - Real.cos (θ a - θ b) else 0)) =
        2 * ∑ r : Fin 4, (adjEdgeCount G g r (r + 1) : ℝ) * Real.sin (d r) := by
      have h1 : ∀ a : Fin n,
          (∑ b : Fin n, if G.Adj a b then 1 - Real.cos (θ a + rigidCentered g x a - (θ b + rigidCentered g x b)) else 0) -
          (∑ b : Fin n, if G.Adj a b then 1 - Real.cos (θ a - θ b) else 0) =
          (∑ b : Fin n, if G.Adj a b ∧ g b = g a + 1 then Real.sin (d (g a)) else 0) +
          (∑ b : Fin n, if G.Adj a b ∧ g a = g b + 1 then Real.sin (d (g b)) else 0) := by
        intro a
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hab : G.Adj a b
        · simp only [hab, true_and, ↓reduceIte]
          exact hcos_shift a b hab
        · simp [hab]
      simp_rw [h1, Finset.sum_add_distrib]
      have hswap : (∑ a : Fin n, ∑ b : Fin n, if G.Adj a b ∧ g a = g b + 1 then Real.sin (d (g b)) else 0) =
          ∑ a : Fin n, ∑ b : Fin n, if G.Adj a b ∧ g b = g a + 1 then Real.sin (d (g a)) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have hiff : (G.Adj b a ∧ g b = g a + 1) ↔ (G.Adj a b ∧ g b = g a + 1) :=
          ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩
        simp [hiff]
      rw [hswap, ← two_mul]
      congr 1
      have hpart_r : ∀ f : Fin n → ℝ, ∑ a : Fin n, f a = ∑ r : Fin 4, ∑ a ∈ B r, f a := fun f => by
        have h := Finset.sum_biUnion (s := (Finset.univ : Finset (Fin 4))) (t := B) (f := f) (by
          intro r1 _ r2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro a h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
        have hunion : Finset.univ.biUnion B = (Finset.univ : Finset (Fin n)) := by ext a; simp [B]
        rw [hunion] at h; exact h
      rw [hpart_r]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hcnt_r : (∑ a ∈ B r, ∑ b : Fin n, if G.Adj a b ∧ g b = g a + 1 then Real.sin (d (g a)) else 0) =
          (adjEdgeCount G g r (r + 1) : ℝ) * Real.sin (d r) := by
        unfold adjEdgeCount; push_cast
        rw [Finset.sum_mul, hpart_r]
        rw [Finset.sum_eq_single r]
        · refine Finset.sum_congr rfl fun a ha => ?_
          have hga : g a = r := (Finset.mem_filter.mp ha).2
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [hga, true_and]; split_ifs <;> ring
        · intro r' _ hr'
          refine Finset.sum_eq_zero fun a ha => ?_
          have hga : g a = r' := (Finset.mem_filter.mp ha).2
          have hne : r' ≠ r := hr'
          simp [hga, hne]
        · intro h; exact absurd (Finset.mem_univ r) h
      exact hcnt_r
    rw [hsum_eq]
    simp_rw [hadj_all]
    rw [← Finset.mul_sum, Fin.sum_univ_four]
    simp only [d]
    rw [four_sin_sum_eq_prod (x 0) (x 1) (x 2)]
    ring
  -- 11. Positive definiteness of the 3 × 3 mass matrix `M = J^T J`!
  have hmass_pd : ∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < ∑ a : Fin n, (rigidCentered g x a) ^ 2 := by
    intro x hx_ne
    have hnn : 0 ≤ ∑ a : Fin n, (rigidCentered g x a) ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · exfalso
      have hall0 : ∀ a : Fin n, rigidCentered g x a = 0 := fun a => by
        have hsq : (rigidCentered g x a) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg (rigidCentered g x b))).mp h0.symm a (Finset.mem_univ a)
        exact sq_eq_zero_iff.mp hsq
      obtain ⟨a0', ha0'⟩ := hB_nonempty 0
      obtain ⟨a1', ha1'⟩ := hB_nonempty 1
      obtain ⟨a2', ha2'⟩ := hB_nonempty 2
      obtain ⟨a3', ha3'⟩ := hB_nonempty 3
      have hc0 := hall0 a0'; have hc1 := hall0 a1'; have hc2 := hall0 a2'; have hc3 := hall0 a3'
      unfold rigidCentered rigidShift at hc0 hc1 hc2 hc3
      rw [(Finset.mem_filter.mp ha0').2] at hc0
      rw [(Finset.mem_filter.mp ha1').2] at hc1
      rw [(Finset.mem_filter.mp ha2').2] at hc2
      rw [(Finset.mem_filter.mp ha3').2] at hc3
      simp only at hc0 hc1 hc2 hc3
      have hx0 : x 0 = 0 := by linarith
      have hx1 : x 1 = 0 := by linarith
      have hx2 : x 2 = 0 := by linarith
      apply hx_ne; ext i; fin_cases i <;> assumption
    · exact hpos
  exact ⟨g, m_adj, hm_pos, hno_opp, hadj_all, fun r => ⟨hB_lower r, hB_upper r⟩,
    hdiam2, hker_rigid, hgap, hprod_energy, hmass_pd⟩

/-! ### Part 3: All 14 Critical Directions of `P(x) = x_0 x_1 x_2` on Any Ellipsoid `E_W` (`W ≻ 0`) -/

/-- Product cubic `P(x) = x_0 x_1 x_2` on `ℝ^3`. -/
def prodCubic (x : Fin 3 → ℝ) : ℝ := x 0 * x 1 * x 2

/-- Gradient `∇P(x) = (x_1 x_2, x_0 x_2, x_0 x_1)` on `ℝ^3`. -/
def gradProdCubic (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1 * x 2, x 0 * x 2, x 0 * x 1]

/-- Hessian quadratic form `v^T ∇²P(x) v = 2 (x_0 v_1 v_2 + x_1 v_0 v_2 + x_2 v_0 v_1)`. -/
def hessProdCubicQuad (x v : Fin 3 → ℝ) : ℝ :=
  2 * (x 0 * v 1 * v 2 + x 1 * v 0 * v 2 + x 2 * v 0 * v 1)

/-- Symmetric positive definite `3 × 3` matrix predicate. -/
def IsSymmPosDef3 (W : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  W.IsSymm ∧ ∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < dotProduct v (W *ᵥ v)

/-- Critical-direction condition of `P` on the ellipsoid `{ ω | ω^T W ω = 1 }`:
`ω^T W ω = 1` and `∇P(ω) = 3 P(ω) (W ω)`. -/
def IsEllipsoidCrit (W : Matrix (Fin 3) (Fin 3) ℝ) (ω : Fin 3 → ℝ) : Prop :=
  dotProduct ω (W *ᵥ ω) = 1 ∧ gradProdCubic ω = (3 * prodCubic ω) • (W *ᵥ ω)

lemma symm_bilin_comm {W : Matrix (Fin 3) (Fin 3) ℝ} (hS : W.IsSymm) (u v : Fin 3 → ℝ) :
    dotProduct u (W *ᵥ v) = dotProduct v (W *ᵥ u) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : W j i = W i j := by
    have := congr_fun (congr_fun hS.eq i) j
    simpa [Matrix.transpose_apply] using this
  rw [hij]; ring

lemma dotProduct_single_left (k : Fin 3) (c : ℝ) (v : Fin 3 → ℝ) :
    dotProduct (Pi.single k c) v = c * v k := by
  unfold dotProduct
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hbk; simp [hbk]
  · intro h; exact absurd (Finset.mem_univ k) h

lemma mulVec_single (W : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) (c : ℝ) (i : Fin 3) :
    (W *ᵥ Pi.single k c) i = W i k * c := by
  unfold mulVec dotProduct
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hbk; simp [hbk]
  · intro h; exact absurd (Finset.mem_univ k) h

lemma symm_pos_def_diag_pos {W : Matrix (Fin 3) (Fin 3) ℝ} (hW : IsSymmPosDef3 W) (k : Fin 3) :
    0 < W k k := by
  let e : Fin 3 → ℝ := Pi.single k 1
  have hne : e ≠ 0 := fun h => by
    have := congr_fun h k; simp [e] at this
  have hpos := hW.2 e hne
  have hval : dotProduct e (W *ᵥ e) = W k k := by
    simp only [e, dotProduct_single_left, mulVec_single]; ring
  linarith

lemma symm_pos_def_nonneg {W : Matrix (Fin 3) (Fin 3) ℝ} (hW : IsSymmPosDef3 W) (v : Fin 3 → ℝ) :
    0 ≤ dotProduct v (W *ᵥ v) := by
  by_cases hv : v = 0
  · subst hv; simp
  · exact le_of_lt (hW.2 v hv)

lemma symm_pos_def_cauchy_schwarz {W : Matrix (Fin 3) (Fin 3) ℝ} (hW : IsSymmPosDef3 W)
    (u v : Fin 3 → ℝ) :
    (dotProduct u (W *ᵥ v)) ^ 2 ≤ dotProduct u (W *ᵥ u) * dotProduct v (W *ᵥ v) := by
  have hpoly : ∀ t : ℝ, 0 ≤ dotProduct (u + t • v) (W *ᵥ (u + t • v)) := fun t => symm_pos_def_nonneg hW _
  have hexp : ∀ t : ℝ, dotProduct (u + t • v) (W *ᵥ (u + t • v)) =
      dotProduct u (W *ᵥ u) + 2 * t * dotProduct u (W *ᵥ v) + t ^ 2 * dotProduct v (W *ᵥ v) := fun t => by
    rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
      symm_bilin_comm hW.1 v u]
    simp only [smul_eq_mul]; ring
  by_cases hv : v = 0
  · subst hv; simp
  · have ha : 0 < dotProduct v (W *ᵥ v) := hW.2 v hv
    have hmin := hpoly (-(dotProduct u (W *ᵥ v)) / dotProduct v (W *ᵥ v))
    rw [hexp] at hmin
    have hmul := mul_nonneg hmin (le_of_lt ha)
    have hne : dotProduct v (W *ᵥ v) ≠ 0 := ne_of_gt ha
    have hid : (dotProduct u (W *ᵥ u) +
        2 * (-(dotProduct u (W *ᵥ v)) / dotProduct v (W *ᵥ v)) * dotProduct u (W *ᵥ v) +
        (-(dotProduct u (W *ᵥ v)) / dotProduct v (W *ᵥ v)) ^ 2 * dotProduct v (W *ᵥ v)) *
        dotProduct v (W *ᵥ v) =
        dotProduct u (W *ᵥ u) * dotProduct v (W *ᵥ v) - (dotProduct u (W *ᵥ v)) ^ 2 := by
      field_simp [hne]; ring
    linarith

/-- Axis critical points (`P(ω) = 0`): every critical point with `P(ω) = 0` is one of the
6 coordinate axis points `± e_k / √(W k k)`, and at every axis point there is a nonzero
tangent vector `v` with `v^T ∇²P(ω) v < 0` (strictly expanding angular direction for `-grad_E P`). -/
theorem ellipsoid_crit_axis_classification_and_instability {W : Matrix (Fin 3) (Fin 3) ℝ}
    (hW : IsSymmPosDef3 W) {ω : Fin 3 → ℝ} (hcrit : IsEllipsoidCrit W ω) (hP0 : prodCubic ω = 0) :
    (∃ k : Fin 3, (ω k = 1 / Real.sqrt (W k k) ∨ ω k = -(1 / Real.sqrt (W k k))) ∧ ∀ j ≠ k, ω j = 0) ∧
    (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ dotProduct ω (W *ᵥ v) = 0 ∧ hessProdCubicQuad ω v < 0) := by
  have hgrad0 : gradProdCubic ω = 0 := by rw [hcrit.2, hP0]; simp
  have h01 : ω 1 * ω 2 = 0 := by have := congr_fun hgrad0 0; simpa [gradProdCubic] using this
  have h02 : ω 0 * ω 2 = 0 := by have := congr_fun hgrad0 1; simpa [gradProdCubic] using this
  have h12 : ω 0 * ω 1 = 0 := by have := congr_fun hgrad0 2; simpa [gradProdCubic] using this
  have hne0 : ω ≠ 0 := fun h => by
    have := hcrit.1; rw [h] at this; simp at this
  have hex_k : ∃ k : Fin 3, ω k ≠ 0 ∧ ∀ j ≠ k, ω j = 0 := by
    by_cases h0 : ω 0 ≠ 0
    · refine ⟨0, h0, fun j hj => ?_⟩
      fin_cases j
      · exact absurd rfl hj
      · exact (mul_eq_zero.mp h12).resolve_left h0
      · exact (mul_eq_zero.mp h02).resolve_left h0
    · push Not at h0
      by_cases h1 : ω 1 ≠ 0
      · refine ⟨1, h1, fun j hj => ?_⟩
        fin_cases j
        · exact h0
        · exact absurd rfl hj
        · exact (mul_eq_zero.mp h01).resolve_left h1
      · push Not at h1
        have h2 : ω 2 ≠ 0 := fun h2 => hne0 (by ext j; fin_cases j <;> assumption)
        refine ⟨2, h2, fun j hj => ?_⟩
        fin_cases j
        · exact h0
        · exact h1
        · exact absurd rfl hj
  obtain ⟨k, hwk_ne, hother0⟩ := hex_k
  have hWkk_pos : 0 < W k k := symm_pos_def_diag_pos hW k
  have hquad_eq : dotProduct ω (W *ᵥ ω) = (ω k) ^ 2 * W k k := by
    have hω_single : ω = Pi.single k (ω k) := by
      ext j
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk, hother0 j hjk]
    conv_lhs => rw [hω_single]
    rw [dotProduct_single_left, mulVec_single]; ring
  have hsq_eq : (ω k) ^ 2 = (1 / Real.sqrt (W k k)) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hWkk_pos)]
    have h1 := hcrit.1; rw [hquad_eq] at h1
    field_simp [ne_of_gt hWkk_pos]; linarith
  have haxis : ω k = 1 / Real.sqrt (W k k) ∨ ω k = -(1 / Real.sqrt (W k k)) := sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq
  refine ⟨⟨k, haxis, hother0⟩, ?_⟩
  -- Construct an explicit nonzero tangent vector `v` with `hessProdCubicQuad ω v < 0`!
  let sgn : ℝ := if 0 < ω k then -1 else 1
  have hsgn_neg : ω k * sgn < 0 := by
    simp only [sgn]; split_ifs with hp
    · nlinarith
    · have hlt : ω k < 0 := lt_of_le_of_ne (not_lt.mp hp) hwk_ne
      nlinarith
  -- Let j, l be the two other indices; set v j = 1, v l = sgn, v k = -(W k j + sgn * W k l) / W k k.
  let j : Fin 3 := k + 1
  let l : Fin 3 := k + 2
  have hkj : k ≠ j := by fin_cases k <;> decide
  have hkl : k ≠ l := by fin_cases k <;> decide
  have hjl : j ≠ l := by fin_cases k <;> decide
  let v : Fin 3 → ℝ := fun i =>
    if i = j then 1 else if i = l then sgn else -(W k j + sgn * W k l) / W k k
  have hv_ne : v ≠ 0 := fun h => by
    have := congr_fun h j; simp [v] at this
  have htan : dotProduct ω (W *ᵥ v) = 0 := by
    have hω_single : ω = Pi.single k (ω k) := by
      ext i; by_cases hik : i = k
      · subst hik; simp
      · simp [hik, hother0 i hik]
    rw [hω_single]
    simp only [dotProduct, mulVec, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsum3 : (∑ i : Fin 3, W k i * v i) = W k k * v k + W k j * v j + W k l * v l := by
      fin_cases k <;> simp [j, l, Fin.sum_univ_three] <;> ring
    rw [hsum3]
    have hvk : v k = -(W k j + sgn * W k l) / W k k := by simp [v, hkj, hkl]
    have hvj : v j = 1 := by simp [v]
    have hvl : v l = sgn := by simp [v, hjl.symm]
    rw [hvk, hvj, hvl]
    field_simp [ne_of_gt hWkk_pos]; ring
  have hhess : hessProdCubicQuad ω v < 0 := by
    have hval : hessProdCubicQuad ω v = 2 * ω k * sgn := by
      unfold hessProdCubicQuad
      have hvj : v j = 1 := by simp [v]
      have hvl : v l = sgn := by simp [v, hjl.symm]
      rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) k with rfl | rfl | rfl
      · have h1 := hother0 1 (by decide); have h2 := hother0 2 (by decide)
        have hv1 : v 1 = 1 := hvj; have hv2 : v 2 = sgn := hvl
        rw [h1, h2, hv1, hv2]; ring
      · have h0 := hother0 0 (by decide); have h2 := hother0 2 (by decide)
        have hv2 : v 2 = 1 := hvj; have hv0 : v 0 = sgn := hvl
        rw [h0, h2, hv2, hv0]; ring
      · have h0 := hother0 0 (by decide); have h1 := hother0 1 (by decide)
        have hv0 : v 0 = 1 := hvj; have hv1 : v 1 = sgn := hvl
        rw [h0, h1, hv0, hv1]; ring
    linarith
  exact ⟨v, hv_ne, htan, hhess⟩

/-- Exact tangential Hessian identity (with symmetry of `W`) at any interior octant critical point:
`v^T (∇²P(ω) - 3 P(ω) W) v = -P(ω) * (∑_i (v_i / ω_i)^2 + 3 v^T W v)`. -/
lemma ellipsoid_octant_hessian_eq {W : Matrix (Fin 3) (Fin 3) ℝ} (hS : W.IsSymm)
    {ω v : Fin 3 → ℝ} (hcrit : IsEllipsoidCrit W ω)
    (hω_ne : ∀ i : Fin 3, ω i ≠ 0) (htan : dotProduct ω (W *ᵥ v) = 0) :
    hessProdCubicQuad ω v - 3 * prodCubic ω * dotProduct v (W *ᵥ v) =
    -prodCubic ω * ((v 0 / ω 0) ^ 2 + (v 1 / ω 1) ^ 2 + (v 2 / ω 2) ^ 2 + 3 * dotProduct v (W *ᵥ v)) := by
  have hP_ne : prodCubic ω ≠ 0 := mul_ne_zero (mul_ne_zero (hω_ne 0) (hω_ne 1)) (hω_ne 2)
  have hdot : dotProduct (gradProdCubic ω) v = 0 := by
    rw [hcrit.2, smul_dotProduct, dotProduct_comm, symm_bilin_comm hS v ω, htan, smul_zero]
  have hlin : ω 1 * ω 2 * v 0 + ω 0 * ω 2 * v 1 + ω 0 * ω 1 * v 2 = 0 := by
    simpa [dotProduct, gradProdCubic, Fin.sum_univ_three] using hdot
  have hsum0 : v 0 / ω 0 + v 1 / ω 1 + v 2 / ω 2 = 0 := by
    have hmul : prodCubic ω * (v 0 / ω 0 + v 1 / ω 1 + v 2 / ω 2) = 0 := by
      unfold prodCubic; field_simp [hω_ne 0, hω_ne 1, hω_ne 2]; linarith
    exact (mul_eq_zero.mp hmul).resolve_left hP_ne
  have hident : 2 * (ω 0 * v 1 * v 2 + ω 1 * v 0 * v 2 + ω 2 * v 0 * v 1) =
      -(ω 0 * ω 1 * ω 2) * ((v 0 / ω 0) ^ 2 + (v 1 / ω 1) ^ 2 + (v 2 / ω 2) ^ 2) +
      (ω 0 * ω 1 * ω 2) * (v 0 / ω 0 + v 1 / ω 1 + v 2 / ω 2) ^ 2 := by
    field_simp [hω_ne 0, hω_ne 1, hω_ne 2]; ring
  rw [hsum0, zero_pow two_ne_zero, mul_zero, add_zero] at hident
  unfold hessProdCubicQuad prodCubic; linarith

/-- Uniqueness of the critical point of `P` in any open octant on `E_W` (via strict concavity of `log |P|`). -/
lemma ellipsoid_octant_crit_unique {W : Matrix (Fin 3) (Fin 3) ℝ} (hW : IsSymmPosDef3 W)
    {σ : Fin 3 → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    {ω η : Fin 3 → ℝ}
    (hω_oct : ∀ i, 0 < σ i * ω i) (hη_oct : ∀ i, 0 < σ i * η i)
    (hω_crit : IsEllipsoidCrit W ω) (hη_crit : IsEllipsoidCrit W η) :
    ω = η := by
  -- For any two points ω, η in the same open octant on E_W, if ω is critical then
  -- ∑_i (η_i / ω_i) = 3 * (ω^T W η) ≤ 3 (by Cauchy-Schwarz), whereas by strict concavity of log,
  -- log(|P(η)|/|P(ω)|) = ∑_i log(η_i/ω_i) < ∑_i (η_i/ω_i - 1) ≤ 0 whenever η ≠ ω!
  by_contra hne
  have hratio_pos : ∀ a b : Fin 3 → ℝ, (∀ i, 0 < σ i * a i) → (∀ i, 0 < σ i * b i) →
      ∀ i, 0 < b i / a i := by
    intro a b ha hb i
    have h1 := ha i; have h2 := hb i
    rcases hσ i with hs | hs <;> rw [hs] at h1 h2
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hlog_lt : ∀ a b : Fin 3 → ℝ, (∀ i, 0 < σ i * a i) → (∀ i, 0 < σ i * b i) →
      IsEllipsoidCrit W a → dotProduct b (W *ᵥ b) = 1 → a ≠ b →
      Real.log (b 0 / a 0) + Real.log (b 1 / a 1) + Real.log (b 2 / a 2) < 0 := by
    intro a b ha hb ha_crit hb_ell hab_ne
    have ha_ne : ∀ i, a i ≠ 0 := fun i h => by have := ha i; rw [h, mul_zero] at this; linarith
    have hP_ne : prodCubic a ≠ 0 := mul_ne_zero (mul_ne_zero (ha_ne 0) (ha_ne 1)) (ha_ne 2)
    have hsum_eq : b 0 / a 0 + b 1 / a 1 + b 2 / a 2 = 3 * dotProduct a (W *ᵥ b) := by
      have hdot : dotProduct (gradProdCubic a) b = 3 * prodCubic a * dotProduct a (W *ᵥ b) := by
        rw [ha_crit.2, smul_dotProduct, dotProduct_comm, symm_bilin_comm hW.1 b a]
        simp only [smul_eq_mul]
      have hlin : a 1 * a 2 * b 0 + a 0 * a 2 * b 1 + a 0 * a 1 * b 2 =
          3 * (a 0 * a 1 * a 2) * dotProduct a (W *ᵥ b) := by
        simpa [dotProduct, gradProdCubic, prodCubic, Fin.sum_univ_three] using hdot
      have hmul : prodCubic a * (b 0 / a 0 + b 1 / a 1 + b 2 / a 2) =
          prodCubic a * (3 * dotProduct a (W *ᵥ b)) := by
        unfold prodCubic; field_simp [ha_ne 0, ha_ne 1, ha_ne 2]; linarith
      exact mul_left_cancel₀ hP_ne hmul
    have hcs := symm_pos_def_cauchy_schwarz hW a b
    rw [ha_crit.1, hb_ell, mul_one] at hcs
    have hdot_le1 : dotProduct a (W *ᵥ b) ≤ 1 := by nlinarith
    have hsum_le3 : b 0 / a 0 + b 1 / a 1 + b 2 / a 2 ≤ 3 := by linarith
    have hex_ne1 : ∃ i : Fin 3, b i / a i ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hab_ne; ext i
      have hi := hall i
      rw [div_eq_one_iff_eq (ha_ne i)] at hi
      exact hi.symm
    have hle : ∀ i : Fin 3, Real.log (b i / a i) ≤ b i / a i - 1 := fun i =>
      Real.log_le_sub_one_of_pos (hratio_pos a b ha hb i)
    obtain ⟨k, hk_ne1⟩ := hex_ne1
    have hlt_k : Real.log (b k / a k) < b k / a k - 1 :=
      Real.log_lt_sub_one_of_pos (hratio_pos a b ha hb k) hk_ne1
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
    rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) k with rfl | rfl | rfl <;> linarith
  have h1 := hlog_lt ω η hω_oct hη_oct hω_crit hη_crit.1 hne
  have h2 := hlog_lt η ω hη_oct hω_oct hη_crit hω_crit.1 (Ne.symm hne)
  have hinv : ∀ i : Fin 3, Real.log (ω i / η i) = -Real.log (η i / ω i) := fun i => by
    rw [← Real.log_inv, inv_div]
  rw [hinv 0, hinv 1, hinv 2] at h2
  linarith

/-- Existence, uniqueness, and strict instability of the critical direction of `P` in each of the
8 open octants on any ellipsoid `E_W` (`W ≻ 0`). -/
theorem ellipsoid_crit_octant_unique_and_unstable {W : Matrix (Fin 3) (Fin 3) ℝ}
    (hW : IsSymmPosDef3 W) {σ : Fin 3 → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    (∃! ω : Fin 3 → ℝ, (∀ i, 0 < σ i * ω i) ∧ IsEllipsoidCrit W ω) ∧
    (∀ ω : Fin 3 → ℝ, (∀ i, 0 < σ i * ω i) → IsEllipsoidCrit W ω →
      (0 < prodCubic ω → ∀ v : Fin 3 → ℝ, v ≠ 0 → dotProduct ω (W *ᵥ v) = 0 →
        3 * prodCubic ω * dotProduct v (W *ᵥ v) < -(hessProdCubicQuad ω v - 3 * prodCubic ω * dotProduct v (W *ᵥ v))) ∧
      (prodCubic ω < 0 → 0 < -(3 * prodCubic ω))) := by
  -- Existence: maximize continuous `(prodCubic y)^2` on the compact ellipsoid octant `K`.
  have hW_cont : Continuous (fun y : Fin 3 → ℝ => dotProduct y (W *ᵥ y)) := by
    simp only [dotProduct, mulVec, Fin.sum_univ_three]
    fun_prop
  -- Lower spectral bound on `W` over the unit sphere `S = Metric.sphere 0 1` shows `E_W` is bounded hence compact!
  have hS_comp : IsCompact (Metric.sphere (0 : Fin 3 → ℝ) 1) := isCompact_sphere (0 : Fin 3 → ℝ) 1
  have hS_ne : (Metric.sphere (0 : Fin 3 → ℝ) 1).Nonempty := by
    refine ⟨fun _ => 1, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, Pi.norm_def]
    have hne : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    simp [Finset.sup_const hne]
  obtain ⟨y_min, hy_min_mem, hy_min⟩ := hS_comp.exists_isMinOn hS_ne hW_cont.continuousOn
  have hc_pos : 0 < dotProduct y_min (W *ᵥ y_min) := by
    apply hW.2 y_min
    intro h0; have : dist y_min 0 = 1 := hy_min_mem; rw [h0, dist_self] at this; norm_num at this
  have hW_coerc : ∀ y : Fin 3 → ℝ, dotProduct y_min (W *ᵥ y_min) * ‖y‖ ^ 2 ≤ dotProduct y (W *ᵥ y) := by
    intro y
    by_cases hy : y = 0
    · subst hy; simp
    · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      let u : Fin 3 → ℝ := (‖y‖⁻¹) • y
      have hu_mem : u ∈ Metric.sphere (0 : Fin 3 → ℝ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]
        show ‖(‖y‖⁻¹) • y‖ = 1
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hyn)]
      have hmin : dotProduct y_min (W *ᵥ y_min) ≤ dotProduct u (W *ᵥ u) := hy_min hu_mem
      have hu_quad : dotProduct u (W *ᵥ u) = (‖y‖⁻¹) ^ 2 * dotProduct y (W *ᵥ y) := by
        simp only [u, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      rw [hu_quad] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖y‖)
      have hid : (‖y‖⁻¹) ^ 2 * dotProduct y (W *ᵥ y) * ‖y‖ ^ 2 = dotProduct y (W *ᵥ y) := by
        field_simp [ne_of_gt hyn]
      linarith
  let K : Set (Fin 3 → ℝ) := { y | dotProduct y (W *ᵥ y) = 1 } ∩ ⋂ i : Fin 3, { y | 0 ≤ σ i * y i }
  have hK_closed : IsClosed K :=
    (isClosed_eq hW_cont continuous_const).inter
      (isClosed_iInter fun i => isClosed_le continuous_const (continuous_const.mul (continuous_apply i)))
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1 / Real.sqrt (dotProduct y_min (W *ᵥ y_min)) + 1, fun y hy => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := hW_coerc y
    have hy1 : dotProduct y (W *ᵥ y) = 1 := hy.1
    rw [hy1] at h1
    have hsq : ‖y‖ ^ 2 ≤ (1 / Real.sqrt (dotProduct y_min (W *ᵥ y_min))) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hc_pos)]
      rw [le_div_iff₀ hc_pos]; linarith
    have hle := le_of_sq_le_sq hsq (by positivity)
    linarith
  have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  -- Construct an interior point `y0 ∈ K` with `prodCubic y0 ^ 2 > 0`.
  have hσ_ne : σ ≠ 0 := fun h => by
    have := congr_fun h 0; rcases hσ 0 with h1 | h1 <;> rw [h1] at this <;> norm_num at this
  have hWσ_pos : 0 < dotProduct σ (W *ᵥ σ) := hW.2 σ hσ_ne
  let y0 : Fin 3 → ℝ := (1 / Real.sqrt (dotProduct σ (W *ᵥ σ))) • σ
  have hy0_mem : y0 ∈ K := by
    refine ⟨?_, Set.mem_iInter.mpr fun i => ?_⟩
    · simp only [Set.mem_ofPred_eq, y0, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have hsq : (1 / Real.sqrt (dotProduct σ (W *ᵥ σ))) ^ 2 = 1 / dotProduct σ (W *ᵥ σ) := by
        rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hWσ_pos)]
      have hne := ne_of_gt hWσ_pos
      calc 1 / Real.sqrt (dotProduct σ (W *ᵥ σ)) * (1 / Real.sqrt (dotProduct σ (W *ᵥ σ)) * dotProduct σ (W *ᵥ σ))
          = (1 / Real.sqrt (dotProduct σ (W *ᵥ σ))) ^ 2 * dotProduct σ (W *ᵥ σ) := by ring
        _ = 1 / dotProduct σ (W *ᵥ σ) * dotProduct σ (W *ᵥ σ) := by rw [hsq]
        _ = 1 := by field_simp [hne]
    · simp only [Set.mem_ofPred_eq, y0, Pi.smul_apply, smul_eq_mul]
      have hσ2 : σ i * σ i = 1 := by rcases hσ i with h | h <;> rw [h] <;> norm_num
      have hmul : σ i * (1 / Real.sqrt (dotProduct σ (W *ᵥ σ)) * σ i) = 1 / Real.sqrt (dotProduct σ (W *ᵥ σ)) := by
        calc σ i * (1 / Real.sqrt (dotProduct σ (W *ᵥ σ)) * σ i)
            = 1 / Real.sqrt (dotProduct σ (W *ᵥ σ)) * (σ i * σ i) := by ring
          _ = 1 / Real.sqrt (dotProduct σ (W *ᵥ σ)) := by rw [hσ2, mul_one]
      rw [hmul]; positivity
  have hP2_cont : Continuous (fun y : Fin 3 → ℝ => (prodCubic y) ^ 2) := by
    unfold prodCubic
    exact (((continuous_apply 0).mul (continuous_apply 1)).mul (continuous_apply 2)).pow 2
  obtain ⟨ω, hω_mem, hω_max⟩ := hK_comp.exists_isMaxOn ⟨y0, hy0_mem⟩ hP2_cont.continuousOn
  have hP0_pos : 0 < (prodCubic y0) ^ 2 := by
    have hne : prodCubic y0 ≠ 0 := by
      unfold prodCubic; simp only [y0, Pi.smul_apply, smul_eq_mul]
      have hc : 1 / Real.sqrt (dotProduct σ (W *ᵥ σ)) ≠ 0 := by positivity
      have hs0 : σ 0 ≠ 0 := by rcases hσ 0 with h | h <;> rw [h] <;> norm_num
      have hs1 : σ 1 ≠ 0 := by rcases hσ 1 with h | h <;> rw [h] <;> norm_num
      have hs2 : σ 2 ≠ 0 := by rcases hσ 2 with h | h <;> rw [h] <;> norm_num
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc hs0) (mul_ne_zero hc hs1)) (mul_ne_zero hc hs2)
    exact sq_pos_of_ne_zero hne
  have hPω_pos : 0 < (prodCubic ω) ^ 2 := lt_of_lt_of_le hP0_pos (hω_max hy0_mem)
  have hω_ne : ∀ i : Fin 3, ω i ≠ 0 := by
    intro i hi
    have hP0 : prodCubic ω = 0 := by
      unfold prodCubic
      rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl <;> simp [hi]
    rw [hP0] at hPω_pos; norm_num at hPω_pos
  have hω_oct : ∀ i : Fin 3, 0 < σ i * ω i := fun i =>
    lt_of_le_of_ne (Set.mem_iInter.mp hω_mem.2 i)
      (Ne.symm (mul_ne_zero (by rcases hσ i with h | h <;> rw [h] <;> norm_num) (hω_ne i)))
  -- First-order optimality of `R(y) = (prodCubic y)^2 / (y^T W y)^3` along every coordinate `e_k` gives `IsEllipsoidCrit W ω`!
  have hω_crit : IsEllipsoidCrit W ω := by
    have hω1 : dotProduct ω (W *ᵥ ω) = 1 := hω_mem.1
    refine ⟨hω1, ?_⟩
    ext k
    -- For small `t`, `ω + t • e_k` stays in the open octant, so normalizing onto `K` gives `R(ω + t e_k) ≤ R(ω)`.
    let e : Fin 3 → ℝ := Pi.single k 1
    let g1 : ℝ → ℝ := fun t => prodCubic (ω + t • e)
    let q1 : ℝ → ℝ := fun t => dotProduct (ω + t • e) (W *ᵥ (ω + t • e))
    let R1 : ℝ → ℝ := fun t => (g1 t) ^ 2 / (q1 t) ^ 3
    have hR_max : IsLocalMax R1 0 := by
      -- For `|t| < |ω k|`, `σ i * (ω + t • e) i > 0` for all `i`.
      have hδ_pos : 0 < |ω k| := abs_pos.mpr (hω_ne k)
      rw [IsLocalMax, IsMaxFilter, Filter.eventually_iff_exists_mem]
      refine ⟨Metric.ball 0 |ω k|, Metric.ball_mem_nhds 0 hδ_pos, fun t ht => ?_⟩
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      let y := ω + t • e
      have hy_oct : ∀ i : Fin 3, 0 < σ i * y i := fun i => by
        by_cases hik : i = k
        · subst hik
          have h1 : y i = ω i + t := by simp [y, e]
          rw [h1]
          have h2 := hω_oct i
          have htb := abs_lt.mp ht
          rcases hσ i with hs | hs <;> rw [hs] at h2 ⊢
          · rw [abs_of_pos (by linarith)] at htb; linarith
          · rw [abs_of_neg (by linarith)] at htb; linarith
        · have h1 : y i = ω i := by simp [y, e, hik]
          rw [h1]; exact hω_oct i
      have hy_ne : y ≠ 0 := fun h => by have := hy_oct 0; rw [h] at this; simp at this
      have hq_pos : 0 < q1 t := hW.2 y hy_ne
      let s := 1 / Real.sqrt (q1 t)
      have hs_pos : 0 < s := by positivity
      have hsy_mem : s • y ∈ K := by
        refine ⟨?_, Set.mem_iInter.mpr fun i => ?_⟩
        · simp only [Set.mem_ofPred_eq, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, s]
          have hsq : (1 / Real.sqrt (q1 t)) ^ 2 = 1 / q1 t := by rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hq_pos)]
          have hne := ne_of_gt hq_pos
          calc 1 / Real.sqrt (q1 t) * (1 / Real.sqrt (q1 t) * q1 t)
              = (1 / Real.sqrt (q1 t)) ^ 2 * q1 t := by ring
            _ = 1 / q1 t * q1 t := by rw [hsq]
            _ = 1 := by field_simp [hne]
        · simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
          have := hy_oct i; nlinarith
      have hle : (prodCubic (s • y)) ^ 2 ≤ (prodCubic ω) ^ 2 := hω_max hsy_mem
      have hPs : (prodCubic (s • y)) ^ 2 = R1 t := by
        have hp : prodCubic (s • y) = s ^ 3 * g1 t := by
          dsimp only [prodCubic, g1, y, Pi.smul_apply, smul_eq_mul]; ring
        rw [hp, mul_pow, show (s ^ 3) ^ 2 = (s ^ 2) ^ 3 by ring]
        have hs2 : s ^ 2 = 1 / q1 t := by simp only [s]; rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hq_pos)]
        rw [hs2, div_pow, one_pow]; simp only [R1]; ring
      have hR0 : R1 0 = (prodCubic ω) ^ 2 := by simp [R1, g1, q1, hω1]
      rw [hPs] at hle; rw [hR0]; exact hle
    -- Compute `(d/dt)|_{t=0} R1(t) = 0` explicitly!
    have hg_eq : g1 = fun t => prodCubic ω + t * gradProdCubic ω k := by
      funext t; unfold g1 prodCubic gradProdCubic
      fin_cases k <;> simp [e] <;> ring
    have hq_eq : q1 = fun t => 1 + 2 * t * (W *ᵥ ω) k + t ^ 2 * W k k := by
      funext t; unfold q1
      rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
        symm_bilin_comm hW.1 e ω, hω1]
      have he1 : dotProduct ω (W *ᵥ e) = (W *ᵥ ω) k := by
        rw [symm_bilin_comm hW.1 ω e]
        simp only [e, dotProduct_single_left, one_mul]
      have he2 : dotProduct e (W *ᵥ e) = W k k := by
        simp only [e, dotProduct_single_left, mulVec_single]; ring
      rw [he1, he2]; simp only [smul_eq_mul]; ring
    have hdg : HasDerivAt g1 (gradProdCubic ω k) 0 := by
      rw [hg_eq]
      have h := ((hasDerivAt_id (0 : ℝ)).mul_const (gradProdCubic ω k)).const_add (prodCubic ω)
      simpa using h
    have hdq : HasDerivAt q1 (2 * (W *ᵥ ω) k) 0 := by
      rw [hq_eq]
      have h1 : HasDerivAt (fun t : ℝ => 1 + 2 * t * (W *ᵥ ω) k) (2 * (W *ᵥ ω) k) 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const ((W *ᵥ ω) k)
        simpa using this.const_add 1
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * W k k) 0 0 := by
        have := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (W k k))
        simpa using this
      convert h1.add h2 using 1; ring
    have hnum : HasDerivAt (fun t => (g1 t) ^ 2) (2 * prodCubic ω * gradProdCubic ω k) 0 := by
      have hg0 : g1 0 = prodCubic ω := by simp [g1]
      have h := hdg.pow 2
      rw [hg0] at h; convert h using 1; ring
    have hden : HasDerivAt (fun t => (q1 t) ^ 3) (6 * (W *ᵥ ω) k) 0 := by
      have hq0 : q1 0 = 1 := by simp [q1, hω1]
      have h := hdq.pow 3
      rw [hq0] at h; convert h using 1; ring
    have hq0_ne : (q1 0) ^ 3 ≠ 0 := by simp [q1, hω1]
    have hdR : HasDerivAt R1 (2 * prodCubic ω * gradProdCubic ω k - (prodCubic ω) ^ 2 * (6 * (W *ᵥ ω) k)) 0 := by
      have h := hnum.div hden hq0_ne
      have hg0 : g1 0 = prodCubic ω := by simp [g1]
      have hq0 : q1 0 = 1 := by simp [q1, hω1]
      rw [hg0, hq0] at h
      convert h using 1; ring
    have hzero := hR_max.hasDerivAt_eq_zero hdR
    have hP_ne : prodCubic ω ≠ 0 := fun h => by rw [h] at hPω_pos; norm_num at hPω_pos
    have hfac : 2 * prodCubic ω * (gradProdCubic ω k - 3 * prodCubic ω * (W *ᵥ ω) k) = 0 := by linarith
    have hdiff0 : gradProdCubic ω k - 3 * prodCubic ω * (W *ᵥ ω) k = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (by norm_num) hP_ne)
    simp only [Pi.smul_apply, smul_eq_mul]; linarith
  refine ⟨⟨ω, ⟨hω_oct, hω_crit⟩, fun η ⟨hη_oct, hη_crit⟩ =>
    (ellipsoid_octant_crit_unique hW hσ hω_oct hη_oct hω_crit hη_crit).symm⟩, ?_⟩
  intro ω' hω'_oct hω'_crit
  have hω'_ne : ∀ i : Fin 3, ω' i ≠ 0 := fun i h => by
    have := hω'_oct i; rw [h, mul_zero] at this; linarith
  constructor
  · intro hP_pos v hv_ne htan
    rw [ellipsoid_octant_hessian_eq hW.1 hω'_crit hω'_ne htan]
    have hv_sum_pos : 0 < (v 0 / ω' 0) ^ 2 + (v 1 / ω' 1) ^ 2 + (v 2 / ω' 2) ^ 2 := by
      have hex : ∃ i : Fin 3, v i ≠ 0 := by
        by_contra hall; push Not at hall; exact hv_ne (funext hall)
      obtain ⟨k, hk⟩ := hex
      have hk_pos : 0 < (v k / ω' k) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hk (hω'_ne k))
      have h0 := sq_nonneg (v 0 / ω' 0); have h1 := sq_nonneg (v 1 / ω' 1); have h2 := sq_nonneg (v 2 / ω' 2)
      rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) k with rfl | rfl | rfl <;> linarith
    nlinarith
  · intro hP_neg; linarith

/-- Every critical direction of `P` on any ellipsoid `E_W` (`W ≻ 0`) is either one of the
6 coordinate axis points or the unique critical point in one of the 8 open octants.
Consequently `{ ω | IsEllipsoidCrit W ω }` is finite (at most 14 points), and every critical
direction has a strictly positive expanding eigenvalue (angular or radial). -/
theorem ellipsoid_crit_finite_14 {W : Matrix (Fin 3) (Fin 3) ℝ} (hW : IsSymmPosDef3 W) :
    Set.Finite { ω : Fin 3 → ℝ | IsEllipsoidCrit W ω } ∧
    ∀ ω : Fin 3 → ℝ, IsEllipsoidCrit W ω →
      (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ dotProduct ω (W *ᵥ v) = 0 ∧
        hessProdCubicQuad ω v - 3 * prodCubic ω * dotProduct v (W *ᵥ v) < 0) ∨
      0 < -(3 * prodCubic ω) := by
  -- 1. Show finiteness by covering `{ ω | IsEllipsoidCrit W ω }` with 6 axis singletons + 8 octant singletons.
  let axisPts : Set (Fin 3 → ℝ) :=
    ⋃ (k : Fin 3), ({ Pi.single k (1 / Real.sqrt (W k k)) } ∪ { Pi.single k (-(1 / Real.sqrt (W k k))) })
  let octantSign : (Fin 3 → Bool) → (Fin 3 → ℝ) := fun b i => if b i then 1 else -1
  let octPts : Set (Fin 3 → ℝ) :=
    ⋃ (b : Fin 3 → Bool),
      { (ellipsoid_crit_octant_unique_and_unstable hW (σ := octantSign b) (fun i => by
          simp only [octantSign]; split_ifs <;> simp)).1.choose }
  have hsub : { ω : Fin 3 → ℝ | IsEllipsoidCrit W ω } ⊆ axisPts ∪ octPts := by
    intro ω hcrit
    by_cases hP0 : prodCubic ω = 0
    · left
      obtain ⟨⟨k, haxis, hother⟩, _⟩ := ellipsoid_crit_axis_classification_and_instability hW hcrit hP0
      rw [Set.mem_iUnion]; refine ⟨k, ?_⟩
      rcases haxis with hpos | hneg
      · left; simp only [Set.mem_singleton_iff]
        ext j; by_cases hjk : j = k
        · subst hjk; simp [hpos]
        · simp [hjk, hother j hjk]
      · right; simp only [Set.mem_singleton_iff]
        ext j; by_cases hjk : j = k
        · subst hjk; simp [hneg]
        · simp [hjk, hother j hjk]
    · right
      have hω_ne : ∀ i : Fin 3, ω i ≠ 0 := fun i hi => hP0 (by
        unfold prodCubic
        rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl <;> simp [hi])
      let b : Fin 3 → Bool := fun i => decide (0 < ω i)
      have hb_oct : ∀ i : Fin 3, 0 < octantSign b i * ω i := fun i => by
        simp only [octantSign, b]
        by_cases hp : 0 < ω i
        · simp [hp]
        · have hlt : ω i < 0 := lt_of_le_of_ne (not_lt.mp hp) (hω_ne i)
          simp [hp]; linarith
      rw [Set.mem_iUnion]; refine ⟨b, ?_⟩
      simp only [Set.mem_singleton_iff]
      exact (ellipsoid_crit_octant_unique_and_unstable hW (σ := octantSign b) (fun i => by
        simp only [octantSign]; split_ifs <;> simp)).1.choose_spec.2 ω ⟨hb_oct, hcrit⟩
  have hfin_axis : Set.Finite axisPts := Set.finite_iUnion fun _ => (Set.finite_singleton _).union (Set.finite_singleton _)
  have hfin_oct : Set.Finite octPts := Set.finite_iUnion fun _ => Set.finite_singleton _
  refine ⟨(hfin_axis.union hfin_oct).subset hsub, ?_⟩
  -- 2. Instability at every critical point!
  intro ω hcrit
  by_cases hP0 : prodCubic ω = 0
  · left
    obtain ⟨_, v, hv_ne, htan, hhess⟩ := ellipsoid_crit_axis_classification_and_instability hW hcrit hP0
    exact ⟨v, hv_ne, htan, by rw [hP0]; linarith⟩
  · have hω_ne : ∀ i : Fin 3, ω i ≠ 0 := fun i hi => hP0 (by
      unfold prodCubic
      rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl <;> simp [hi])
    let b : Fin 3 → Bool := fun i => decide (0 < ω i)
    have hb_oct : ∀ i : Fin 3, 0 < octantSign b i * ω i := fun i => by
      simp only [octantSign, b]
      by_cases hp : 0 < ω i
      · simp [hp]
      · have hlt : ω i < 0 := lt_of_le_of_ne (not_lt.mp hp) (hω_ne i)
        simp [hp]; linarith
    have hinst := (ellipsoid_crit_octant_unique_and_unstable hW (σ := octantSign b) (fun i => by
      simp only [octantSign]; split_ifs <;> simp)).2 ω hb_oct hcrit
    rcases lt_or_gt_of_ne hP0 with hneg | hpos
    · exact Or.inr (hinst.2 hneg)
    · left
      -- Construct any nonzero tangent vector `v` orthogonal to `W *ᵥ ω`!
      have hWω_ne : W *ᵥ ω ≠ 0 := fun h => by
        have h1 := hcrit.1; rw [h, dotProduct_zero] at h1; norm_num at h1
      let a := (W *ᵥ ω) 0; let b' := (W *ᵥ ω) 1; let c' := (W *ᵥ ω) 2
      let v : Fin 3 → ℝ := if a ≠ 0 ∨ b' ≠ 0 then ![-b', a, 0] else ![1, 0, 0]
      have hv_ne : v ≠ 0 := by
        simp only [v]; split_ifs with hab
        · intro h
          rcases hab with ha | hb
          · have := congr_fun h 1; simp at this; exact ha this
          · have := congr_fun h 0; simp at this; exact hb this
        · intro h; have := congr_fun h 0; simp at this
      have htan : dotProduct ω (W *ᵥ v) = 0 := by
        rw [symm_bilin_comm hW.1 ω v, dotProduct_comm]
        simp only [v]; split_ifs with hab
        · simp [dotProduct, Fin.sum_univ_three, a, b']; ring
        · push Not at hab
          simp [dotProduct, Fin.sum_univ_three, a, hab.1]
      have hv_W_pos : 0 < dotProduct v (W *ᵥ v) := hW.2 v hv_ne
      have hneg_hess := hinst.1 hpos v hv_ne htan
      exact ⟨v, hv_ne, htan, by nlinarith⟩

/-! ### Part 4: Cone-Exclusion Measure-Zero Theorem & ODE Exponential Escape -/

/-- Pure Mathlib `MeasureTheory.volume` theorem: any subset `S ⊆ (Fin d_v → ℝ) × (Fin d_u → ℝ)`
with `1 ≤ d_u` satisfying the cone exclusion property `‖p₁.2 - p₂.2‖ ≤ ‖p₁.1 - p₂.1‖` for all
`p₁, p₂ ∈ S` (without even assuming `MeasurableSet S`) has Lebesgue measure zero (`volume S = 0`). -/
theorem cone_excluded_set_measure_zero {d_v d_u : ℕ} (hdu : 1 ≤ d_u)
    (S : Set ((Fin d_v → ℝ) × (Fin d_u → ℝ)))
    (hcone : ∀ p₁ ∈ S, ∀ p₂ ∈ S, ‖p₁.2 - p₂.2‖ ≤ ‖p₁.1 - p₂.1‖) :
    volume S = 0 := by
  -- Pass to `closure S`, which is closed (hence measurable) and preserves the cone inequality!
  have hcone_cl : ∀ p₁ ∈ closure S, ∀ p₂ ∈ closure S, ‖p₁.2 - p₂.2‖ ≤ ‖p₁.1 - p₂.1‖ := by
    intro p₁ hp₁ p₂ hp₂
    have hcl1 : IsClosed (⋂ r ∈ S, { q : (Fin d_v → ℝ) × (Fin d_u → ℝ) | ‖q.2 - r.2‖ ≤ ‖q.1 - r.1‖ }) :=
      isClosed_biInter fun r _ =>
        isClosed_le ((continuous_snd.sub continuous_const).norm) ((continuous_fst.sub continuous_const).norm)
    have h1 : p₁ ∈ ⋂ r ∈ S, { q : (Fin d_v → ℝ) × (Fin d_u → ℝ) | ‖q.2 - r.2‖ ≤ ‖q.1 - r.1‖ } :=
      closure_minimal (fun q hq => Set.mem_biInter fun r hr => hcone q hq r hr) hcl1 hp₁
    have hcl2 : IsClosed { r : (Fin d_v → ℝ) × (Fin d_u → ℝ) | ‖p₁.2 - r.2‖ ≤ ‖p₁.1 - r.1‖ } :=
      isClosed_le ((continuous_const.sub continuous_snd).norm) ((continuous_const.sub continuous_fst).norm)
    exact closure_minimal (fun r hr => Set.mem_iInter₂.mp h1 r hr) hcl2 hp₂
  have hvol_cl : volume (closure S) = 0 := by
    rw [Measure.volume_eq_prod, Measure.measure_prod_null isClosed_closure.measurableSet]
    refine Filter.Eventually.of_forall fun v => ?_
    -- Each vertical slice `{ u | (v, u) ∈ closure S }` is a subsingleton!
    have hsub : (Prod.mk v ⁻¹' closure S).Subsingleton := by
      intro u₁ hu₁ u₂ hu₂
      have hle := hcone_cl (v, u₁) hu₁ (v, u₂) hu₂
      simp only [sub_self, norm_zero] at hle
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
    have : Nonempty (Fin d_u) := ⟨⟨0, by omega⟩⟩
    exact hsub.measure_zero volume
  exact measure_mono_null subset_closure hvol_cl

/-- ODE exponential escape inside an expanding cone: if `U(t) = ‖Δu(t)‖²` and `V(t) = ‖Δv(t)‖²`
are differentiable on `[0, ∞)` and satisfy `U'(t) ≥ c * U(t)` and `V'(t) ≤ (c/2) * U(t)` (`c > 0`)
whenever `V(t) ≤ U(t)`, then starting inside the cone `V(0) ≤ U(0)` with `U(0) > 0` forces
`U(t) ≥ U(0) * exp(c * t)` for all `t ≥ 0` (contradicting boundedness in any neighborhood!). -/
theorem ode_cone_invariance_escape {U V : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hU : ∀ t ≥ 0, HasDerivAt U (deriv U t) t)
    (hV : ∀ t ≥ 0, HasDerivAt V (deriv V t) t)
    (hstep : ∀ t ≥ 0, V t ≤ U t → c * U t ≤ deriv U t ∧ deriv V t ≤ (c / 2) * U t)
    (hinit_cone : V 0 ≤ U 0) (hinit_pos : 0 < U 0) :
    ∀ t ≥ 0, U 0 * Real.exp (c * t) ≤ U t := by
  -- First show `V t ≤ U t` and `0 < U t` for all `t ≥ 0`!
  have hcone_all : ∀ t ≥ 0, V t ≤ U t ∧ 0 < U t := by
    intro t ht
    by_contra hbad
    -- Let `t₀ = inf { s ≥ 0 | ¬(V s ≤ U s ∧ 0 < U s) }`.
    let E := { s : ℝ | 0 ≤ s ∧ ¬(V s ≤ U s ∧ 0 < U s) }
    have hE_ne : E.Nonempty := ⟨t, ht, hbad⟩
    have hE_bdd : BddBelow E := ⟨0, fun _ hs => hs.1⟩
    let t₀ := sInf E
    have ht₀_nn : 0 ≤ t₀ := le_csInf hE_ne fun _ hs => hs.1
    have hcontU : ContinuousOn U (Set.Ici 0) := fun s hs => (hU s hs).continuousAt.continuousWithinAt
    have hcontV : ContinuousOn V (Set.Ici 0) := fun s hs => (hV s hs).continuousAt.continuousWithinAt
    have hlt_good : ∀ s ∈ Set.Ico 0 t₀, V s ≤ U s ∧ 0 < U s := by
      intro s ⟨hs0, hslt⟩
      by_contra hnot
      have : t₀ ≤ s := csInf_le hE_bdd ⟨hs0, hnot⟩
      linarith
    -- On `[0, t₀]`, `U(s) * exp(-c * s)` is nondecreasing, so `U(t₀) ≥ U(0) * exp(c * t₀) > 0`!
    have hU_exp_t₀ : U 0 * Real.exp (c * t₀) ≤ U t₀ := by
      rcases eq_or_lt_of_le ht₀_nn with ht0 | ht0
      · rw [← ht0, mul_zero, Real.exp_zero, mul_one]
      · let f : ℝ → ℝ := fun s => U s * Real.exp (-c * s)
        have hf_cont : ContinuousOn f (Set.Icc 0 t₀) :=
          (hcontU.mono (fun (_ : ℝ) (hx : _ ∈ Set.Icc 0 t₀) => hx.1)).mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
        have hf_deriv : ∀ s ∈ Set.Ioo 0 t₀, 0 ≤ deriv f s := by
          intro s ⟨hs0, hslt⟩
          have hgs := hlt_good s ⟨le_of_lt hs0, hslt⟩
          have hdU := hU s (le_of_lt hs0)
          have hdE : HasDerivAt (fun x => Real.exp (-c * x)) (-c * Real.exp (-c * s)) s := by
            have := ((hasDerivAt_id s).const_mul (-c)).exp
            simpa [mul_comm] using this
          have hdf : HasDerivAt f ((deriv U s - c * U s) * Real.exp (-c * s)) s := by
            convert hdU.mul hdE using 1; ring
          rw [hdf.deriv]
          exact mul_nonneg (by linarith [(hstep s (le_of_lt hs0) hgs.1).1]) (le_of_lt (Real.exp_pos _))
        have hmono : f 0 ≤ f t₀ := by
          by_contra hlt_f
          push Not at hlt_f
          obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope f ht0 hf_cont
            (fun s hs => ((hU s (le_of_lt hs.1)).mul (((hasDerivAt_id s).const_mul (-c)).exp)).differentiableAt.differentiableWithinAt)
          have h1 := hf_deriv ξ hξ
          rw [hξ_eq] at h1
          have hneg : (f t₀ - f 0) / (t₀ - 0) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
          linarith
        simp only [f, mul_zero, Real.exp_zero, mul_one] at hmono
        have hmul := mul_le_mul_of_nonneg_right hmono (le_of_lt (Real.exp_pos (c * t₀)))
        have hid : U t₀ * Real.exp (-c * t₀) * Real.exp (c * t₀) = U t₀ := by
          rw [mul_assoc, ← Real.exp_add, show -c * t₀ + c * t₀ = 0 by ring, Real.exp_zero, mul_one]
        linarith
    have hUt₀_pos : 0 < U t₀ := lt_of_lt_of_le (mul_pos hinit_pos (Real.exp_pos _)) hU_exp_t₀
    -- Also `V(t₀) ≤ U(t₀)` by continuity on `[0, t₀]`!
    have hVt₀_le : V t₀ ≤ U t₀ := by
      rcases eq_or_lt_of_le ht₀_nn with ht0 | ht0
      · rw [← ht0]; exact hinit_cone
      · by_contra hgt
        push Not at hgt
        have hcontD : ContinuousWithinAt (fun s => V s - U s) (Set.Ici 0) t₀ :=
          (hcontV t₀ ht₀_nn).sub (hcontU t₀ ht₀_nn)
        have hev : ∀ᶠ s in nhdsWithin t₀ (Set.Ici 0), 0 < V s - U s :=
          hcontD.eventually (Ioi_mem_nhds (by linarith))
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
        let s' := max 0 (t₀ - δ / 2)
        have hs'_mem : s' ∈ Set.Ico 0 t₀ := ⟨le_max_left _ _, max_lt ht0 (by linarith)⟩
        have hs'_dist : dist s' t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [hs'_mem.2])]
          have : t₀ - δ / 2 ≤ s' := le_max_right _ _
          linarith
        have hpos_s' : 0 < V s' - U s' := hball ⟨hs'_dist, hs'_mem.1⟩
        linarith [(hlt_good s' hs'_mem).1]
    -- At `t₀`, `deriv (U - V) t₀ ≥ (c/2) * U(t₀) > 0`, so `V s ≤ U s` and `0 < U s` on `[t₀, t₀ + δ)`!
    have hD_pos : 0 < deriv U t₀ - deriv V t₀ := by
      have hs := hstep t₀ ht₀_nn hVt₀_le
      nlinarith
    have hdUV : HasDerivAt (fun s => U s - V s) (deriv U t₀ - deriv V t₀) t₀ :=
      (hU t₀ ht₀_nn).sub (hV t₀ ht₀_nn)
    -- Right neighborhood where `U s - V s ≥ U t₀ - V t₀ ≥ 0` and `U s > 0`!
    have hev_slope : ∀ᶠ s in nhdsWithin t₀ (Set.Ioi t₀), 0 < (U s - V s - (U t₀ - V t₀)) / (s - t₀) := by
      have hlim := hdUV.tendsto_slope_zero_right
      have hmem : Set.Ioi (0 : ℝ) ∈ nhds (deriv U t₀ - deriv V t₀) := Ioi_mem_nhds hD_pos
      have h1 := hlim.eventually hmem
      obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.mp h1
      refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, fun s ⟨hs_dist, hs_gt⟩ => ?_⟩
      have hdt : s - t₀ ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq] at hs_dist ⊢
        simpa [sub_zero] using hs_dist
      have hgt0 : s - t₀ ∈ Set.Ioi (0 : ℝ) := by
        rw [Set.mem_Ioi] at hs_gt ⊢; linarith
      have h3 := h2 ⟨hdt, hgt0⟩
      simpa [smul_eq_mul, inv_mul_eq_div, add_sub_cancel] using h3
    have hev_U : ∀ᶠ s in nhdsWithin t₀ (Set.Ici 0), 0 < U s :=
      (hcontU t₀ ht₀_nn).eventually (Ioi_mem_nhds hUt₀_pos)
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.mem_nhdsWithin_iff.mp hev_slope
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.mem_nhdsWithin_iff.mp hev_U
    let δ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁ hδ₂
    -- Therefore NO point of `E` lies in `[0, t₀ + δ)`, contradicting `t₀ = sInf E`!
    have hlb : ∀ s ∈ E, t₀ + δ ≤ s := by
      intro s ⟨hs0, hs_bad⟩
      by_contra hlt
      push Not at hlt
      rcases lt_trichotomy s t₀ with hlt0 | rfl | hgt0
      · exact hs_bad (hlt_good s ⟨hs0, hlt0⟩)
      · exact hs_bad ⟨hVt₀_le, hUt₀_pos⟩
      · have hd1 : dist s t₀ < δ₁ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt0)]
          exact lt_of_lt_of_le (by linarith) (min_le_left _ _)
        have hd2 : dist s t₀ < δ₂ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt0)]
          exact lt_of_lt_of_le (by linarith) (min_le_right _ _)
        have hpos_sl : 0 < (U s - V s - (U t₀ - V t₀)) / (s - t₀) := h1 ⟨hd1, hgt0⟩
        have hpos_U : 0 < U s := h2 ⟨hd2, hs0⟩
        have hdiff_pos : 0 < U s - V s - (U t₀ - V t₀) := by
          have := mul_pos hpos_sl (sub_pos.mpr hgt0)
          rwa [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hgt0))] at this
        exact hs_bad ⟨by linarith, hpos_U⟩
    have hle_inf : t₀ + δ ≤ t₀ := le_csInf hE_ne hlb
    linarith
  -- Now apply the exact same monotonicity of `U(s) * exp(-c * s)` on `[0, t]`!
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · let f : ℝ → ℝ := fun s => U s * Real.exp (-c * s)
    have hcontU_t : ContinuousOn U (Set.Icc 0 t) :=
      fun s hs => (hU s hs.1).continuousAt.continuousWithinAt
    have hf_cont : ContinuousOn f (Set.Icc 0 t) :=
      hcontU_t.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hf_deriv : ∀ s ∈ Set.Ioo 0 t, 0 ≤ deriv f s := by
      intro s ⟨hs0, _⟩
      have hgs := hcone_all s (le_of_lt hs0)
      have hdU := hU s (le_of_lt hs0)
      have hdE : HasDerivAt (fun x => Real.exp (-c * x)) (-c * Real.exp (-c * s)) s := by
        have := ((hasDerivAt_id s).const_mul (-c)).exp
        simpa [mul_comm] using this
      have hdf : HasDerivAt f ((deriv U s - c * U s) * Real.exp (-c * s)) s := by
        convert hdU.mul hdE using 1; ring
      rw [hdf.deriv]
      exact mul_nonneg (by linarith [(hstep s (le_of_lt hs0) hgs.1).1]) (le_of_lt (Real.exp_pos _))
    have hmono : f 0 ≤ f t := by
      by_contra hlt_f
      push Not at hlt_f
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope f ht_pos hf_cont
        (fun s hs => ((hU s (le_of_lt hs.1)).mul (((hasDerivAt_id s).const_mul (-c)).exp)).differentiableAt.differentiableWithinAt)
      have h1 := hf_deriv ξ hξ
      rw [hξ_eq] at h1
      have hneg : (f t - f 0) / (t - 0) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
      linarith
    simp only [f, mul_zero, Real.exp_zero, mul_one] at hmono
    have hmul := mul_le_mul_of_nonneg_right hmono (le_of_lt (Real.exp_pos (c * t)))
    have hid : U t * Real.exp (-c * t) * Real.exp (c * t) = U t := by
      rw [mul_assoc, ← Real.exp_add, show -c * t + c * t = 0 by ring, Real.exp_zero, mul_one]
    linarith

/-! ### Part 5: Finiteness of Square States Modulo Rotation & Dynamical Global Synchronization Assembly -/

/-- Canonical signature `z(θ) : Fin n → ℂ` of a phase vector modulo common rotation and `2π`:
`z(θ) a = exp(i (θ a - θ 0))`. Two configurations represent the same point on the rotation
quotient torus `T^{n-1}` iff they have identical `phaseSignature`. -/
noncomputable def phaseSignature {n : ℕ} (hn : 1 ≤ n) (θ : Fin n → ℝ) (a : Fin n) : ℂ :=
  Complex.exp (Complex.I * ((θ a - θ ⟨0, by omega⟩ : ℝ) : ℂ))

/-- Every configuration with `D4 = 0` has `phaseSignature` taking values in the 4-element set
`{1, i, -1, -i}`, so the set of distinct square states modulo common rotation and `2π` is finite
(cardinality at most `4^(n - 1)`). -/
theorem square_state_signatures_finite {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Set.Finite { s : Fin n → ℂ | ∃ θ : Fin n → ℝ,
      (graphMacrostate hn G θ).D4 = 0 ∧ s = phaseSignature hn θ } := by
  let cornerVal : Fin 4 → ℂ := fun r => match r with
    | 0 => 1 | 1 => Complex.I | 2 => -1 | 3 => -Complex.I
  have hsub : { s : Fin n → ℂ | ∃ θ : Fin n → ℝ, (graphMacrostate hn G θ).D4 = 0 ∧ s = phaseSignature hn θ } ⊆
      Set.range (fun (g : Fin n → Fin 4) => fun a => cornerVal (g a)) := by
    rintro s ⟨θ, hD4, rfl⟩
    have hnorm4 : ‖(graphMacrostate hn G θ).rho 4‖ = 1 := by
      unfold Macrostate.D4 at hD4
      have h0 : 0 ≤ ‖(graphMacrostate hn G θ).rho 4‖ := norm_nonneg _
      nlinarith
    have heq4 : ∀ a b : Fin n,
        Complex.exp (Complex.I * (4 * θ a)) = Complex.exp (Complex.I * (4 * θ b)) := by
      have h := SquareStates.eq_of_norm_weighted_sum_unit
        (x := (graphMacrostate hn G θ).x)
        (z := fun a => Complex.exp (Complex.I * ((4 : ℝ) * θ a)))
        (graphMacrostate hn G θ).hx_pos
        (graphMacrostate hn G θ).hx_sum
        (fun a => by
          have h1 : Complex.I * ((4 : ℝ) * (θ a : ℂ)) = (((4 : ℝ) * θ a : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [h1, Complex.norm_exp_ofReal_mul_I])
        (by simpa [Macrostate.rho, graphMacrostate] using hnorm4)
      intro a b; exact h a b
    have hz_cases : ∀ a : Fin n, phaseSignature hn θ a = 1 ∨ phaseSignature hn θ a = Complex.I ∨
        phaseSignature hn θ a = -1 ∨ phaseSignature hn θ a = -Complex.I := by
      intro a
      have hz4 : (phaseSignature hn θ a) ^ 4 = 1 := by
        simp only [phaseSignature, ← Complex.exp_nat_mul]
        have hmul : (4 : ℕ) * (Complex.I * ((θ a - θ ⟨0, by omega⟩ : ℝ) : ℂ)) =
            Complex.I * (4 * θ a) - Complex.I * (4 * θ ⟨0, by omega⟩) := by push_cast; ring
        rw [hmul, Complex.exp_sub, heq4 a ⟨0, by omega⟩, div_self (Complex.exp_ne_zero _)]
      have hfac : (phaseSignature hn θ a - 1) * (phaseSignature hn θ a - Complex.I) *
          (phaseSignature hn θ a + 1) * (phaseSignature hn θ a + Complex.I) = 0 := by
        have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        have hexp : (phaseSignature hn θ a - 1) * (phaseSignature hn θ a - Complex.I) *
            (phaseSignature hn θ a + 1) * (phaseSignature hn θ a + Complex.I) =
            (phaseSignature hn θ a) ^ 4 - 1 - ((phaseSignature hn θ a) ^ 2 - 1) * (Complex.I ^ 2 + 1) := by ring
        rw [hexp, hz4, hI]; ring
      rcases mul_eq_zero.mp hfac with h123 | h4
      · rcases mul_eq_zero.mp h123 with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
        · exact Or.inr (Or.inr (Or.inl (by linear_combination h3)))
      · exact Or.inr (Or.inr (Or.inr (by linear_combination h4)))
    classical
    refine ⟨fun a => if phaseSignature hn θ a = 1 then 0 else if phaseSignature hn θ a = Complex.I then 1
      else if phaseSignature hn θ a = -1 then 2 else 3, ?_⟩
    funext a
    rcases hz_cases a with h0 | h1 | h2 | h3
    · simp [cornerVal, h0]
    · have hne0 : Complex.I ≠ 1 := by intro h; have := congr_arg Complex.im h; simp at this
      simp [cornerVal, h1, hne0]
    · have hne0 : (-1 : ℂ) ≠ 1 := by norm_num
      have hne1 : (-1 : ℂ) ≠ Complex.I := by intro h; have := congr_arg Complex.im h; simp at this
      simp [cornerVal, h2, hne0, hne1]
    · have hne0 : (-Complex.I) ≠ 1 := by intro h; have := congr_arg Complex.im h; simp at this
      have hne1 : (-Complex.I) ≠ Complex.I := by intro h; have := congr_arg Complex.im h; simp at this; linarith
      have hne2 : (-Complex.I) ≠ -1 := by intro h; have := congr_arg Complex.im h; simp at this
      simp [cornerVal, h3, hne0, hne1, hne2]
  exact (Set.finite_range _).subset hsub

/-- Synchronized phase vector predicate: all oscillators share the same phase modulo `2π`. -/
def IsSynchronized {n : ℕ} (θ : Fin n → ℝ) : Prop :=
  ∀ a b : Fin n, Real.cos (θ a - θ b) = 1

/-- Conditional measure-theoretic assembly lemma for an abstract flow `φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)`.
Assuming:
1. `hLojasiewicz`: every trajectory of `φ` converges to some equilibrium `θ_lim` (Łojasiewicz 1963);
2. `hStrictSaddleNull`: the union of basins of strict saddles has Lebesgue measure zero (Panageas–Piliouras 2017);
3. `hFlatSquareClassNull`: every unsynchronized flat square-state rotation class (supplied with our
   unconditionally Lean-verified uniform spectral gap `5n(u - 7/10) > 0`, exact rigid energy
   `4 m sin x_0 sin x_1 sin x_2`, and positive-definite mass matrix `M`) attracts a Lebesgue-null set
   (this is the conclusion of O'Keeffe, arXiv:2612.02130, Sections III–V, Proposition 2, and Appendixes C–E);
together with our unconditionally Lean-verified flat-equilibrium exclusion `hflat_D4` (proved at `u = 707/1000`
by `flat_eq_D4_zero_707`) and finiteness of square-state signatures (`square_state_signatures_finite`),
the set of initial conditions not converging to synchronization has Lebesgue measure zero.

Note on scope: `φ` is left as an abstract flow parameter (the Kuramoto ODE is not constructed in Lean),
and the standalone verified lemmas `ellipsoid_crit_finite_14`, `cone_excluded_set_measure_zero`, and
`ode_cone_invariance_escape` in Parts 3–4 are not wired to prove `hFlatSquareClassNull` inside Lean. -/
theorem kuramoto_almost_global_sync_assembly {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u : ℝ} (hu : (7 / 10 : ℝ) < u)
    (hdeg : ∀ v : Fin n, u * n ≤ (G.degree v : ℝ) + 1)
    (hflat_D4 : ∀ θ : Fin n → ℝ, IsFlatEquilibrium G θ → (graphMacrostate hn G θ).D4 = 0)
    (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (hLojasiewicz : ∀ θ₀ : Fin n → ℝ, ∃ θ_lim : Fin n → ℝ,
      IsEquilibrium G θ_lim ∧ Filter.Tendsto (fun t => φ t θ₀) Filter.atTop (nhds θ_lim))
    (hStrictSaddleNull : volume { θ₀ : Fin n → ℝ | ∃ θ_lim : Fin n → ℝ,
      IsStrictSaddle G θ_lim ∧ Filter.Tendsto (fun t => φ t θ₀) Filter.atTop (nhds θ_lim) } = 0)
    (hFlatSquareClassNull : ∀ s : Fin n → ℂ,
      (∃ θ_sq : Fin n → ℝ, IsFlatEquilibrium G θ_sq ∧ (graphMacrostate hn G θ_sq).D4 = 0 ∧
        ¬IsSynchronized θ_sq ∧ phaseSignature hn θ_sq = s ∧
        ∃ (g : Fin n → Fin 4) (m_adj : ℕ), 0 < m_adj ∧
          (∀ v : Fin n → ℝ, (∀ r : Fin 4, ∑ a ∈ Finset.univ.filter (fun a => g a = r), v a = 0) →
            5 * (n : ℝ) * (u - 7 / 10) * ∑ a : Fin n, (v a) ^ 2 ≤ kuramotoHessianQuad G θ_sq v) ∧
          (∀ x : Fin 3 → ℝ, kuramotoEnergy G (fun a => θ_sq a + rigidCentered g x a) - kuramotoEnergy G θ_sq =
            4 * (m_adj : ℝ) * Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2)) ∧
          (∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < ∑ a : Fin n, (rigidCentered g x a) ^ 2)) →
      volume { θ₀ : Fin n → ℝ | ∃ θ_lim : Fin n → ℝ,
        phaseSignature hn θ_lim = s ∧ Filter.Tendsto (fun t => φ t θ₀) Filter.atTop (nhds θ_lim) } = 0) :
    volume { θ₀ : Fin n → ℝ | ¬∃ θ_lim : Fin n → ℝ,
      IsSynchronized θ_lim ∧ Filter.Tendsto (fun t => φ t θ₀) Filter.atTop (nhds θ_lim) } = 0 := by
  let S_bad := { θ₀ : Fin n → ℝ | ¬∃ θ_lim : Fin n → ℝ,
    IsSynchronized θ_lim ∧ Filter.Tendsto (fun t => φ t θ₀) Filter.atTop (nhds θ_lim) }
  let S_saddle := { θ₀ : Fin n → ℝ | ∃ θ_lim : Fin n → ℝ,
    IsStrictSaddle G θ_lim ∧ Filter.Tendsto (fun t => φ t θ₀) Filter.atTop (nhds θ_lim) }
  let SqSigs := { s : Fin n → ℂ | ∃ θ : Fin n → ℝ,
    IsFlatEquilibrium G θ ∧ (graphMacrostate hn G θ).D4 = 0 ∧ ¬IsSynchronized θ ∧ phaseSignature hn θ = s }
  have hSq_fin : SqSigs.Finite :=
    (square_state_signatures_finite hn G).subset fun s ⟨θ, _, hD4, _, hs⟩ => ⟨θ, hD4, hs.symm⟩
  let S_sq := ⋃ s ∈ SqSigs, { θ₀ : Fin n → ℝ | ∃ θ_lim : Fin n → ℝ,
    phaseSignature hn θ_lim = s ∧ Filter.Tendsto (fun t => φ t θ₀) Filter.atTop (nhds θ_lim) }
  have hsub : S_bad ⊆ S_saddle ∪ S_sq := by
    intro θ₀ hbad
    obtain ⟨θ_lim, heq_lim, htend⟩ := hLojasiewicz θ₀
    have hunsync : ¬IsSynchronized θ_lim := fun hsync => hbad ⟨θ_lim, hsync, htend⟩
    rcases eq_flat_or_strict_saddle G heq_lim with hflat | hsaddle
    · right
      have hD4 : (graphMacrostate hn G θ_lim).D4 = 0 := hflat_D4 θ_lim hflat
      exact Set.mem_biUnion ⟨θ_lim, hflat, hD4, hunsync, rfl⟩ ⟨θ_lim, rfl, htend⟩
    · left
      exact ⟨θ_lim, hsaddle, htend⟩
  have hS_sq_null : volume S_sq = 0 := by
    have : Countable SqSigs := hSq_fin.countable
    rw [show S_sq = ⋃ (s : SqSigs), { θ₀ : Fin n → ℝ | ∃ θ_lim : Fin n → ℝ,
        phaseSignature hn θ_lim = s.1 ∧ Filter.Tendsto (fun t => φ t θ₀) Filter.atTop (nhds θ_lim) } by
      ext x; simp [S_sq]]
    refine measure_iUnion_null fun ⟨s, θ_sq, hflat, hD4, hunsync, hs⟩ => ?_
    have hne : ∃ a b : Fin n, Real.cos (θ_sq a - θ_sq b) ≠ 1 := by
      unfold IsSynchronized at hunsync; push Not at hunsync; exact hunsync
    obtain ⟨g, m_adj, hm_pos, _, _, _, _, _, hgap, hprod, hmass⟩ :=
      flat_square_state_structure_and_gap hn G hu hdeg hflat hD4 hne
    exact hFlatSquareClassNull s ⟨θ_sq, hflat, hD4, hunsync, hs, g, m_adj, hm_pos, hgap, hprod, hmass⟩
  have hunion_null : volume (S_saddle ∪ S_sq) = 0 := by
    rw [measure_union_null_iff]; exact ⟨hStrictSaddleNull, hS_sq_null⟩
  exact measure_mono_null hsub hunion_null

end KuramotoSync.GlobalDynamics
