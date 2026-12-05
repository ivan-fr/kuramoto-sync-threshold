import KuramotoSync.Macrostate
import KuramotoSync.SquareStates
import KuramotoSync.FarCover
import KuramotoSync.NearCover
import KuramotoSync.LowerBound
import KuramotoSync.GlobalDynamics
import KuramotoSync.KuramotoODE
import KuramotoSync.StrictSaddleNull
import KuramotoSync.ProductCubicSaddle
import KuramotoSync.CenterShadowing

/-!
# Main Theorems: Global Synchronization of Dense Kuramoto Networks at `μ = 713 / 1000`

Combines:
- `Macrostate.graph_local_min_to_macrostate` (graph local minimum → linearly stable macrostate)
- `FarCover.far_region_impossible_713` (55 exact Farkas certificates covering `D_4 ∈ [23/2000000, 1]`)
- `NearCover.near_region_impossible_713` (2-case Pythagorean Rhombus covering `D_4 ∈ (0, 23/2000000]`)
- `SquareStates.square_states_sync` (`D_4 = 0` implies global synchronization)
- `LowerBound.s7_threshold_enclosure` (companion algebraic enclosure of the `S_7` threshold `μ_0`)
-/

namespace KuramotoSync

/-- Every linearly stable macrostate with minimum degree density `μ = 713 / 1000` satisfies `D_4 = 0`. -/
theorem macrostate_sync_713 {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((713 : ℝ) / 1000) T) :
    T.D4 = 0 := by
  have hD4_nn : 0 ≤ T.D4 := T.D4_nonneg
  rcases eq_or_lt_of_le hD4_nn with hzero | hpos
  · exact hzero.symm
  · rcases le_or_gt T.D4 ((23 : ℝ) / 2000000) with hnear | hfar
    · exact False.elim (NearCover.near_region_impossible_713 T hLS hpos hnear)
    · exact False.elim (FarCover.far_region_impossible_713 T hLS (le_of_lt hfar))

/-- Sharp-degree form: every local minimum of the homogeneous Kuramoto energy on a finite graph `G`
on `n ≥ 1` vertices with `deg(v) + 1 ≥ (713 / 1000) * n` for every vertex `v` is globally synchronized
(`cos(θ_a - θ_b) = 1` for all `a, b`). -/
theorem kuramoto_global_sync_713_plus_one {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, ((713 : ℝ) / 1000) * (n : ℝ) ≤ (G.degree v : ℝ) + 1)
    {θ : Fin n → ℝ} (hmin : IsLocalMinKuramoto G θ) :
    ∀ a b : Fin n, Real.cos (θ a - θ b) = 1 := by
  have hLS := graph_local_min_to_macrostate hn G hdeg hmin
  have hD4 : (graphMacrostate hn G θ).D4 = 0 := macrostate_sync_713 _ hLS
  exact SquareStates.square_states_sync hn G (by norm_num) hdeg hmin hD4

/-- Standard-convention main theorem (`μ_c ≤ 713 / 1000 = 0.713`):
every finite simple graph `G` on `n ≥ 1` vertices with minimum degree `δ(G) ≥ (713 / 1000) * (n - 1)`
is globally synchronizing: every local minimum `θ` of the homogeneous Kuramoto energy satisfies
`cos(θ_a - θ_b) = 1` for all vertices `a, b`. -/
theorem kuramoto_global_sync_713 {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, ((713 : ℝ) / 1000) * ((n : ℝ) - 1) ≤ (G.degree v : ℝ))
    {θ : Fin n → ℝ} (hmin : IsLocalMinKuramoto G θ) :
    ∀ a b : Fin n, Real.cos (θ a - θ b) = 1 := by
  refine kuramoto_global_sync_713_plus_one hn G (fun v => ?_) hmin
  have hv := hdeg v
  linarith

/-- Re-export of the companion exact enclosure of the `S_7` non-synchronizing threshold `μ_0`. -/
theorem s7_threshold_enclosure_713 :
    ∃ q w : ℝ,
      (650569166 : ℝ) / 10 ^ 9 < q ∧ q < (650569167 : ℝ) / 10 ^ 9 ∧
      0 < w ∧
      w ^ 2 * (q + 1) ^ 2 = q ^ 2 + 6 * q + 1 ∧
      4 * (1 - q ^ 2) * w - 2 * q ^ 2 * w ^ 2 - (3 * q - 1) * (q + 1) = 0 ∧
      (692907706 : ℝ) / 10 ^ 9 < LowerBound.muOfQ q ∧
      LowerBound.muOfQ q < (692907707 : ℝ) / 10 ^ 9 :=
  LowerBound.s7_threshold_enclosure

/-! ### Dynamical Global Synchronization Machinery (`μ_g ≤ 713 / 1000`) -/

/-- Sharp-degree flat-equilibrium classification: every flat equilibrium (`∇E = 0` and PSD Hessian,
without assuming local minimality) at `(G.degree v + 1) ≥ (713 / 1000) * n` has `D_4 = 0`. -/
theorem flat_eq_D4_zero_713_plus_one {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, ((713 : ℝ) / 1000) * (n : ℝ) ≤ (G.degree v : ℝ) + 1)
    {θ : Fin n → ℝ} (hflat : GlobalDynamics.IsFlatEquilibrium G θ) :
    (graphMacrostate hn G θ).D4 = 0 :=
  macrostate_sync_713 _ (GlobalDynamics.graph_flat_eq_to_macrostate hn G hdeg hflat)

/-- Standard-convention flat-equilibrium classification: every flat equilibrium at
`δ(G) ≥ (713 / 1000) * (n - 1)` is a square state (`D_4 = 0`). -/
theorem flat_eq_D4_zero_713 {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, ((713 : ℝ) / 1000) * ((n : ℝ) - 1) ≤ (G.degree v : ℝ))
    {θ : Fin n → ℝ} (hflat : GlobalDynamics.IsFlatEquilibrium G θ) :
    (graphMacrostate hn G θ).D4 = 0 := by
  refine flat_eq_D4_zero_713_plus_one hn G (fun v => ?_) hflat
  have hv := hdeg v
  linarith

/-- Every equilibrium with `D_4 > 0` at `δ(G) ≥ (713 / 1000) * (n - 1)` is an ordinary strict
saddle (possessing a strict negative-curvature direction of the Kuramoto Hessian). -/
theorem equilibrium_D4_pos_is_strict_saddle_713 {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, ((713 : ℝ) / 1000) * ((n : ℝ) - 1) ≤ (G.degree v : ℝ))
    {θ : Fin n → ℝ} (heq : GlobalDynamics.IsEquilibrium G θ)
    (hD4_pos : 0 < (graphMacrostate hn G θ).D4) :
    GlobalDynamics.IsStrictSaddle G θ := by
  rcases GlobalDynamics.eq_flat_or_strict_saddle G heq with hflat | hsaddle
  · exfalso
    have h0 := flat_eq_D4_zero_713 hn G hdeg hflat
    linarith
  · exact hsaddle

/-- Unsynchronized flat square-state normal-form data at `δ(G) ≥ (713 / 1000) * (n - 1)`:
zero opposite edges, equal positive adjacent edge counts `m_adj > 0`, group sizes in
`[0.213 n, 0.287 n]`, internal diameter `≤ 2`, exact 4D kernel with uniform transverse
spectral gap `≥ (13 / 200) * n = 0.065 n`, exact rigid energy `4 m_adj sin x_0 sin x_1 sin x_2`,
and positive-definite `3 × 3` mass matrix `M = J^T J`. -/
theorem unsync_flat_eq_square_dynamics_713 {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, ((713 : ℝ) / 1000) * ((n : ℝ) - 1) ≤ (G.degree v : ℝ))
    {θ : Fin n → ℝ} (hflat : GlobalDynamics.IsFlatEquilibrium G θ)
    (hunsync : ∃ a b : Fin n, Real.cos (θ a - θ b) ≠ 1) :
    ∃ (g : Fin n → Fin 4) (m_adj : ℕ),
      0 < m_adj ∧
      (∀ a b : Fin n, G.Adj a b →
        ¬((g a = 0 ∧ g b = 2) ∨ (g a = 2 ∧ g b = 0) ∨ (g a = 1 ∧ g b = 3) ∨ (g a = 3 ∧ g b = 1))) ∧
      (∀ r : Fin 4, GlobalDynamics.adjEdgeCount G g r (r + 1) = m_adj) ∧
      (∀ r : Fin 4,
        ((213 : ℝ) / 1000) * (n : ℝ) ≤ ((Finset.univ.filter (fun a => g a = r)).card : ℝ) ∧
        ((Finset.univ.filter (fun a => g a = r)).card : ℝ) ≤ ((287 : ℝ) / 1000) * (n : ℝ)) ∧
      (∀ r : Fin 4, ∀ a b : Fin n, g a = r → g b = r →
        a = b ∨ G.Adj a b ∨ ∃ c : Fin n, g c = r ∧ G.Adj a c ∧ G.Adj c b) ∧
      (∀ v : Fin n → ℝ, (∀ a b : Fin n, g a = g b → v a = v b) →
        GlobalDynamics.kuramotoHessianQuad G θ v = 0) ∧
      (∀ v : Fin n → ℝ, (∀ r : Fin 4, ∑ a ∈ Finset.univ.filter (fun a => g a = r), v a = 0) →
        ((13 : ℝ) / 200) * (n : ℝ) * ∑ a : Fin n, (v a) ^ 2 ≤
          GlobalDynamics.kuramotoHessianQuad G θ v) ∧
      (∀ x : Fin 3 → ℝ,
        kuramotoEnergy G (fun a => θ a + GlobalDynamics.rigidCentered g x a) - kuramotoEnergy G θ =
        4 * (m_adj : ℝ) * Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2)) ∧
      (∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < ∑ a : Fin n, (GlobalDynamics.rigidCentered g x a) ^ 2) := by
  have hdeg' : ∀ v : Fin n, ((713 : ℝ) / 1000) * (n : ℝ) ≤ (G.degree v : ℝ) + 1 := fun v => by
    have hv := hdeg v; linarith
  have hD4 : (graphMacrostate hn G θ).D4 = 0 := flat_eq_D4_zero_713_plus_one hn G hdeg' hflat
  obtain ⟨g, m_adj, hm_pos, hno_opp, hadj_all, hsizes, hdiam2, hker, hgap, hprod, hmass⟩ :=
    GlobalDynamics.flat_square_state_structure_and_gap hn G (by norm_num) hdeg' hflat hD4 hunsync
  refine ⟨g, m_adj, hm_pos, hno_opp, hadj_all, ?_, hdiam2, hker, ?_, hprod, hmass⟩
  · intro r
    obtain ⟨hlo, hhi⟩ := hsizes r
    exact ⟨by linarith, by linarith⟩
  · intro v hzm
    have hg := hgap v hzm
    have hcoeff : ((13 : ℝ) / 200) * (n : ℝ) = 5 * (n : ℝ) * (((713 : ℝ) / 1000) - 7 / 10) := by ring
    rw [hcoeff]
    exact hg

/-- End-to-end dynamical almost-global synchronization at `μ = 713 / 1000` on the **actual global
Kuramoto gradient flow** `KuramotoODE.kuramotoFlow G`:
wires together inside Lean 4.36.0:
1. Our unconditionally Lean-verified flat-equilibrium exclusion `flat_eq_D4_zero_713_plus_one`
   and square-state structure/gap/rigid-energy normal form `unsync_flat_eq_square_dynamics_713`
   (`λ_⊥ ≥ (13 / 200) * n = 0.065 n > 0`, exact rigid energy `4 m_adj sin x_0 sin x_1 sin x_2`,
   positive-definite mass matrix `M`, finiteness `≤ 4^(n-1)`);
2. Our unconditionally Lean-verified `StrictSaddleNull.strict_saddle_basin_measure_zero G`
   (eliminating Panageas–Piliouras);
3. Our Lean-verified `CenterShadowing.reduced_center_field_blowUp` (O'Keeffe Appendix C),
   `ProductCubicSaddle.product_cubic_saddle_null_basin` (complete 5-step formal proof of
   O'Keeffe Proposition 2 / Appendix D for all 14 critical directions on any ellipsoid), and
   `CenterShadowing.flat_square_class_basin_null` (O'Keeffe Appendix E shadowing pullback).

The ONLY two external hypotheses are classical **Łojasiewicz (1963)** (convergence of every
trajectory of `KuramotoODE.kuramotoFlow G` to some equilibrium) and classical **Fenichel (1971)**
(existence of a local invariant center manifold and `C¹` strong-stable fibration at any
unsynchronized flat square equilibrium possessing the verified 4D kernel and uniform
`0.065 n > 0` transverse spectral gap). Zero unrefereed preprint hypotheses are assumed. -/
theorem kuramoto_almost_global_sync_713 {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, ((713 : ℝ) / 1000) * ((n : ℝ) - 1) ≤ (G.degree v : ℝ))
    (hLojasiewicz : ∀ θ₀ : Fin n → ℝ, ∃ θ_lim : Fin n → ℝ,
      GlobalDynamics.IsEquilibrium G θ_lim ∧
      Filter.Tendsto (fun t => KuramotoODE.kuramotoFlow G t θ₀) Filter.atTop (nhds θ_lim))
    (hFenichel : ∀ (θ_star : Fin n → ℝ),
      GlobalDynamics.IsFlatEquilibrium G θ_star →
      ¬GlobalDynamics.IsSynchronized θ_star →
      ∀ (g : Fin n → Fin 4) (m_adj : ℕ)
        (hW : GlobalDynamics.IsSymmPosDef3 (CenterShadowing.squareEllipsoidMat g m_adj)),
        0 < m_adj →
        (∀ v : Fin n → ℝ, (∀ a b : Fin n, g a = g b → v a = v b) →
          GlobalDynamics.kuramotoHessianQuad G θ_star v = 0) →
        (∀ v : Fin n → ℝ, (∀ r : Fin 4, ∑ a ∈ Finset.univ.filter (fun a => g a = r), v a = 0) →
          ((13 : ℝ) / 200) * (n : ℝ) * ∑ a : Fin n, (v a) ^ 2 ≤
            GlobalDynamics.kuramotoHessianQuad G θ_star v) →
        Nonempty (CenterShadowing.FenichelCenterManifoldData G g m_adj θ_star hW)) :
    MeasureTheory.volume { θ₀ : Fin n → ℝ | ¬∃ θ_lim : Fin n → ℝ,
      GlobalDynamics.IsSynchronized θ_lim ∧
      Filter.Tendsto (fun t => KuramotoODE.kuramotoFlow G t θ₀) Filter.atTop (nhds θ_lim) } = 0 := by
  have hdeg' : ∀ v : Fin n, ((713 : ℝ) / 1000) * (n : ℝ) ≤ (G.degree v : ℝ) + 1 := fun v => by
    have hv := hdeg v; linarith
  refine CenterShadowing.kuramoto_almost_global_sync_of_flat_D4_zero hn G (by norm_num) hdeg'
    (fun θ hflat => flat_eq_D4_zero_713_plus_one hn G hdeg' hflat)
    hLojasiewicz ?_
  intro θ_star hflat hunsync g m_adj hW hm_pos hker hgap
  refine hFenichel θ_star hflat hunsync g m_adj hW hm_pos hker fun v hzm => ?_
  have hg := hgap v hzm
  have hcoeff : ((13 : ℝ) / 200) * (n : ℝ) = 5 * (n : ℝ) * (((713 : ℝ) / 1000) - 7 / 10) := by ring
  rw [hcoeff]
  exact hg

end KuramotoSync
