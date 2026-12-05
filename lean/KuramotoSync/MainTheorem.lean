import KuramotoSync.Macrostate
import KuramotoSync.SquareStates
import KuramotoSync.FarCover
import KuramotoSync.NearCover
import KuramotoSync.LowerBound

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

end KuramotoSync
