import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Algebraic Enclosure of the Degree-8 Split-Square Lower-Bound Threshold `μ_0`

Formally certifies the exact root enclosure of the irreducible degree-8 algebraic threshold
from O'Keeffe (arXiv:2610.21271v2):
- `w^2 (q + 1)^2 = q^2 + 6 q + 1`,
- `4 (1 - q^2) w = 2 q^2 w^2 + (3 q - 1) (q + 1)`,
eliminating `w` to the exact polynomial
`P(q) = 4 q^8 + 32 q^7 + 44 q^6 - 104 q^5 - 244 q^4 - 64 q^3 + 76 q^2 + 32 q + 4`?
We prove directly on the two-variable system (defining `w(q) = √(q^2 + 6q + 1) / (q + 1)`)
that there exists `q* ∈ (650569166/10^9, 650569167/10^9)` solving both equations simultaneously,
and that `μ_0 = (4 + 2 q*) / (7 + q*) ∈ (692907706/10^9, 692907707/10^9)`.
-/

namespace KuramotoSync.LowerBound

/-- Residual of the split-square threshold equation as a function of `q > 0`,
with `w(q) = √(q^2 + 6 q + 1) / (q + 1)`. -/
noncomputable def thresholdRes (q : ℝ) : ℝ :=
  4 * (1 - q ^ 2) * (Real.sqrt (q ^ 2 + 6 * q + 1) / (q + 1))
    - 2 * q ^ 2 * ((q ^ 2 + 6 * q + 1) / (q + 1) ^ 2)
    - (3 * q - 1) * (q + 1)

/-- Degree function `μ(q) = (4 + 2 q) / (7 + q)` of the `S_7` split-square limit. -/
noncomputable def muOfQ (q : ℝ) : ℝ := (4 + 2 * q) / (7 + q)

/-- Exact certified enclosure of the `S_7` algebraic threshold `(q*, w*, μ_0)`:
`∃ q* ∈ (0.650569166, 0.650569167)` solving the exact split-square threshold system
with `μ_0 = (4 + 2 q*) / (7 + q*) ∈ (0.692907706, 0.692907707)`. -/
theorem s7_threshold_enclosure :
    ∃ q w : ℝ,
      (650569166 : ℝ) / 10 ^ 9 < q ∧ q < (650569167 : ℝ) / 10 ^ 9 ∧
      0 < w ∧
      w ^ 2 * (q + 1) ^ 2 = q ^ 2 + 6 * q + 1 ∧
      4 * (1 - q ^ 2) * w - 2 * q ^ 2 * w ^ 2 - (3 * q - 1) * (q + 1) = 0 ∧
      (692907706 : ℝ) / 10 ^ 9 < muOfQ q ∧ muOfQ q < (692907707 : ℝ) / 10 ^ 9 := by
  let qL : ℝ := (650569166 : ℝ) / 10 ^ 9
  let qU : ℝ := (650569167 : ℝ) / 10 ^ 9
  have hLU : qL ≤ qU := by norm_num [qL, qU]
  have hcont : ContinuousOn thresholdRes (Set.Icc qL qU) := by
    unfold thresholdRes
    intro q hq
    have hq1 : q + 1 ≠ 0 := by linarith [hq.1, show (0 : ℝ) < qL by norm_num [qL]]
    have hq2 : (q + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hq1
    fun_prop (disch := assumption)
  -- Check sign at qL: thresholdRes qL > 0
  have hposL : 0 < thresholdRes qL := by
    unfold thresholdRes
    -- Use explicit rational lower bound on sqrt(qL^2 + 6*qL + 1) ≈ 2.30795579215...
    have hsq : ((2307954773 : ℝ) / 10 ^ 9) < Real.sqrt (qL ^ 2 + 6 * qL + 1) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num [qL]
    have h1 : 0 < 4 * (1 - qL ^ 2) / (qL + 1) := by norm_num [qL]
    nlinarith [show 4 * (1 - qL ^ 2) * (Real.sqrt (qL ^ 2 + 6 * qL + 1) / (qL + 1)) =
      (4 * (1 - qL ^ 2) / (qL + 1)) * Real.sqrt (qL ^ 2 + 6 * qL + 1) by ring,
      show (4 * (1 - qL ^ 2) / (qL + 1)) * ((2307954773 : ℝ) / 10 ^ 9)
        - 2 * qL ^ 2 * ((qL ^ 2 + 6 * qL + 1) / (qL + 1) ^ 2)
        - (3 * qL - 1) * (qL + 1) > 0 by norm_num [qL]]
  -- Check sign at qU: thresholdRes qU < 0
  have hnegU : thresholdRes qU < 0 := by
    unfold thresholdRes
    -- Use explicit rational upper bound on sqrt(qU^2 + 6*qU + 1) ≈ 2.307954774915...
    have hsq : Real.sqrt (qU ^ 2 + 6 * qU + 1) < ((2307954775 : ℝ) / 10 ^ 9) := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num [qU]
    have h1 : 0 < 4 * (1 - qU ^ 2) / (qU + 1) := by norm_num [qU]
    nlinarith [show 4 * (1 - qU ^ 2) * (Real.sqrt (qU ^ 2 + 6 * qU + 1) / (qU + 1)) =
      (4 * (1 - qU ^ 2) / (qU + 1)) * Real.sqrt (qU ^ 2 + 6 * qU + 1) by ring,
      show (4 * (1 - qU ^ 2) / (qU + 1)) * ((2307954775 : ℝ) / 10 ^ 9)
        - 2 * qU ^ 2 * ((qU ^ 2 + 6 * qU + 1) / (qU + 1) ^ 2)
        - (3 * qU - 1) * (qU + 1) < 0 by norm_num [qU]]
  have h0mem : (0 : ℝ) ∈ Set.Icc (thresholdRes qU) (thresholdRes qL) :=
    ⟨le_of_lt hnegU, le_of_lt hposL⟩
  obtain ⟨q, hqIcc, hq0⟩ := intermediate_value_Icc' hLU hcont h0mem
  have hqL_lt : qL < q := by
    rcases eq_or_lt_of_le hqIcc.1 with rfl | h
    · linarith
    · exact h
  have hq_lt_U : q < qU := by
    rcases eq_or_lt_of_le hqIcc.2 with rfl | h
    · linarith
    · exact h
  let w : ℝ := Real.sqrt (q ^ 2 + 6 * q + 1) / (q + 1)
  have hq_pos : 0 < q := lt_trans (by norm_num [qL]) hqL_lt
  have hrad_pos : 0 < q ^ 2 + 6 * q + 1 := by nlinarith
  have hq1_pos : 0 < q + 1 := by linarith
  have hw_pos : 0 < w := div_pos (Real.sqrt_pos.mpr hrad_pos) hq1_pos
  have hw_sq : w ^ 2 = (q ^ 2 + 6 * q + 1) / (q + 1) ^ 2 := by
    simp only [w, div_pow, Real.sq_sqrt (le_of_lt hrad_pos)]
  refine ⟨q, w, hqL_lt, hq_lt_U, hw_pos, ?_, ?_, ?_, ?_⟩
  · rw [hw_sq]; field_simp [ne_of_gt hq1_pos]
  · unfold thresholdRes at hq0
    rw [hw_sq]; exact hq0
  · unfold muOfQ
    rw [lt_div_iff₀ (by linarith)]
    norm_num [qL] at hqL_lt; linarith
  · unfold muOfQ
    rw [div_lt_iff₀ (by linarith)]
    norm_num [qU] at hq_lt_U; linarith

end KuramotoSync.LowerBound
