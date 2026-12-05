import KuramotoSync.NearStray
import KuramotoSync.CertNear.Case0
import KuramotoSync.CertNear.Case1

/-!
# Near-Region Cover for `μ = 713 / 1000`, `D_4 ∈ (0, 23 / 2000000]`

Combines the verified 2-Case Rational Pythagorean Rhombus certificates (`Case0` square `(1, 1)`
and `Case1` Pythagorean rhombus `(449/481, 511/481)`) via `NearStray.near_region_impossible`.
-/

namespace KuramotoSync.NearCover

open KuramotoSync.NearChecker
open KuramotoSync.CertNear

private theorem check_near_scalars : checkNearScalars Case0.np713 = true := by decide +kernel

private theorem np_eq : Case1.np713 = Case0.np713 := rfl

/-- No linearly stable macrostate at `μ = 713 / 1000` can have `0 < D_4 ≤ 23 / 2000000`. -/
theorem near_region_impossible_713 {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((713 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4) (hD4_le : T.D4 ≤ (23 : ℝ) / 2000000) :
    False := by
  have hmu : ((Case0.np713.mu : Rat) : ℝ) = (713 : ℝ) / 1000 := by norm_num [Case0.np713]
  have hDel : ((Case0.np713.Delta : Rat) : ℝ) = (23 : ℝ) / 2000000 := by norm_num [Case0.np713]
  rw [← hmu] at hLS
  rw [← hDel] at hD4_le
  exact NearStray.near_region_impossible
    check_near_scalars
    Case0.check_case_scalars
    (np_eq ▸ Case1.check_case_scalars)
    (by decide) (by decide) (by decide)
    Case0.mainTree Case0.stray0Tree Case0.stray1Tree
    Case1.mainTree Case1.stray0Tree Case1.stray1Tree
    Case0.check_main_tree Case0.check_stray0_tree Case0.check_stray1_tree
    (np_eq ▸ Case1.check_main_tree) (np_eq ▸ Case1.check_stray0_tree) (np_eq ▸ Case1.check_stray1_tree)
    T hLS hD4_pos hD4_le

end KuramotoSync.NearCover
