import KuramotoSync.NearStray
import KuramotoSync.CertNear.Case0
import KuramotoSync.CertNear.Case1
import KuramotoSync.CertNear.Case2

/-!
# Near-Region Cover for `μ = 707 / 1000`, `D_4 ∈ (0, 1 / 1250000]`

Combines the verified 3-Case Rational Pythagorean Rhombus certificates:
- `Case0` (`d ∈ [0, 4/125]`, rhombus `(14159/14401, 14639/14401)`),
- `Case1` (`d ∈ [4/125, 41/500]`, rhombus `(2399/2501, 2599/2501)`),
- `Case2` (`d ∈ [41/500, 1]`, rhombus `(287/313, 337/313)`),
via `NearStray.near_region_impossible_3case`.
-/

namespace KuramotoSync.NearCover

open KuramotoSync.NearChecker
open KuramotoSync.CertNear

private theorem check_near_scalars : checkNearScalars Case0.np707 = true := by decide +kernel

private theorem np_eq1 : Case1.np707 = Case0.np707 := rfl
private theorem np_eq2 : Case2.np707 = Case0.np707 := rfl

/-- No linearly stable macrostate at `μ = 707 / 1000` can have `0 < D_4 ≤ 1 / 1250000`. -/
theorem near_region_impossible_707 {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4) (hD4_le : T.D4 ≤ (1 : ℝ) / 1250000) :
    False := by
  have hmu : ((Case0.np707.mu : Rat) : ℝ) = (707 : ℝ) / 1000 := by norm_num [Case0.np707]
  have hDel : ((Case0.np707.Delta : Rat) : ℝ) = (1 : ℝ) / 1250000 := by norm_num [Case0.np707]
  rw [← hmu] at hLS
  rw [← hDel] at hD4_le
  exact NearStray.near_region_impossible_3case
    check_near_scalars
    Case0.check_case_scalars
    (np_eq1 ▸ Case1.check_case_scalars)
    (np_eq2 ▸ Case2.check_case_scalars)
    rfl rfl rfl rfl
    Case0.mainTree Case0.stray0Tree Case0.stray1Tree
    Case1.mainTree Case1.stray0Tree Case1.stray1Tree
    Case2.mainTree Case2.stray0Tree Case2.stray1Tree
    Case0.check_main_tree Case0.check_stray0_tree Case0.check_stray1_tree
    (np_eq1 ▸ Case1.check_main_tree) (np_eq1 ▸ Case1.check_stray0_tree) (np_eq1 ▸ Case1.check_stray1_tree)
    (np_eq2 ▸ Case2.check_main_tree) (np_eq2 ▸ Case2.check_stray0_tree) (np_eq2 ▸ Case2.check_stray1_tree)
    T hLS hD4_pos hD4_le

end KuramotoSync.NearCover
