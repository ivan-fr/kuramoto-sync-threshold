import KuramotoSync.CertFar.Far01
import KuramotoSync.CertFar.Far02
import KuramotoSync.CertFar.Far03
import KuramotoSync.CertFar.Far04
import KuramotoSync.CertFar.Far05
import KuramotoSync.CertFar.Far06
import KuramotoSync.CertFar.Far07
import KuramotoSync.CertFar.Far08
import KuramotoSync.CertFar.Far09
import KuramotoSync.CertFar.Far10
import KuramotoSync.CertFar.Far11
import KuramotoSync.CertFar.Far12
import KuramotoSync.CertFar.Far13
import KuramotoSync.CertFar.Far14
import KuramotoSync.CertFar.Far15
import KuramotoSync.CertFar.Far16
import KuramotoSync.CertFar.Far17
import KuramotoSync.CertFar.Far18
import KuramotoSync.CertFar.Far19
import KuramotoSync.CertFar.Far20

/-!
# Far-Region Cover for `μ = 707 / 1000`, `D_4 ∈ [1 / 1250000, 1]`

Combines all 74 exact integer-verified Farkas certificates (`CertFar.Far01..Far20`)
across 37 `D_4`-bands and `‖ρ_1‖ ∈ [0, 293/1000]` to prove that NO linearly stable
macrostate at `μ = 707/1000` can have `1/1250000 ≤ D_4`.
-/

namespace KuramotoSync.FarCover

open KuramotoSync.FarRelaxation

/-- Helper: at `μ = 707 / 1000`, `OrderBounds.linear_order_bound` implies `‖ρ_2‖ ≤ 6207 / 10000`. -/
private lemma norm_rho2_le_h2c {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T) (hD4_pos : 0 < T.D4) :
    ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000 := by
  have hu : (1 / 2 : ℝ) < (707 : ℝ) / 1000 := by norm_num
  have hlin := OrderBounds.linear_order_bound hu T hLS hD4_pos
  have h1 : 0 ≤ ‖T.rho 1‖ ^ 2 := sq_nonneg _
  have hsq : ‖T.rho 2‖ ^ 2 ≤ ((6207 : ℝ) / 10000) ^ 2 := by nlinarith
  have hnn : (0 : ℝ) ≤ (6207 : ℝ) / 10000 := by norm_num
  nlinarith [norm_nonneg (T.rho 2)]

private lemma band_0_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (1 : ℝ) / 1250000 ≤ T.D4)
    (hdhi : T.D4 ≤ (9 : ℝ) / 10000000)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 20) with hr1_le | hr1_ge
  ·
    exact CertFar.Far14.leaf_21_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far14.spec_21, qVal]; norm_num
      hLS := by simpa only [CertFar.Far14.spec_21, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far14.spec_21, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far14.spec_21, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far14.spec_21, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far14.spec_21, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far14.spec_21, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far14.spec_21, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far14.spec_21, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far14.spec_21, qVal]; norm_num
    }
  ·
    exact CertFar.Far20.leaf_2_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far20.spec_2, qVal]; norm_num
      hLS := by simpa only [CertFar.Far20.spec_2, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far20.spec_2, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far20.spec_2, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far20.spec_2, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far20.spec_2, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far20.spec_2, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far20.spec_2, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far20.spec_2, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far20.spec_2, qVal]; norm_num
    }

private lemma band_1_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (9 : ℝ) / 10000000 ≤ T.D4)
    (hdhi : T.D4 ≤ (1 : ℝ) / 1000000)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 20) with hr1_le | hr1_ge
  ·
    exact CertFar.Far19.leaf_20_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far19.spec_20, qVal]; norm_num
      hLS := by simpa only [CertFar.Far19.spec_20, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far19.spec_20, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far19.spec_20, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far19.spec_20, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far19.spec_20, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far19.spec_20, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far19.spec_20, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far19.spec_20, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far19.spec_20, qVal]; norm_num
    }
  ·
    exact CertFar.Far10.leaf_1_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far10.spec_1, qVal]; norm_num
      hLS := by simpa only [CertFar.Far10.spec_1, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far10.spec_1, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far10.spec_1, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far10.spec_1, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far10.spec_1, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far10.spec_1, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far10.spec_1, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far10.spec_1, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far10.spec_1, qVal]; norm_num
    }

private lemma band_2_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (1 : ℝ) / 1000000 ≤ T.D4)
    (hdhi : T.D4 ≤ (3 : ℝ) / 2500000)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 20) with hr1_le | hr1_ge
  ·
    exact CertFar.Far18.leaf_19_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far18.spec_19, qVal]; norm_num
      hLS := by simpa only [CertFar.Far18.spec_19, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far18.spec_19, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far18.spec_19, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far18.spec_19, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far18.spec_19, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far18.spec_19, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far18.spec_19, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far18.spec_19, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far18.spec_19, qVal]; norm_num
    }
  ·
    exact CertFar.Far02.leaf_0_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far02.spec_0, qVal]; norm_num
      hLS := by simpa only [CertFar.Far02.spec_0, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far02.spec_0, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far02.spec_0, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far02.spec_0, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far02.spec_0, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far02.spec_0, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far02.spec_0, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far02.spec_0, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far02.spec_0, qVal]; norm_num
    }

private lemma band_3_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (3 : ℝ) / 2500000 ≤ T.D4)
    (hdhi : T.D4 ≤ (3 : ℝ) / 2000000)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 20) with hr1_le | hr1_ge
  ·
    exact CertFar.Far11.leaf_8_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far11.spec_8, qVal]; norm_num
      hLS := by simpa only [CertFar.Far11.spec_8, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far11.spec_8, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far11.spec_8, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far11.spec_8, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far11.spec_8, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far11.spec_8, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far11.spec_8, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far11.spec_8, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far11.spec_8, qVal]; norm_num
    }
  ·
    exact CertFar.Far03.leaf_3_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far03.spec_3, qVal]; norm_num
      hLS := by simpa only [CertFar.Far03.spec_3, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far03.spec_3, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far03.spec_3, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far03.spec_3, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far03.spec_3, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far03.spec_3, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far03.spec_3, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far03.spec_3, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far03.spec_3, qVal]; norm_num
    }

private lemma band_4_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (3 : ℝ) / 2000000 ≤ T.D4)
    (hdhi : T.D4 ≤ (1 : ℝ) / 500000)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 20) with hr1_le | hr1_ge
  ·
    exact CertFar.Far05.leaf_9_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far05.spec_9, qVal]; norm_num
      hLS := by simpa only [CertFar.Far05.spec_9, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far05.spec_9, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far05.spec_9, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far05.spec_9, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far05.spec_9, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far05.spec_9, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far05.spec_9, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far05.spec_9, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far05.spec_9, qVal]; norm_num
    }
  ·
    exact CertFar.Far04.leaf_4_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far04.spec_4, qVal]; norm_num
      hLS := by simpa only [CertFar.Far04.spec_4, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far04.spec_4, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far04.spec_4, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far04.spec_4, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far04.spec_4, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far04.spec_4, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far04.spec_4, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far04.spec_4, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far04.spec_4, qVal]; norm_num
    }

private lemma band_5_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (1 : ℝ) / 500000 ≤ T.D4)
    (hdhi : T.D4 ≤ (1 : ℝ) / 400000)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 20) with hr1_le | hr1_ge
  ·
    exact CertFar.Far08.leaf_11_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far08.spec_11, qVal]; norm_num
      hLS := by simpa only [CertFar.Far08.spec_11, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far08.spec_11, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far08.spec_11, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far08.spec_11, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far08.spec_11, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far08.spec_11, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far08.spec_11, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far08.spec_11, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far08.spec_11, qVal]; norm_num
    }
  ·
    exact CertFar.Far07.leaf_5_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far07.spec_5, qVal]; norm_num
      hLS := by simpa only [CertFar.Far07.spec_5, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far07.spec_5, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far07.spec_5, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far07.spec_5, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far07.spec_5, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far07.spec_5, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far07.spec_5, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far07.spec_5, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far07.spec_5, qVal]; norm_num
    }

private lemma band_6_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (1 : ℝ) / 400000 ≤ T.D4)
    (hdhi : T.D4 ≤ (1 : ℝ) / 312500)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 20) with hr1_le | hr1_ge
  ·
    exact CertFar.Far06.leaf_12_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far06.spec_12, qVal]; norm_num
      hLS := by simpa only [CertFar.Far06.spec_12, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far06.spec_12, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far06.spec_12, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far06.spec_12, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far06.spec_12, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far06.spec_12, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far06.spec_12, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far06.spec_12, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far06.spec_12, qVal]; norm_num
    }
  ·
    exact CertFar.Far06.leaf_6_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far06.spec_6, qVal]; norm_num
      hLS := by simpa only [CertFar.Far06.spec_6, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far06.spec_6, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far06.spec_6, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far06.spec_6, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far06.spec_6, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far06.spec_6, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far06.spec_6, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far06.spec_6, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far06.spec_6, qVal]; norm_num
    }

private lemma band_7_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (1 : ℝ) / 312500 ≤ T.D4)
    (hdhi : T.D4 ≤ (1 : ℝ) / 250000)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 20) with hr1_le | hr1_ge
  ·
    exact CertFar.Far09.leaf_13_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far09.spec_13, qVal]; norm_num
      hLS := by simpa only [CertFar.Far09.spec_13, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far09.spec_13, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far09.spec_13, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far09.spec_13, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far09.spec_13, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far09.spec_13, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far09.spec_13, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far09.spec_13, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far09.spec_13, qVal]; norm_num
    }
  ·
    exact CertFar.Far05.leaf_7_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far05.spec_7, qVal]; norm_num
      hLS := by simpa only [CertFar.Far05.spec_7, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far05.spec_7, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far05.spec_7, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far05.spec_7, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far05.spec_7, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far05.spec_7, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far05.spec_7, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far05.spec_7, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far05.spec_7, qVal]; norm_num
    }

private lemma band_8_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (1 : ℝ) / 250000 ≤ T.D4)
    (hdhi : T.D4 ≤ (1 : ℝ) / 200000)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 20) with hr1_le | hr1_ge
  ·
    exact CertFar.Far07.leaf_17_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far07.spec_17, qVal]; norm_num
      hLS := by simpa only [CertFar.Far07.spec_17, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far07.spec_17, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far07.spec_17, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far07.spec_17, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far07.spec_17, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far07.spec_17, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far07.spec_17, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far07.spec_17, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far07.spec_17, qVal]; norm_num
    }
  ·
    exact CertFar.Far09.leaf_10_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far09.spec_10, qVal]; norm_num
      hLS := by simpa only [CertFar.Far09.spec_10, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far09.spec_10, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far09.spec_10, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far09.spec_10, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far09.spec_10, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far09.spec_10, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far09.spec_10, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far09.spec_10, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far09.spec_10, qVal]; norm_num
    }

private lemma band_9_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (1 : ℝ) / 200000 ≤ T.D4)
    (hdhi : T.D4 ≤ (13 : ℝ) / 2000000)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 20) with hr1_le | hr1_ge
  ·
    exact CertFar.Far01.leaf_22_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far01.spec_22, qVal]; norm_num
      hLS := by simpa only [CertFar.Far01.spec_22, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far01.spec_22, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far01.spec_22, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far01.spec_22, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far01.spec_22, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far01.spec_22, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far01.spec_22, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far01.spec_22, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far01.spec_22, qVal]; norm_num
    }
  ·
    exact CertFar.Far08.leaf_14_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far08.spec_14, qVal]; norm_num
      hLS := by simpa only [CertFar.Far08.spec_14, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far08.spec_14, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far08.spec_14, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far08.spec_14, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far08.spec_14, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far08.spec_14, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far08.spec_14, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far08.spec_14, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far08.spec_14, qVal]; norm_num
    }

private lemma band_10_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (13 : ℝ) / 2000000 ≤ T.D4)
    (hdhi : T.D4 ≤ (1 : ℝ) / 125000)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 20) with hr1_le | hr1_ge
  ·
    exact CertFar.Far02.leaf_25_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far02.spec_25, qVal]; norm_num
      hLS := by simpa only [CertFar.Far02.spec_25, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far02.spec_25, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far02.spec_25, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far02.spec_25, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far02.spec_25, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far02.spec_25, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far02.spec_25, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far02.spec_25, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far02.spec_25, qVal]; norm_num
    }
  ·
    exact CertFar.Far10.leaf_15_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far10.spec_15, qVal]; norm_num
      hLS := by simpa only [CertFar.Far10.spec_15, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far10.spec_15, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far10.spec_15, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far10.spec_15, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far10.spec_15, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far10.spec_15, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far10.spec_15, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far10.spec_15, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far10.spec_15, qVal]; norm_num
    }

private lemma band_11_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (1 : ℝ) / 125000 ≤ T.D4)
    (hdhi : T.D4 ≤ (1 : ℝ) / 100000)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 20) with hr1_le | hr1_ge
  ·
    exact CertFar.Far03.leaf_28_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far03.spec_28, qVal]; norm_num
      hLS := by simpa only [CertFar.Far03.spec_28, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far03.spec_28, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far03.spec_28, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far03.spec_28, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far03.spec_28, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far03.spec_28, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far03.spec_28, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far03.spec_28, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far03.spec_28, qVal]; norm_num
    }
  ·
    exact CertFar.Far20.leaf_16_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far20.spec_16, qVal]; norm_num
      hLS := by simpa only [CertFar.Far20.spec_16, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far20.spec_16, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far20.spec_16, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far20.spec_16, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far20.spec_16, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far20.spec_16, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far20.spec_16, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far20.spec_16, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far20.spec_16, qVal]; norm_num
    }

private lemma band_12_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (1 : ℝ) / 100000 ≤ T.D4)
    (hdhi : T.D4 ≤ (7 : ℝ) / 500000)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 20) with hr1_le | hr1_ge
  ·
    exact CertFar.Far04.leaf_29_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far04.spec_29, qVal]; norm_num
      hLS := by simpa only [CertFar.Far04.spec_29, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far04.spec_29, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far04.spec_29, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far04.spec_29, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far04.spec_29, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far04.spec_29, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far04.spec_29, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far04.spec_29, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far04.spec_29, qVal]; norm_num
    }
  ·
    exact CertFar.Far19.leaf_18_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far19.spec_18, qVal]; norm_num
      hLS := by simpa only [CertFar.Far19.spec_18, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far19.spec_18, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far19.spec_18, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far19.spec_18, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far19.spec_18, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far19.spec_18, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far19.spec_18, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far19.spec_18, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far19.spec_18, qVal]; norm_num
    }

private lemma band_13_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (7 : ℝ) / 500000 ≤ T.D4)
    (hdhi : T.D4 ≤ (1 : ℝ) / 50000)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 20) with hr1_le | hr1_ge
  ·
    exact CertFar.Far12.leaf_33_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far12.spec_33, qVal]; norm_num
      hLS := by simpa only [CertFar.Far12.spec_33, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far12.spec_33, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far12.spec_33, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far12.spec_33, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far12.spec_33, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far12.spec_33, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far12.spec_33, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far12.spec_33, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far12.spec_33, qVal]; norm_num
    }
  ·
    exact CertFar.Far01.leaf_23_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far01.spec_23, qVal]; norm_num
      hLS := by simpa only [CertFar.Far01.spec_23, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far01.spec_23, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far01.spec_23, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far01.spec_23, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far01.spec_23, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far01.spec_23, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far01.spec_23, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far01.spec_23, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far01.spec_23, qVal]; norm_num
    }

private lemma band_14_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (1 : ℝ) / 50000 ≤ T.D4)
    (hdhi : T.D4 ≤ (3 : ℝ) / 100000)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 20) with hr1_le | hr1_ge
  ·
    exact CertFar.Far14.leaf_34_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far14.spec_34, qVal]; norm_num
      hLS := by simpa only [CertFar.Far14.spec_34, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far14.spec_34, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far14.spec_34, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far14.spec_34, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far14.spec_34, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far14.spec_34, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far14.spec_34, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far14.spec_34, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far14.spec_34, qVal]; norm_num
    }
  ·
    exact CertFar.Far02.leaf_24_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far02.spec_24, qVal]; norm_num
      hLS := by simpa only [CertFar.Far02.spec_24, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far02.spec_24, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far02.spec_24, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far02.spec_24, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far02.spec_24, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far02.spec_24, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far02.spec_24, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far02.spec_24, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far02.spec_24, qVal]; norm_num
    }

private lemma band_15_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (3 : ℝ) / 100000 ≤ T.D4)
    (hdhi : T.D4 ≤ (9 : ℝ) / 200000)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 20) with hr1_le | hr1_ge
  ·
    exact CertFar.Far10.leaf_35_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far10.spec_35, qVal]; norm_num
      hLS := by simpa only [CertFar.Far10.spec_35, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far10.spec_35, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far10.spec_35, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far10.spec_35, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far10.spec_35, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far10.spec_35, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far10.spec_35, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far10.spec_35, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far10.spec_35, qVal]; norm_num
    }
  ·
    exact CertFar.Far03.leaf_26_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far03.spec_26, qVal]; norm_num
      hLS := by simpa only [CertFar.Far03.spec_26, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far03.spec_26, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far03.spec_26, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far03.spec_26, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far03.spec_26, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far03.spec_26, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far03.spec_26, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far03.spec_26, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far03.spec_26, qVal]; norm_num
    }

private lemma band_16_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (9 : ℝ) / 200000 ≤ T.D4)
    (hdhi : T.D4 ≤ (7 : ℝ) / 100000)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 20) with hr1_le | hr1_ge
  ·
    exact CertFar.Far13.leaf_37_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far13.spec_37, qVal]; norm_num
      hLS := by simpa only [CertFar.Far13.spec_37, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far13.spec_37, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far13.spec_37, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far13.spec_37, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far13.spec_37, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far13.spec_37, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far13.spec_37, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far13.spec_37, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far13.spec_37, qVal]; norm_num
    }
  ·
    exact CertFar.Far04.leaf_27_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far04.spec_27, qVal]; norm_num
      hLS := by simpa only [CertFar.Far04.spec_27, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far04.spec_27, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far04.spec_27, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far04.spec_27, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far04.spec_27, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far04.spec_27, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far04.spec_27, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far04.spec_27, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far04.spec_27, qVal]; norm_num
    }

private lemma band_17_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (7 : ℝ) / 100000 ≤ T.D4)
    (hdhi : T.D4 ≤ (1 : ℝ) / 10000)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 20) with hr1_le | hr1_ge
  ·
    exact CertFar.Far15.leaf_40_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far15.spec_40, qVal]; norm_num
      hLS := by simpa only [CertFar.Far15.spec_40, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far15.spec_40, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far15.spec_40, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far15.spec_40, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far15.spec_40, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far15.spec_40, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far15.spec_40, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far15.spec_40, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far15.spec_40, qVal]; norm_num
    }
  ·
    exact CertFar.Far17.leaf_30_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far17.spec_30, qVal]; norm_num
      hLS := by simpa only [CertFar.Far17.spec_30, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far17.spec_30, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far17.spec_30, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far17.spec_30, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far17.spec_30, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far17.spec_30, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far17.spec_30, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far17.spec_30, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far17.spec_30, qVal]; norm_num
    }

private lemma band_18_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (1 : ℝ) / 10000 ≤ T.D4)
    (hdhi : T.D4 ≤ (3 : ℝ) / 20000)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 20) with hr1_le | hr1_ge
  ·
    exact CertFar.Far18.leaf_43_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far18.spec_43, qVal]; norm_num
      hLS := by simpa only [CertFar.Far18.spec_43, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far18.spec_43, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far18.spec_43, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far18.spec_43, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far18.spec_43, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far18.spec_43, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far18.spec_43, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far18.spec_43, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far18.spec_43, qVal]; norm_num
    }
  ·
    exact CertFar.Far11.leaf_31_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far11.spec_31, qVal]; norm_num
      hLS := by simpa only [CertFar.Far11.spec_31, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far11.spec_31, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far11.spec_31, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far11.spec_31, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far11.spec_31, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far11.spec_31, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far11.spec_31, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far11.spec_31, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far11.spec_31, qVal]; norm_num
    }

private lemma band_19_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (3 : ℝ) / 20000 ≤ T.D4)
    (hdhi : T.D4 ≤ (11 : ℝ) / 50000)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 20) with hr1_le | hr1_ge
  ·
    exact CertFar.Far16.leaf_44_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far16.spec_44, qVal]; norm_num
      hLS := by simpa only [CertFar.Far16.spec_44, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far16.spec_44, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far16.spec_44, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far16.spec_44, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far16.spec_44, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far16.spec_44, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far16.spec_44, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far16.spec_44, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far16.spec_44, qVal]; norm_num
    }
  ·
    exact CertFar.Far12.leaf_32_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far12.spec_32, qVal]; norm_num
      hLS := by simpa only [CertFar.Far12.spec_32, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far12.spec_32, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far12.spec_32, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far12.spec_32, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far12.spec_32, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far12.spec_32, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far12.spec_32, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far12.spec_32, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far12.spec_32, qVal]; norm_num
    }

private lemma band_20_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (11 : ℝ) / 50000 ≤ T.D4)
    (hdhi : T.D4 ≤ (7 : ℝ) / 20000)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 20) with hr1_le | hr1_ge
  ·
    exact CertFar.Far17.leaf_52_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far17.spec_52, qVal]; norm_num
      hLS := by simpa only [CertFar.Far17.spec_52, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far17.spec_52, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far17.spec_52, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far17.spec_52, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far17.spec_52, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far17.spec_52, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far17.spec_52, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far17.spec_52, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far17.spec_52, qVal]; norm_num
    }
  ·
    exact CertFar.Far14.leaf_36_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far14.spec_36, qVal]; norm_num
      hLS := by simpa only [CertFar.Far14.spec_36, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far14.spec_36, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far14.spec_36, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far14.spec_36, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far14.spec_36, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far14.spec_36, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far14.spec_36, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far14.spec_36, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far14.spec_36, qVal]; norm_num
    }

private lemma band_21_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (7 : ℝ) / 20000 ≤ T.D4)
    (hdhi : T.D4 ≤ (11 : ℝ) / 20000)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 20) with hr1_le | hr1_ge
  ·
    exact CertFar.Far10.leaf_38_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far10.spec_38, qVal]; norm_num
      hLS := by simpa only [CertFar.Far10.spec_38, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far10.spec_38, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far10.spec_38, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far10.spec_38, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far10.spec_38, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far10.spec_38, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far10.spec_38, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far10.spec_38, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far10.spec_38, qVal]; norm_num
    }
  ·
    exact CertFar.Far04.leaf_39_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far04.spec_39, qVal]; norm_num
      hLS := by simpa only [CertFar.Far04.spec_39, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far04.spec_39, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far04.spec_39, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far04.spec_39, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far04.spec_39, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far04.spec_39, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far04.spec_39, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far04.spec_39, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far04.spec_39, qVal]; norm_num
    }

private lemma band_22_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (11 : ℝ) / 20000 ≤ T.D4)
    (hdhi : T.D4 ≤ (9 : ℝ) / 10000)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 20) with hr1_le | hr1_ge
  ·
    exact CertFar.Far09.leaf_41_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far09.spec_41, qVal]; norm_num
      hLS := by simpa only [CertFar.Far09.spec_41, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far09.spec_41, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far09.spec_41, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far09.spec_41, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far09.spec_41, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far09.spec_41, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far09.spec_41, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far09.spec_41, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far09.spec_41, qVal]; norm_num
    }
  ·
    exact CertFar.Far02.leaf_42_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far02.spec_42, qVal]; norm_num
      hLS := by simpa only [CertFar.Far02.spec_42, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far02.spec_42, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far02.spec_42, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far02.spec_42, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far02.spec_42, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far02.spec_42, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far02.spec_42, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far02.spec_42, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far02.spec_42, qVal]; norm_num
    }

private lemma band_23_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (9 : ℝ) / 10000 ≤ T.D4)
    (hdhi : T.D4 ≤ (3 : ℝ) / 2000)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 20) with hr1_le | hr1_ge
  ·
    exact CertFar.Far05.leaf_47_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far05.spec_47, qVal]; norm_num
      hLS := by simpa only [CertFar.Far05.spec_47, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far05.spec_47, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far05.spec_47, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far05.spec_47, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far05.spec_47, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far05.spec_47, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far05.spec_47, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far05.spec_47, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far05.spec_47, qVal]; norm_num
    }
  ·
    exact CertFar.Far15.leaf_45_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far15.spec_45, qVal]; norm_num
      hLS := by simpa only [CertFar.Far15.spec_45, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far15.spec_45, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far15.spec_45, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far15.spec_45, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far15.spec_45, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far15.spec_45, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far15.spec_45, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far15.spec_45, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far15.spec_45, qVal]; norm_num
    }

private lemma band_24_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (3 : ℝ) / 2000 ≤ T.D4)
    (hdhi : T.D4 ≤ (1 : ℝ) / 400)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 20) with hr1_le | hr1_ge
  ·
    exact CertFar.Far08.leaf_48_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far08.spec_48, qVal]; norm_num
      hLS := by simpa only [CertFar.Far08.spec_48, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far08.spec_48, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far08.spec_48, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far08.spec_48, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far08.spec_48, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far08.spec_48, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far08.spec_48, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far08.spec_48, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far08.spec_48, qVal]; norm_num
    }
  ·
    exact CertFar.Far05.leaf_46_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far05.spec_46, qVal]; norm_num
      hLS := by simpa only [CertFar.Far05.spec_46, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far05.spec_46, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far05.spec_46, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far05.spec_46, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far05.spec_46, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far05.spec_46, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far05.spec_46, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far05.spec_46, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far05.spec_46, qVal]; norm_num
    }

private lemma band_25_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (1 : ℝ) / 400 ≤ T.D4)
    (hdhi : T.D4 ≤ (1 : ℝ) / 250)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 20) with hr1_le | hr1_ge
  ·
    exact CertFar.Far18.leaf_49_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far18.spec_49, qVal]; norm_num
      hLS := by simpa only [CertFar.Far18.spec_49, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far18.spec_49, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far18.spec_49, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far18.spec_49, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far18.spec_49, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far18.spec_49, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far18.spec_49, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far18.spec_49, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far18.spec_49, qVal]; norm_num
    }
  ·
    exact CertFar.Far13.leaf_50_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far13.spec_50, qVal]; norm_num
      hLS := by simpa only [CertFar.Far13.spec_50, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far13.spec_50, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far13.spec_50, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far13.spec_50, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far13.spec_50, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far13.spec_50, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far13.spec_50, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far13.spec_50, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far13.spec_50, qVal]; norm_num
    }

private lemma band_26_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (1 : ℝ) / 250 ≤ T.D4)
    (hdhi : T.D4 ≤ (7 : ℝ) / 1000)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((2 : ℝ) / 25) with hr1_le | hr1_ge
  ·
    exact CertFar.Far19.leaf_72_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far19.spec_72, qVal]; norm_num
      hLS := by simpa only [CertFar.Far19.spec_72, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far19.spec_72, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far19.spec_72, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far19.spec_72, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far19.spec_72, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far19.spec_72, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far19.spec_72, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far19.spec_72, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far19.spec_72, qVal]; norm_num
    }
  ·
    exact CertFar.Far01.leaf_51_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far01.spec_51, qVal]; norm_num
      hLS := by simpa only [CertFar.Far01.spec_51, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far01.spec_51, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far01.spec_51, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far01.spec_51, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far01.spec_51, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far01.spec_51, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far01.spec_51, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far01.spec_51, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far01.spec_51, qVal]; norm_num
    }

private lemma band_27_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (7 : ℝ) / 1000 ≤ T.D4)
    (hdhi : T.D4 ≤ (3 : ℝ) / 250)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((2 : ℝ) / 25) with hr1_le | hr1_ge
  ·
    exact CertFar.Far15.leaf_73_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far15.spec_73, qVal]; norm_num
      hLS := by simpa only [CertFar.Far15.spec_73, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far15.spec_73, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far15.spec_73, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far15.spec_73, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far15.spec_73, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far15.spec_73, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far15.spec_73, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far15.spec_73, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far15.spec_73, qVal]; norm_num
    }
  ·
    exact CertFar.Far16.leaf_53_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far16.spec_53, qVal]; norm_num
      hLS := by simpa only [CertFar.Far16.spec_53, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far16.spec_53, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far16.spec_53, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far16.spec_53, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far16.spec_53, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far16.spec_53, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far16.spec_53, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far16.spec_53, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far16.spec_53, qVal]; norm_num
    }

private lemma band_28_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (3 : ℝ) / 250 ≤ T.D4)
    (hdhi : T.D4 ≤ (1 : ℝ) / 50)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((2 : ℝ) / 25) with hr1_le | hr1_ge
  ·
    exact CertFar.Far16.leaf_64_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far16.spec_64, qVal]; norm_num
      hLS := by simpa only [CertFar.Far16.spec_64, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far16.spec_64, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far16.spec_64, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far16.spec_64, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far16.spec_64, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far16.spec_64, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far16.spec_64, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far16.spec_64, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far16.spec_64, qVal]; norm_num
    }
  ·
    exact CertFar.Far07.leaf_54_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far07.spec_54, qVal]; norm_num
      hLS := by simpa only [CertFar.Far07.spec_54, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far07.spec_54, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far07.spec_54, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far07.spec_54, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far07.spec_54, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far07.spec_54, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far07.spec_54, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far07.spec_54, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far07.spec_54, qVal]; norm_num
    }

private lemma band_29_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (1 : ℝ) / 50 ≤ T.D4)
    (hdhi : T.D4 ≤ (4 : ℝ) / 125)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((2 : ℝ) / 25) with hr1_le | hr1_ge
  ·
    exact CertFar.Far20.leaf_63_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far20.spec_63, qVal]; norm_num
      hLS := by simpa only [CertFar.Far20.spec_63, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far20.spec_63, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far20.spec_63, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far20.spec_63, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far20.spec_63, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far20.spec_63, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far20.spec_63, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far20.spec_63, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far20.spec_63, qVal]; norm_num
    }
  ·
    exact CertFar.Far07.leaf_55_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far07.spec_55, qVal]; norm_num
      hLS := by simpa only [CertFar.Far07.spec_55, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far07.spec_55, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far07.spec_55, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far07.spec_55, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far07.spec_55, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far07.spec_55, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far07.spec_55, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far07.spec_55, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far07.spec_55, qVal]; norm_num
    }

private lemma band_30_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (4 : ℝ) / 125 ≤ T.D4)
    (hdhi : T.D4 ≤ (1 : ℝ) / 20)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((2 : ℝ) / 25) with hr1_le | hr1_ge
  ·
    exact CertFar.Far17.leaf_66_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far17.spec_66, qVal]; norm_num
      hLS := by simpa only [CertFar.Far17.spec_66, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far17.spec_66, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far17.spec_66, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far17.spec_66, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far17.spec_66, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far17.spec_66, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far17.spec_66, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far17.spec_66, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far17.spec_66, qVal]; norm_num
    }
  ·
    exact CertFar.Far03.leaf_56_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far03.spec_56, qVal]; norm_num
      hLS := by simpa only [CertFar.Far03.spec_56, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far03.spec_56, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far03.spec_56, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far03.spec_56, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far03.spec_56, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far03.spec_56, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far03.spec_56, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far03.spec_56, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far03.spec_56, qVal]; norm_num
    }

private lemma band_31_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (1 : ℝ) / 20 ≤ T.D4)
    (hdhi : T.D4 ≤ (2 : ℝ) / 25)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((3 : ℝ) / 25) with hr1_le | hr1_ge
  ·
    exact CertFar.Far20.leaf_67_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far20.spec_67, qVal]; norm_num
      hLS := by simpa only [CertFar.Far20.spec_67, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far20.spec_67, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far20.spec_67, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far20.spec_67, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far20.spec_67, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far20.spec_67, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far20.spec_67, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far20.spec_67, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far20.spec_67, qVal]; norm_num
    }
  ·
    exact CertFar.Far01.leaf_57_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far01.spec_57, qVal]; norm_num
      hLS := by simpa only [CertFar.Far01.spec_57, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far01.spec_57, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far01.spec_57, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far01.spec_57, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far01.spec_57, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far01.spec_57, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far01.spec_57, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far01.spec_57, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far01.spec_57, qVal]; norm_num
    }

private lemma band_32_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (2 : ℝ) / 25 ≤ T.D4)
    (hdhi : T.D4 ≤ (13 : ℝ) / 100)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((3 : ℝ) / 25) with hr1_le | hr1_ge
  ·
    exact CertFar.Far11.leaf_71_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far11.spec_71, qVal]; norm_num
      hLS := by simpa only [CertFar.Far11.spec_71, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far11.spec_71, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far11.spec_71, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far11.spec_71, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far11.spec_71, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far11.spec_71, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far11.spec_71, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far11.spec_71, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far11.spec_71, qVal]; norm_num
    }
  ·
    exact CertFar.Far08.leaf_58_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far08.spec_58, qVal]; norm_num
      hLS := by simpa only [CertFar.Far08.spec_58, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far08.spec_58, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far08.spec_58, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far08.spec_58, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far08.spec_58, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far08.spec_58, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far08.spec_58, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far08.spec_58, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far08.spec_58, qVal]; norm_num
    }

private lemma band_33_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (13 : ℝ) / 100 ≤ T.D4)
    (hdhi : T.D4 ≤ (11 : ℝ) / 50)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((3 : ℝ) / 25) with hr1_le | hr1_ge
  ·
    exact CertFar.Far09.leaf_59_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far09.spec_59, qVal]; norm_num
      hLS := by simpa only [CertFar.Far09.spec_59, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far09.spec_59, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far09.spec_59, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far09.spec_59, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far09.spec_59, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far09.spec_59, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far09.spec_59, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far09.spec_59, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far09.spec_59, qVal]; norm_num
    }
  ·
    exact CertFar.Far06.leaf_60_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far06.spec_60, qVal]; norm_num
      hLS := by simpa only [CertFar.Far06.spec_60, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far06.spec_60, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far06.spec_60, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far06.spec_60, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far06.spec_60, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far06.spec_60, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far06.spec_60, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far06.spec_60, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far06.spec_60, qVal]; norm_num
    }

private lemma band_34_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (11 : ℝ) / 50 ≤ T.D4)
    (hdhi : T.D4 ≤ (19 : ℝ) / 50)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((3 : ℝ) / 25) with hr1_le | hr1_ge
  ·
    exact CertFar.Far19.leaf_68_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far19.spec_68, qVal]; norm_num
      hLS := by simpa only [CertFar.Far19.spec_68, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far19.spec_68, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far19.spec_68, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far19.spec_68, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far19.spec_68, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far19.spec_68, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far19.spec_68, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far19.spec_68, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far19.spec_68, qVal]; norm_num
    }
  ·
    exact CertFar.Far06.leaf_61_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far06.spec_61, qVal]; norm_num
      hLS := by simpa only [CertFar.Far06.spec_61, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far06.spec_61, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far06.spec_61, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far06.spec_61, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far06.spec_61, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far06.spec_61, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far06.spec_61, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far06.spec_61, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far06.spec_61, qVal]; norm_num
    }

private lemma band_35_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (19 : ℝ) / 50 ≤ T.D4)
    (hdhi : T.D4 ≤ (31 : ℝ) / 50)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((3 : ℝ) / 25) with hr1_le | hr1_ge
  ·
    exact CertFar.Far12.leaf_69_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far12.spec_69, qVal]; norm_num
      hLS := by simpa only [CertFar.Far12.spec_69, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far12.spec_69, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far12.spec_69, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far12.spec_69, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far12.spec_69, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far12.spec_69, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far12.spec_69, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far12.spec_69, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far12.spec_69, qVal]; norm_num
    }
  ·
    exact CertFar.Far18.leaf_62_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far18.spec_62, qVal]; norm_num
      hLS := by simpa only [CertFar.Far18.spec_62, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far18.spec_62, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far18.spec_62, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far18.spec_62, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far18.spec_62, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far18.spec_62, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far18.spec_62, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far18.spec_62, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far18.spec_62, qVal]; norm_num
    }

private lemma band_36_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (31 : ℝ) / 50 ≤ T.D4)
    (hdhi : T.D4 ≤ (1 : ℝ) / 1)
    (hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (6207 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((3 : ℝ) / 25) with hr1_le | hr1_ge
  ·
    exact CertFar.Far13.leaf_70_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far13.spec_70, qVal]; norm_num
      hLS := by simpa only [CertFar.Far13.spec_70, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far13.spec_70, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far13.spec_70, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far13.spec_70, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far13.spec_70, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far13.spec_70, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far13.spec_70, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far13.spec_70, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far13.spec_70, qVal]; norm_num
    }
  ·
    exact CertFar.Far16.leaf_65_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far16.spec_65, qVal]; norm_num
      hLS := by simpa only [CertFar.Far16.spec_65, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far16.spec_65, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far16.spec_65, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far16.spec_65, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far16.spec_65, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far16.spec_65, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far16.spec_65, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far16.spec_65, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far16.spec_65, qVal]; norm_num
    }

/-- No linearly stable macrostate at `μ = 707 / 1000` can have `1 / 1250000 ≤ D_4`. -/
theorem far_region_impossible_707 {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((707 : ℝ) / 1000) T)
    (hD4_lo : (1 : ℝ) / 1250000 ≤ T.D4) :
    False := by
  have hD4_pos : 0 < T.D4 := by linarith
  have hD4_le1 : T.D4 ≤ 1 := by
    unfold Macrostate.D4
    have := sq_nonneg ‖T.rho 4‖
    linarith
  have hu : (1 / 2 : ℝ) < (707 : ℝ) / 1000 := by norm_num
  have hr1 : ‖T.rho 1‖ ≤ (293 : ℝ) / 1000 := by
    have := OrderBounds.norm_rho1_le hu T hLS hD4_pos
    linarith
  have hr2 := norm_rho2_le_h2c T hLS hD4_pos
  rcases le_total T.D4 ((1 : ℝ) / 10000) with hd_le | hd_ge
  ·
    rcases le_total T.D4 ((1 : ℝ) / 200000) with hd_le | hd_ge
    ·
      rcases le_total T.D4 ((3 : ℝ) / 2000000) with hd_le | hd_ge
      ·
        rcases le_total T.D4 ((1 : ℝ) / 1000000) with hd_le | hd_ge
        ·
          rcases le_total T.D4 ((9 : ℝ) / 10000000) with hd_le | hd_ge
          ·
            exact band_0_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
          ·
            exact band_1_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
        ·
          rcases le_total T.D4 ((3 : ℝ) / 2500000) with hd_le | hd_ge
          ·
            exact band_2_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
          ·
            exact band_3_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
      ·
        rcases le_total T.D4 ((1 : ℝ) / 400000) with hd_le | hd_ge
        ·
          rcases le_total T.D4 ((1 : ℝ) / 500000) with hd_le | hd_ge
          ·
            exact band_4_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
          ·
            exact band_5_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
        ·
          rcases le_total T.D4 ((1 : ℝ) / 312500) with hd_le | hd_ge
          ·
            exact band_6_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
          ·
            rcases le_total T.D4 ((1 : ℝ) / 250000) with hd_le | hd_ge
            ·
              exact band_7_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
            ·
              exact band_8_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
    ·
      rcases le_total T.D4 ((7 : ℝ) / 500000) with hd_le | hd_ge
      ·
        rcases le_total T.D4 ((1 : ℝ) / 125000) with hd_le | hd_ge
        ·
          rcases le_total T.D4 ((13 : ℝ) / 2000000) with hd_le | hd_ge
          ·
            exact band_9_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
          ·
            exact band_10_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
        ·
          rcases le_total T.D4 ((1 : ℝ) / 100000) with hd_le | hd_ge
          ·
            exact band_11_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
          ·
            exact band_12_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
      ·
        rcases le_total T.D4 ((3 : ℝ) / 100000) with hd_le | hd_ge
        ·
          rcases le_total T.D4 ((1 : ℝ) / 50000) with hd_le | hd_ge
          ·
            exact band_13_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
          ·
            exact band_14_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
        ·
          rcases le_total T.D4 ((9 : ℝ) / 200000) with hd_le | hd_ge
          ·
            exact band_15_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
          ·
            rcases le_total T.D4 ((7 : ℝ) / 100000) with hd_le | hd_ge
            ·
              exact band_16_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
            ·
              exact band_17_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
  ·
    rcases le_total T.D4 ((7 : ℝ) / 1000) with hd_le | hd_ge
    ·
      rcases le_total T.D4 ((11 : ℝ) / 20000) with hd_le | hd_ge
      ·
        rcases le_total T.D4 ((11 : ℝ) / 50000) with hd_le | hd_ge
        ·
          rcases le_total T.D4 ((3 : ℝ) / 20000) with hd_le | hd_ge
          ·
            exact band_18_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
          ·
            exact band_19_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
        ·
          rcases le_total T.D4 ((7 : ℝ) / 20000) with hd_le | hd_ge
          ·
            exact band_20_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
          ·
            exact band_21_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
      ·
        rcases le_total T.D4 ((3 : ℝ) / 2000) with hd_le | hd_ge
        ·
          rcases le_total T.D4 ((9 : ℝ) / 10000) with hd_le | hd_ge
          ·
            exact band_22_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
          ·
            exact band_23_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
        ·
          rcases le_total T.D4 ((1 : ℝ) / 400) with hd_le | hd_ge
          ·
            exact band_24_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
          ·
            rcases le_total T.D4 ((1 : ℝ) / 250) with hd_le | hd_ge
            ·
              exact band_25_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
            ·
              exact band_26_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
    ·
      rcases le_total T.D4 ((2 : ℝ) / 25) with hd_le | hd_ge
      ·
        rcases le_total T.D4 ((1 : ℝ) / 50) with hd_le | hd_ge
        ·
          rcases le_total T.D4 ((3 : ℝ) / 250) with hd_le | hd_ge
          ·
            exact band_27_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
          ·
            exact band_28_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
        ·
          rcases le_total T.D4 ((4 : ℝ) / 125) with hd_le | hd_ge
          ·
            exact band_29_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
          ·
            rcases le_total T.D4 ((1 : ℝ) / 20) with hd_le | hd_ge
            ·
              exact band_30_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
            ·
              exact band_31_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
      ·
        rcases le_total T.D4 ((11 : ℝ) / 50) with hd_le | hd_ge
        ·
          rcases le_total T.D4 ((13 : ℝ) / 100) with hd_le | hd_ge
          ·
            exact band_32_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
          ·
            exact band_33_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
        ·
          rcases le_total T.D4 ((19 : ℝ) / 50) with hd_le | hd_ge
          ·
            exact band_34_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
          ·
            rcases le_total T.D4 ((31 : ℝ) / 50) with hd_le | hd_ge
            ·
              exact band_35_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
            ·
              exact band_36_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2

end KuramotoSync.FarCover
