import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Elementary Trigonometric & Taylor Bounds

Exact polynomial bounds on `Real.sin` and `Real.cos` proved via repeated differentiation
and `monotoneOn_of_deriv_nonneg` (complete, standard foundations only).
-/

namespace KuramotoSync.TrigBounds

/-- Exact degree-7 alternating lower bound for `sin z` on `[0, ∞)`. -/
noncomputable def s7 (z : ℝ) : ℝ := z - z ^ 3 / 6 + z ^ 5 / 120 - z ^ 7 / 5040

/-- Exact degree-5 alternating upper bound for `sin z` on `[0, ∞)`. -/
noncomputable def s5Up (z : ℝ) : ℝ := z - z ^ 3 / 6 + z ^ 5 / 120

/-- Exact degree-6 alternating lower bound for `cos z` on `[0, ∞)`. -/
noncomputable def c6Lo (z : ℝ) : ℝ := 1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720

private lemma nonneg_of_deriv_nonneg_from_zero {f f' : ℝ → ℝ}
    (hf : ∀ x ≥ 0, HasDerivAt f (f' x) x)
    (h0 : 0 ≤ f 0) (hpos : ∀ x ≥ 0, 0 ≤ f' x) :
    ∀ x ≥ 0, 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun y hy => (hf y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (hf y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hf y (interior_subset hy)).deriv]
      exact hpos y (interior_subset hy)
  exact le_trans h0 (hmono (Set.mem_Ici.mpr (le_refl 0)) hx hx)

lemma sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have h := nonneg_of_deriv_nonneg_from_zero
    (f := fun y => y - Real.sin y) (f' := fun y => 1 - Real.cos y)
    (fun y _ => (hasDerivAt_id' y).sub (Real.hasDerivAt_sin y))
    (by simp) (fun y _ => by linarith [Real.cos_le_one y]) x hx
  linarith

lemma abs_sin_le_abs (x : ℝ) : |Real.sin x| ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    rw [abs_le]
    constructor
    · have h := nonneg_of_deriv_nonneg_from_zero
        (f := fun y => y + Real.sin y) (f' := fun y => 1 + Real.cos y)
        (fun y _ => (hasDerivAt_id' y).add (Real.hasDerivAt_sin y))
        (by simp) (fun y _ => by linarith [Real.neg_one_le_cos y]) x hx
      linarith
    · exact sin_le_self_of_nonneg hx
  · have hpos : 0 ≤ -x := by linarith
    have h1 := sin_le_self_of_nonneg hpos
    have h2 := nonneg_of_deriv_nonneg_from_zero
      (f := fun y => y + Real.sin y) (f' := fun y => 1 + Real.cos y)
      (fun y _ => (hasDerivAt_id' y).add (Real.hasDerivAt_sin y))
      (by simp) (fun y _ => by linarith [Real.neg_one_le_cos y]) (-x) hpos
    rw [Real.sin_neg] at h1 h2
    rw [abs_of_nonpos hx, abs_le]
    constructor <;> linarith

lemma one_sub_cos_le_half_sq (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  suffices h : ∀ y ≥ 0, 0 ≤ y ^ 2 / 2 - (1 - Real.cos y) by
    rcases le_total 0 x with hx | hx
    · linarith [h x hx]
    · have := h (-x) (by linarith)
      rw [Real.cos_neg] at this
      nlinarith
  apply nonneg_of_deriv_nonneg_from_zero (f' := fun y => y - Real.sin y)
  · intro y _
    have hd1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) y y := by
      have := (hasDerivAt_pow 2 y).div_const 2
      convert this using 1; ring
    have hd2 : HasDerivAt (fun t : ℝ => 1 - Real.cos t) (Real.sin y) y := by
      convert (hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y) using 1; ring
    exact hd1.sub hd2
  · simp
  · intro y hy; linarith [sin_le_self_of_nonneg hy]

lemma cos_ge_one_sub_half_sq (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  linarith [one_sub_cos_le_half_sq x]

lemma sin_ge_sub_cube_div_six {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg_from_zero
    (f := fun y => Real.sin y - (y - y ^ 3 / 6))
    (f' := fun y => Real.cos y - (1 - y ^ 2 / 2))
    (fun y _ => by
      have hd1 := Real.hasDerivAt_sin y
      have hd2 : HasDerivAt (fun t : ℝ => t - t ^ 3 / 6) (1 - y ^ 2 / 2) y := by
        have hp := (hasDerivAt_pow 3 y).div_const 6
        convert (hasDerivAt_id' y).sub hp using 1; norm_num; ring
      exact hd1.sub hd2)
    (by simp)
    (fun y _ => by linarith [cos_ge_one_sub_half_sq y])
    x hx
  linarith

lemma cos_le_one_sub_half_sq_add_fourth {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_deriv_nonneg_from_zero
    (f := fun y => (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y)
    (f' := fun y => Real.sin y - (y - y ^ 3 / 6))
    (fun y _ => by
      have hd1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / 2 + t ^ 4 / 24) (-y + y ^ 3 / 6) y := by
        have h2 := (hasDerivAt_pow 2 y).div_const 2
        have h4 := (hasDerivAt_pow 4 y).div_const 24
        convert ((hasDerivAt_const y (1 : ℝ)).sub h2).add h4 using 1; norm_num; ring
      convert hd1.sub (Real.hasDerivAt_cos y) using 1; ring)
    (by simp)
    (fun y hy => by linarith [sin_ge_sub_cube_div_six hy])
    x hx
  linarith

lemma sin_le_s5Up {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ s5Up x := by
  have h := nonneg_of_deriv_nonneg_from_zero
    (f := fun y => s5Up y - Real.sin y)
    (f' := fun y => (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y)
    (fun y _ => by
      have hd1 : HasDerivAt s5Up (1 - y ^ 2 / 2 + y ^ 4 / 24) y := by
        unfold s5Up
        have h3 := (hasDerivAt_pow 3 y).div_const 6
        have h5 := (hasDerivAt_pow 5 y).div_const 120
        convert ((hasDerivAt_id' y).sub h3).add h5 using 1; norm_num; ring
      exact hd1.sub (Real.hasDerivAt_sin y))
    (by simp [s5Up])
    (fun y hy => by linarith [cos_le_one_sub_half_sq_add_fourth hy])
    x hx
  linarith

lemma c6Lo_le_cos {x : ℝ} (hx : 0 ≤ x) : c6Lo x ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg_from_zero
    (f := fun y => Real.cos y - c6Lo y)
    (f' := fun y => s5Up y - Real.sin y)
    (fun y _ => by
      have hd2 : HasDerivAt c6Lo (-s5Up y) y := by
        unfold c6Lo s5Up
        have h2 := (hasDerivAt_pow 2 y).div_const 2
        have h4 := (hasDerivAt_pow 4 y).div_const 24
        have h6 := (hasDerivAt_pow 6 y).div_const 720
        convert (((hasDerivAt_const y (1 : ℝ)).sub h2).add h4).sub h6 using 1; norm_num; ring
      convert (Real.hasDerivAt_cos y).sub hd2 using 1; ring)
    (by simp [c6Lo])
    (fun y hy => by linarith [sin_le_s5Up hy])
    x hx
  linarith

lemma s7_le_sin {x : ℝ} (hx : 0 ≤ x) : s7 x ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg_from_zero
    (f := fun y => Real.sin y - s7 y)
    (f' := fun y => Real.cos y - c6Lo y)
    (fun y _ => by
      have hd2 : HasDerivAt s7 (c6Lo y) y := by
        unfold s7 c6Lo
        have h3 := (hasDerivAt_pow 3 y).div_const 6
        have h5 := (hasDerivAt_pow 5 y).div_const 120
        have h7 := (hasDerivAt_pow 7 y).div_const 5040
        convert (((hasDerivAt_id' y).sub h3).add h5).sub h7 using 1; norm_num; ring
      exact (Real.hasDerivAt_sin y).sub hd2)
    (by simp [s7])
    (fun y hy => by linarith [c6Lo_le_cos hy])
    x hx
  linarith

lemma abs_sub_sin_le (v : ℝ) : |v - Real.sin v| ≤ |v| ^ 3 / 6 := by
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv, abs_of_nonneg (by linarith [sin_le_self_of_nonneg hv])]
    linarith [sin_ge_sub_cube_div_six hv]
  · have hpos : 0 ≤ -v := by linarith
    have h1 := sin_le_self_of_nonneg hpos
    have h2 := sin_ge_sub_cube_div_six hpos
    rw [Real.sin_neg] at h1 h2
    rw [abs_of_nonpos hv, abs_of_nonpos (by linarith)]
    nlinarith

lemma abs_sin_sub_mul_cos_le (v : ℝ) : |Real.sin v - v * Real.cos v| ≤ |v| ^ 3 / 3 := by
  suffices h : ∀ y ≥ 0, -(y ^ 3 / 3) ≤ Real.sin y - y * Real.cos y ∧
      Real.sin y - y * Real.cos y ≤ y ^ 3 / 3 by
    rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv, abs_le]; exact h v hv
    · obtain ⟨h1, h2⟩ := h (-v) (by linarith)
      rw [Real.sin_neg, Real.cos_neg] at h1 h2
      rw [abs_of_nonpos hv, abs_le]; constructor <;> nlinarith
  intro y hy
  have hd_core : ∀ t : ℝ, HasDerivAt (fun z => Real.sin z - z * Real.cos z) (t * Real.sin t) t := by
    intro t
    have hmul := (hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)
    convert (Real.hasDerivAt_sin t).sub hmul using 1; ring
  have hd_cube : ∀ t : ℝ, HasDerivAt (fun z => z ^ 3 / 3) (t ^ 2) t := by
    intro t
    have := (hasDerivAt_pow 3 t).div_const 3
    convert this using 1; ring
  constructor
  · have hlo := nonneg_of_deriv_nonneg_from_zero
      (f := fun z => z ^ 3 / 3 + (Real.sin z - z * Real.cos z))
      (f' := fun z => z ^ 2 + z * Real.sin z)
      (fun t _ => (hd_cube t).add (hd_core t))
      (by simp)
      (fun t ht => by
        have hst : -t ≤ Real.sin t := by
          have := (abs_le.mp (abs_sin_le_abs t)).1
          rw [abs_of_nonneg ht] at this; exact this
        nlinarith)
      y hy
    linarith
  · have hhi := nonneg_of_deriv_nonneg_from_zero
      (f := fun z => z ^ 3 / 3 - (Real.sin z - z * Real.cos z))
      (f' := fun z => z ^ 2 - z * Real.sin z)
      (fun t _ => (hd_cube t).sub (hd_core t))
      (by simp)
      (fun t ht => by
        have hst := sin_le_self_of_nonneg ht
        nlinarith)
      y hy
    linarith

lemma abs_sin_sub_mul_cos_sub_cube_le (v : ℝ) :
    |Real.sin v - v * Real.cos v - v ^ 3 / 3| ≤ |v| ^ 5 / 30 := by
  suffices h : ∀ y ≥ 0, -(y ^ 5 / 30) ≤ Real.sin y - y * Real.cos y - y ^ 3 / 3 ∧
      Real.sin y - y * Real.cos y - y ^ 3 / 3 ≤ y ^ 5 / 30 by
    rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv, abs_le]; exact h v hv
    · obtain ⟨h1, h2⟩ := h (-v) (by linarith)
      rw [Real.sin_neg, Real.cos_neg] at h1 h2
      rw [abs_of_nonpos hv, abs_le]; constructor <;> nlinarith
  intro y hy
  have hd_f : ∀ t : ℝ,
      HasDerivAt (fun z => Real.sin z - z * Real.cos z - z ^ 3 / 3) (t * (Real.sin t - t)) t := by
    intro t
    have hmul := (hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)
    have h3 := (hasDerivAt_pow 3 t).div_const 3
    convert ((Real.hasDerivAt_sin t).sub hmul).sub h3 using 1; norm_num; ring
  have hd_5 : ∀ t : ℝ, HasDerivAt (fun z => z ^ 5 / 30) (t ^ 4 / 6) t := by
    intro t
    have := (hasDerivAt_pow 5 t).div_const 30
    convert this using 1; ring
  constructor
  · have hlo := nonneg_of_deriv_nonneg_from_zero
      (f := fun z => z ^ 5 / 30 + (Real.sin z - z * Real.cos z - z ^ 3 / 3))
      (f' := fun z => z ^ 4 / 6 + z * (Real.sin z - z))
      (fun t _ => (hd_5 t).add (hd_f t))
      (by simp)
      (fun t ht => by
        have hst := sin_ge_sub_cube_div_six ht
        nlinarith)
      y hy
    linarith
  · have hhi := nonneg_of_deriv_nonneg_from_zero
      (f := fun z => z ^ 5 / 30 - (Real.sin z - z * Real.cos z - z ^ 3 / 3))
      (f' := fun z => z ^ 4 / 6 - z * (Real.sin z - z))
      (fun t _ => (hd_5 t).sub (hd_f t))
      (by simp)
      (fun t ht => by
        have hst := sin_le_self_of_nonneg ht
        have h4 : 0 ≤ t ^ 4 / 6 := by positivity
        nlinarith)
      y hy
    linarith

lemma mul_sin_nonneg_and_le_sq {v : ℝ} (hv : |v| ≤ Real.pi) :
    0 ≤ v * Real.sin v ∧ v * Real.sin v ≤ v ^ 2 := by
  constructor
  · rcases le_total 0 v with h | h
    · exact mul_nonneg h (Real.sin_nonneg_of_nonneg_of_le_pi h (by rw [abs_of_nonneg h] at hv; exact hv))
    · have hpos : 0 ≤ -v := by linarith
      have hle : -v ≤ Real.pi := by rw [abs_of_nonpos h] at hv; exact hv
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi hpos hle
      rw [Real.sin_neg] at hs
      nlinarith
  · have h := abs_sin_le_abs v
    have h1 : |v * Real.sin v| = |v| * |Real.sin v| := abs_mul v (Real.sin v)
    have h2 : |v * Real.sin v| ≤ |v| * |v| := by
      rw [h1]; exact mul_le_mul_of_nonneg_left h (abs_nonneg v)
    have h3 : |v| * |v| = v ^ 2 := by rw [← sq_abs, sq]
    exact le_trans (le_abs_self _) (h3 ▸ h2)

lemma mul_sin_ge_sq_sub_fourth (v : ℝ) : v ^ 2 - v ^ 4 / 6 ≤ v * Real.sin v := by
  rcases le_total 0 v with hv | hv
  · have h := sin_ge_sub_cube_div_six hv
    nlinarith
  · have h := sin_ge_sub_cube_div_six (x := -v) (by linarith)
    rw [Real.sin_neg] at h
    nlinarith

/-- On `[0, π/2]`, `sin z / z` is antitone (concavity of `sin`), so for `0 ≤ u ≤ h ≤ π/2`,
`u * sin h ≤ h * sin u`. -/
lemma mul_sin_ge_of_concave {u h : ℝ} (hu : 0 ≤ u) (huh : u ≤ h) (hh : h ≤ Real.pi / 2) :
    u * Real.sin h ≤ h * Real.sin u := by
  -- Show f(t) = t * sin u - u * sin t ≥ 0 on [u, h] by showing g(t) = sin t / t?
  -- Even simpler: f(t) = sin t - (sin h / h) * t is concave on [0, h] with f(0) = f(h) = 0!
  -- Wait: direct derivative proof of `t * cos t ≤ sin t` on `[0, π/2]`!
  -- Actually `d/dt (t * sin u - u * sin t)` doesn't have constant sign.
  -- Instead, `g(t) = Real.sin t / t` has derivative `(t cos t - sin t)/t^2 ≤ 0` on `(0, π/2]`!
  rcases eq_or_lt_of_le hu with rfl | hupos
  · simp
  have hhpos : 0 < h := lt_of_lt_of_le hupos huh
  have hcos_le : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2), t * Real.cos t ≤ Real.sin t := by
    intro t ht
    have hmono : MonotoneOn (fun z => Real.sin z - z * Real.cos z) (Set.Icc 0 (Real.pi / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      · fun_prop
      · exact fun z _ => (by fun_prop : DifferentiableAt ℝ (fun w => Real.sin w - w * Real.cos w) z).differentiableWithinAt
      · intro z hz
        have hz' := interior_subset hz
        have hd : HasDerivAt (fun w => Real.sin w - w * Real.cos w) (z * Real.sin z) z := by
          have hm := (hasDerivAt_id' z).mul (Real.hasDerivAt_cos z)
          convert (Real.hasDerivAt_sin z).sub hm using 1; ring
        rw [hd.deriv]
        have hz0 : 0 ≤ z := hz'.1
        have hzpi : z ≤ Real.pi := by linarith [hz'.2, Real.pi_pos]
        exact mul_nonneg hz0 (Real.sin_nonneg_of_nonneg_of_le_pi hz0 hzpi)
    have h0 := hmono ⟨le_refl 0, by linarith [Real.pi_pos]⟩ ht ht.1
    simp at h0; linarith
  have hanti : AntitoneOn (fun t : ℝ => Real.sin t / t) (Set.Icc u h) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc u h)
    · intro t ht
      have htpos : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hupos ht.1)
      exact ((Real.continuous_sin.continuousAt).div continuousAt_id htpos).continuousWithinAt
    · intro t ht
      have ht' := interior_subset ht
      have htpos : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hupos ht'.1)
      exact ((Real.hasDerivAt_sin t).div (hasDerivAt_id' t) htpos).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      have htpos : 0 < t := lt_of_lt_of_le hupos ht'.1
      have hd : HasDerivAt (fun w : ℝ => Real.sin w / w)
          ((Real.cos t * t - Real.sin t * 1) / t ^ 2) t :=
        (Real.hasDerivAt_sin t).div (hasDerivAt_id' t) (ne_of_gt htpos)
      rw [hd.deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg t)
      have hc := hcos_le t ⟨le_of_lt htpos, le_trans ht'.2 hh⟩
      linarith
  have hle := hanti ⟨le_refl u, huh⟩ ⟨huh, le_refl h⟩ huh
  rw [div_le_div_iff₀ hhpos hupos] at hle
  linarith

lemma pi_div_four_lt : Real.pi / 4 < (3927 : ℝ) / 5000 := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  linarith

lemma sqrt_two_lt : Real.sqrt 2 < (14143 : ℝ) / 10000 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

end KuramotoSync.TrigBounds
