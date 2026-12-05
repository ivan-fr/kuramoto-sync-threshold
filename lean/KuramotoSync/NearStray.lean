import KuramotoSync.NearMain
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Near-Region Part 3: Stray-Cluster Folding, Taylor Bound & AM-GM Absorption

Completes the analytic Near-Region contradiction (`near_case_impossible` and
`near_region_impossible`):
1. Elementary second-order Taylor upper bound (`taylor_second_order_le`).
2. Exact torque correction `(W_1, W_3) ↦ (W̃_1, W̃_3) ∈ [0, M_{o,t}]^2`.
3. Per-stray folding into `p ∈ [h - α, π/4]` with parity-preserving orientation,
   exact `L_j(0), L_j'(0), |L_j''(t)| ≤ 2 K_val` bounds, and invocation of
   `NearChecker.checkStrayTree_sound`.
4. Cauchy-Schwarz + AM-GM absorption (`4 B' E' ≥ S*`) yielding `Q(f) ≤ -d_c D_4 < 0`,
   contradicting `LinearlyStable`!
-/

open scoped BigOperators
open Complex

namespace KuramotoSync.NearStray

/-- Elementary second-order Taylor upper bound proved purely from `monotoneOn_of_deriv_nonneg`:
if `L` has continuous derivatives `L', L''` on `[-Th, Th]` and `L''(s) ≤ 2 K` on `[-Th, Th]`,
then `L(t) ≤ L(0) + L'(0) * t + K * t^2` for all `|t| ≤ Th`. -/
lemma taylor_second_order_le {L L' L'' : ℝ → ℝ} {Th K : ℝ} (hTh : 0 ≤ Th)
    (hL : ∀ s ∈ Set.Icc (-Th) Th, HasDerivAt L (L' s) s)
    (hL' : ∀ s ∈ Set.Icc (-Th) Th, HasDerivAt L' (L'' s) s)
    (hbound : ∀ s ∈ Set.Icc (-Th) Th, L'' s ≤ 2 * K) :
    ∀ t : ℝ, |t| ≤ Th → L t ≤ L 0 + L' 0 * t + K * t ^ 2 := by
  intro t ht
  have hmem : ∀ s : ℝ, |s| ≤ Th → s ∈ Set.Icc (-Th) Th := fun s hs => abs_le.mp hs
  -- Define remainder h(s) = L 0 + L' 0 * s + K * s^2 - L s; h 0 = 0, h' 0 = 0, h'' s = 2 K - L'' s ≥ 0!
  let h : ℝ → ℝ := fun s => L 0 + L' 0 * s + K * s ^ 2 - L s
  let h' : ℝ → ℝ := fun s => L' 0 + 2 * K * s - L' s
  have hh : ∀ s ∈ Set.Icc (-Th) Th, HasDerivAt h (h' s) s := by
    intro s hs
    have h1 : HasDerivAt (fun x => L 0 + L' 0 * x + K * x ^ 2) (L' 0 + 2 * K * s) s := by
      have ha := (hasDerivAt_const s (L 0)).add ((hasDerivAt_id s).const_mul (L' 0))
      have hb := (hasDerivAt_pow 2 s).const_mul K
      have hab := ha.add hb
      have hfun : ((fun _ => L 0) + (fun y => L' 0 * id y)) + (fun y => K * y ^ 2) =
          (fun x => L 0 + L' 0 * x + K * x ^ 2) := by funext x; simp
      rw [hfun] at hab
      convert hab using 1; norm_num; ring
    exact h1.sub (hL s hs)
  have hh' : ∀ s ∈ Set.Icc (-Th) Th, HasDerivAt h' (2 * K - L'' s) s := by
    intro s hs
    have h1 : HasDerivAt (fun x => L' 0 + 2 * K * x) (2 * K) s := by
      have ha := (hasDerivAt_const s (L' 0)).add ((hasDerivAt_id s).const_mul (2 * K))
      have hfun : (fun _ => L' 0) + (fun y => 2 * K * id y) = (fun x => L' 0 + 2 * K * x) := by funext x; simp
      rw [hfun] at ha
      convert ha using 1; norm_num
    exact h1.sub (hL' s hs)
  have hh'_mono : MonotoneOn h' (Set.Icc (-Th) Th) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (-Th) Th)
    · exact fun s hs => (hh' s hs).continuousAt.continuousWithinAt
    · intro s hs; rw [interior_Icc] at hs
      exact (hh' s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs
      have hss : s ∈ Set.Icc (-Th) Th := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
      rw [(hh' s hss).deriv]; linarith [hbound s hss]
  have hh'0 : h' 0 = 0 := by simp [h']
  have hh0 : h 0 = 0 := by simp [h]
  rcases le_total 0 t with ht0 | ht0
  · have htU : t ≤ Th := (abs_le.mp ht).2
    have hmono : MonotoneOn h (Set.Icc 0 Th) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 Th)
      · exact fun s hs => (hh s ⟨by linarith [hs.1], hs.2⟩).continuousAt.continuousWithinAt
      · intro s hs; rw [interior_Icc] at hs
        exact (hh s ⟨by linarith [hs.1], le_of_lt hs.2⟩).differentiableAt.differentiableWithinAt
      · intro s hs; rw [interior_Icc] at hs
        have hss : s ∈ Set.Icc (-Th) Th := ⟨by linarith [hs.1], le_of_lt hs.2⟩
        rw [(hh s hss).deriv, ← hh'0]
        exact hh'_mono ⟨by linarith, hTh⟩ hss (le_of_lt hs.1)
    have := hmono ⟨le_refl 0, hTh⟩ ⟨ht0, htU⟩ ht0
    simp only [h, hh0] at this; linarith
  · have htL : -Th ≤ t := (abs_le.mp ht).1
    have hanti : AntitoneOn h (Set.Icc (-Th) 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc (-Th) 0)
      · exact fun s hs => (hh s ⟨hs.1, by linarith [hs.2]⟩).continuousAt.continuousWithinAt
      · intro s hs; rw [interior_Icc] at hs
        exact (hh s ⟨le_of_lt hs.1, by linarith [hs.2]⟩).differentiableAt.differentiableWithinAt
      · intro s hs; rw [interior_Icc] at hs
        have hss : s ∈ Set.Icc (-Th) Th := ⟨le_of_lt hs.1, by linarith [hs.2]⟩
        rw [(hh s hss).deriv, ← hh'0]
        exact hh'_mono hss ⟨by linarith, hTh⟩ (le_of_lt hs.2)
    have := hanti ⟨htL, ht0⟩ ⟨by linarith, le_refl 0⟩ ht0
    simp only [h, hh0] at this; linarith

/-- Exact 1D torque correction within `[0, Mot]^2`:
given `W1, W3 ∈ [0, Mot]` and target `y ∈ [-Mot, Mot]`, constructs `W1', W3' ∈ [0, Mot]`
with `W1' - W3' = y` and `|W1' - W1| + |W3' - W3| = |y - (W1 - W3)|`. -/
lemma torque_correction_exists {W1 W3 Mot y : ℝ}
    (h1_lo : 0 ≤ W1) (h1_hi : W1 ≤ Mot) (h3_lo : 0 ≤ W3) (h3_hi : W3 ≤ Mot)
    (hy_lo : -Mot ≤ y) (hy_hi : y ≤ Mot) :
    ∃ W1' W3' : ℝ, 0 ≤ W1' ∧ W1' ≤ Mot ∧ 0 ≤ W3' ∧ W3' ≤ Mot ∧
      W1' - W3' = y ∧ |W1' - W1| + |W3' - W3| = |y - (W1 - W3)| := by
  let δ := y - (W1 - W3)
  rcases le_total 0 δ with hδ | hδ
  · let d1 := min δ (Mot - W1)
    let d3 := δ - d1
    refine ⟨W1 + d1, W3 - d3, ?_, ?_, ?_, ?_, by simp only [d3, δ]; ring, ?_⟩
    · have : 0 ≤ d1 := le_min hδ (by linarith)
      linarith
    · linarith [min_le_right δ (Mot - W1)]
    · have : d3 ≤ W3 := by
        simp only [d3, d1]
        rcases le_total δ (Mot - W1) with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; simp only [δ]; linarith
      linarith
    · have : 0 ≤ d3 := by simp only [d3, d1]; linarith [min_le_left δ (Mot - W1)]
      linarith
    · have hd1 : 0 ≤ d1 := le_min hδ (by linarith)
      have hd3 : 0 ≤ d3 := by simp only [d3, d1]; linarith [min_le_left δ (Mot - W1)]
      rw [show W1 + d1 - W1 = d1 by ring, show W3 - d3 - W3 = -d3 by ring,
          abs_of_nonneg hd1, abs_neg, abs_of_nonneg hd3, abs_of_nonneg hδ]
      simp only [d3]; ring
  · let d3 := min (-δ) (Mot - W3)
    let d1 := -δ - d3
    refine ⟨W1 - d1, W3 + d3, ?_, ?_, ?_, ?_, by simp only [d1, δ]; ring, ?_⟩
    · have : d1 ≤ W1 := by
        simp only [d1, d3]
        rcases le_total (-δ) (Mot - W3) with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; simp only [δ]; linarith
      linarith
    · have : 0 ≤ d1 := by simp only [d1, d3]; linarith [min_le_left (-δ) (Mot - W3)]
      linarith
    · have : 0 ≤ d3 := le_min (by linarith) (by linarith)
      linarith
    · linarith [min_le_right (-δ) (Mot - W3)]
    · have hd3 : 0 ≤ d3 := le_min (by linarith) (by linarith)
      have hd1 : 0 ≤ d1 := by simp only [d1, d3]; linarith [min_le_left (-δ) (Mot - W3)]
      rw [show W1 - d1 - W1 = -d1 by ring, show W3 + d3 - W3 = d3 by ring,
          abs_neg, abs_of_nonneg hd1, abs_of_nonneg hd3, abs_of_nonpos hδ]
      simp only [d1]; ring

set_option maxHeartbeats 800000 in
/-- Exact second-derivative bound `|L_j''(t)| ≤ 2 K_val` for a folded Rhombus main-stray edge
`L_j(t) = 2 cos(j π/2 + t - p) ‖z_e - f_j(t)‖^2 + 4 gVir(t) sin(j π/2 + t - p)`. -/
lemma stray_edge_taylor_bound {af bf k ell0 ell1 Th p : ℝ} {ze : ℂ}
    (haf : 0 < af) (hbf : 0 < bf) (hk : 0 < k) (hTh : 0 ≤ Th) (h2Th2 : 2 * Th ^ 2 < 1)
    (hl0_eq : ell0 = -(1 + k ^ 2 / (2 * bf ^ 2)) / af)
    (hl1_eq : ell1 = -(1 + k ^ 2 / (2 * af ^ 2)) / bf)
    (hl0_neg : ell0 < 0) (hl1_neg : ell1 < 0)
    (hl0_Th : ell0 ^ 2 * Th ^ 2 ≤ 2) (hl1_Th : ell1 ^ 2 * Th ^ 2 ≤ 2)
    (hze_norm : ‖ze‖ ≤ max af bf)
    (j : Fin 4) :
    let pMax := max af bf
    let ellMax := max (-ell0) (-ell1)
    let kMax := max (k / af) (k / bf)
    let fpMax := kMax + 2 * ellMax * Th
    let d1 := 4 * pMax * fpMax
    let d2 := 2 * fpMax ^ 2 + 8 * pMax * ellMax
    let Kval := 4 * pMax ^ 2 + 4 + 10 * Th + 2 * d1 + d2
    let L : ℝ → ℝ := fun t =>
      2 * Real.cos ((j.val : ℝ) * (Real.pi / 2) + t - p) * ‖ze - NearMain.fMain af bf k ell0 ell1 j t‖ ^ 2 +
      4 * NearMain.gVir t * Real.sin ((j.val : ℝ) * (Real.pi / 2) + t - p)
    -- Exact derivative at t = 0:
    let c := Real.cos p; let s := Real.sin p; let chi := ze.re; let psi := ze.im; let Re2 := ‖ze‖ ^ 2
    let L'0 : ℝ := match j with
      | 0 => 2 * s * (af ^ 2 + Re2 - 2) - 4 * af * chi * s - 4 * (k / bf) * c * psi
      | 1 => -2 * c * (bf ^ 2 + Re2 - 2) + 4 * bf * c * psi + 4 * (k / af) * s * chi
      | 2 => -2 * s * (af ^ 2 + Re2 - 2) - 4 * af * chi * s - 4 * (k / bf) * c * psi
      | 3 => 2 * c * (bf ^ 2 + Re2 - 2) + 4 * bf * c * psi + 4 * (k / af) * s * chi
    ∀ t : ℝ, |t| ≤ Th → L t ≤ L 0 + L'0 * t + Kval * t ^ 2 := by
  intro pMax ellMax kMax fpMax d1 d2 Kval L c s chi psi Re2 L'0 t ht
  -- Express f_j(t) = (rx t, ry t) explicitly as real polynomials of degree ≤ 2!
  let rx : ℝ → ℝ := fun x => match j with
    | 0 => af + ell0 * x ^ 2 | 1 => -(k / af) * x | 2 => -(af + ell0 * x ^ 2) | 3 => (k / af) * x
  let ry : ℝ → ℝ := fun x => match j with
    | 0 => (k / bf) * x | 1 => bf + ell1 * x ^ 2 | 2 => -(k / bf) * x | 3 => -(bf + ell1 * x ^ 2)
  let rx' : ℝ → ℝ := fun x => match j with
    | 0 => 2 * ell0 * x | 1 => -(k / af) | 2 => -(2 * ell0 * x) | 3 => k / af
  let ry' : ℝ → ℝ := fun x => match j with
    | 0 => k / bf | 1 => 2 * ell1 * x | 2 => -(k / bf) | 3 => -(2 * ell1 * x)
  let rx'' : ℝ → ℝ := fun _ => match j with
    | 0 => 2 * ell0 | 1 => 0 | 2 => -(2 * ell0) | 3 => 0
  let ry'' : ℝ → ℝ := fun _ => match j with
    | 0 => 0 | 1 => 2 * ell1 | 2 => 0 | 3 => -(2 * ell1)
  let Dj : ℝ → ℝ := fun x => (chi - rx x) ^ 2 + (psi - ry x) ^ 2
  let Dj' : ℝ → ℝ := fun x => -2 * (chi - rx x) * rx' x - 2 * (psi - ry x) * ry' x
  let Dj'' : ℝ → ℝ := fun x => 2 * (rx' x ^ 2 + ry' x ^ 2) - 2 * (chi - rx x) * rx'' x - 2 * (psi - ry x) * ry'' x
  let ang : ℝ → ℝ := fun x => (j.val : ℝ) * (Real.pi / 2) + x - p
  let L' : ℝ → ℝ := fun x =>
    -2 * Real.sin (ang x) * Dj x + 2 * Real.cos (ang x) * Dj' x +
    4 * (1 - 2 * x ^ 2) * Real.sin (ang x) + 4 * NearMain.gVir x * Real.cos (ang x)
  let L'' : ℝ → ℝ := fun x =>
    -2 * Real.cos (ang x) * Dj x - 4 * Real.sin (ang x) * Dj' x + 2 * Real.cos (ang x) * Dj'' x -
    16 * x * Real.sin (ang x) + 8 * (1 - 2 * x ^ 2) * Real.cos (ang x) - 4 * NearMain.gVir x * Real.sin (ang x)
  have hDj_eq : ∀ x, ‖ze - NearMain.fMain af bf k ell0 ell1 j x‖ ^ 2 = Dj x := by
    intro x; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    fin_cases j <;> simp only [Dj, rx, ry, NearMain.fMain, NearMain.F0, NearMain.F1, chi, psi,
      Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  have hL_eq : ∀ x, L x = 2 * Real.cos (ang x) * Dj x + 4 * NearMain.gVir x * Real.sin (ang x) := fun x => by
    simp only [L, ang, hDj_eq]
  have hrx : ∀ x, HasDerivAt rx (rx' x) x := fun x => by
    have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := (by decide : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) j
    rcases hj4 with rfl | rfl | rfl | rfl
    · have h1 := (hasDerivAt_const x af).add ((hasDerivAt_pow 2 x).const_mul ell0)
      have hfun : (fun _ => af) + (fun y => ell0 * y ^ 2) = rx := by funext z; simp [rx]
      rw [hfun] at h1; convert h1 using 1; simp only [rx']; norm_num; ring
    · have h1 := (hasDerivAt_id x).const_mul (-(k / af))
      have hfun : (fun y => -(k / af) * id y) = rx := by funext z; simp [rx]
      rw [hfun] at h1; convert h1 using 1; simp only [rx']; ring
    · have h1 := ((hasDerivAt_const x af).add ((hasDerivAt_pow 2 x).const_mul ell0)).neg
      have hfun : -((fun _ => af) + (fun y => ell0 * y ^ 2)) = rx := by funext z; simp [rx]
      rw [hfun] at h1; convert h1 using 1; simp only [rx']; norm_num; ring
    · have h1 := (hasDerivAt_id x).const_mul (k / af)
      have hfun : (fun y => k / af * id y) = rx := by funext z; simp [rx]
      rw [hfun] at h1; convert h1 using 1; simp only [rx']; ring
  have hry : ∀ x, HasDerivAt ry (ry' x) x := fun x => by
    have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := (by decide : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) j
    rcases hj4 with rfl | rfl | rfl | rfl
    · have h1 := (hasDerivAt_id x).const_mul (k / bf)
      have hfun : (fun y => k / bf * id y) = ry := by funext z; simp [ry]
      rw [hfun] at h1; convert h1 using 1; simp only [ry']; ring
    · have h1 := (hasDerivAt_const x bf).add ((hasDerivAt_pow 2 x).const_mul ell1)
      have hfun : (fun _ => bf) + (fun y => ell1 * y ^ 2) = ry := by funext z; simp [ry]
      rw [hfun] at h1; convert h1 using 1; simp only [ry']; norm_num; ring
    · have h1 := (hasDerivAt_id x).const_mul (-(k / bf))
      have hfun : (fun y => -(k / bf) * id y) = ry := by funext z; simp [ry]
      rw [hfun] at h1; convert h1 using 1; simp only [ry']; ring
    · have h1 := ((hasDerivAt_const x bf).add ((hasDerivAt_pow 2 x).const_mul ell1)).neg
      have hfun : -((fun _ => bf) + (fun y => ell1 * y ^ 2)) = ry := by funext z; simp [ry]
      rw [hfun] at h1; convert h1 using 1; simp only [ry']; norm_num; ring
  have hrx' : ∀ x, HasDerivAt rx' (rx'' x) x := fun x => by
    have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := (by decide : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) j
    rcases hj4 with rfl | rfl | rfl | rfl
    · have h1 := (hasDerivAt_id x).const_mul (2 * ell0)
      have hfun : (fun y => 2 * ell0 * id y) = rx' := by funext z; simp [rx']
      rw [hfun] at h1; convert h1 using 1; simp only [rx'']; ring
    · exact hasDerivAt_const x _
    · have h1 := ((hasDerivAt_id x).const_mul (2 * ell0)).neg
      have hfun : -(fun y => 2 * ell0 * id y) = rx' := by funext z; simp [rx']
      rw [hfun] at h1; convert h1 using 1; simp only [rx'']; ring
    · exact hasDerivAt_const x _
  have hry' : ∀ x, HasDerivAt ry' (ry'' x) x := fun x => by
    have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := (by decide : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) j
    rcases hj4 with rfl | rfl | rfl | rfl
    · exact hasDerivAt_const x _
    · have h1 := (hasDerivAt_id x).const_mul (2 * ell1)
      have hfun : (fun y => 2 * ell1 * id y) = ry' := by funext z; simp [ry']
      rw [hfun] at h1; convert h1 using 1; simp only [ry'']; ring
    · exact hasDerivAt_const x _
    · have h1 := ((hasDerivAt_id x).const_mul (2 * ell1)).neg
      have hfun : -(fun y => 2 * ell1 * id y) = ry' := by funext z; simp [ry']
      rw [hfun] at h1; convert h1 using 1; simp only [ry'']; ring
  have hDj_d : ∀ x, HasDerivAt Dj (Dj' x) x := fun x => by
    have h1 := ((hasDerivAt_const x chi).sub (hrx x)).pow 2
    have h2 := ((hasDerivAt_const x psi).sub (hry x)).pow 2
    have h12 := h1.add h2
    have hfun : ((fun _ => chi) - rx) ^ 2 + ((fun _ => psi) - ry) ^ 2 = Dj := by funext z; simp [Dj]
    rw [hfun] at h12
    convert h12 using 1; simp only [Dj']; norm_num; ring
  have hDj'_d : ∀ x, HasDerivAt Dj' (Dj'' x) x := fun x => by
    have h1 := (((hasDerivAt_const x chi).sub (hrx x)).const_mul (-2)).mul (hrx' x)
    have h2 := (((hasDerivAt_const x psi).sub (hry x)).const_mul 2).mul (hry' x)
    have h12 := h1.sub h2
    have hfun : (fun y : ℝ => -2 * (((fun _ : ℝ => chi) - rx) y)) * rx' -
        (fun y : ℝ => 2 * (((fun _ : ℝ => psi) - ry) y)) * ry' = Dj' := by
      funext z; simp [Dj']
    rw [hfun] at h12
    convert h12 using 1; simp only [Dj'', Pi.sub_apply]; ring
  have hang_d : ∀ x, HasDerivAt ang 1 x := fun x => by
    have h1 := ((hasDerivAt_const x ((j.val : ℝ) * (Real.pi / 2))).add (hasDerivAt_id x)).sub_const p
    have hfun : (fun y : ℝ => ((fun _ : ℝ => (j.val : ℝ) * (Real.pi / 2)) + (id : ℝ → ℝ)) y - p) = ang := by
      funext z; simp [ang]
    rw [hfun] at h1
    convert h1 using 1; norm_num
  have hg_d : ∀ x, HasDerivAt NearMain.gVir (1 - 2 * x ^ 2) x := fun x => by
    have h1 := (hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).const_mul (2 / 3 : ℝ))
    have hfun : (id - fun y : ℝ => (2 / 3 : ℝ) * y ^ 3) = NearMain.gVir := by funext z; simp [NearMain.gVir]
    rw [hfun] at h1
    convert h1 using 1; norm_num; ring
  have hg'_d : ∀ x, HasDerivAt (fun z : ℝ => 1 - 2 * z ^ 2) (-4 * x) x := fun x => by
    have h1 := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).const_mul 2)
    have hfun : ((fun _ : ℝ => (1 : ℝ)) - fun y : ℝ => 2 * y ^ 2) = (fun z : ℝ => 1 - 2 * z ^ 2) := by funext z; simp
    rw [hfun] at h1
    convert h1 using 1; norm_num; ring
  have hL_d : ∀ x, HasDerivAt L (L' x) x := fun x => by
    have h1 : HasDerivAt (fun z => 2 * Real.cos (ang z) * Dj z)
        (-2 * Real.sin (ang x) * Dj x + 2 * Real.cos (ang x) * Dj' x) x := by
      have hc := ((Real.hasDerivAt_cos (ang x)).comp x (hang_d x)).const_mul 2
      have hm := hc.mul (hDj_d x)
      have hfun : (fun y => 2 * (Real.cos ∘ ang) y) * Dj = (fun z => 2 * Real.cos (ang z) * Dj z) := by funext z; simp
      rw [hfun] at hm
      convert hm using 1; dsimp only [Function.comp_apply]; ring
    have h2 : HasDerivAt (fun z => 4 * NearMain.gVir z * Real.sin (ang z))
        (4 * (1 - 2 * x ^ 2) * Real.sin (ang x) + 4 * NearMain.gVir x * Real.cos (ang x)) x := by
      have hs := (Real.hasDerivAt_sin (ang x)).comp x (hang_d x)
      have hm := ((hg_d x).const_mul 4).mul hs
      have hfun : (fun y => 4 * NearMain.gVir y) * (Real.sin ∘ ang) = (fun z => 4 * NearMain.gVir z * Real.sin (ang z)) := by funext z; simp
      rw [hfun] at hm
      convert hm using 1; dsimp only [Function.comp_apply]; ring
    have hsum := h1.add h2
    have hfun : (fun z => 2 * Real.cos (ang z) * Dj z) + (fun z => 4 * NearMain.gVir z * Real.sin (ang z)) = L := by
      funext z; simp only [Pi.add_apply]; exact (hL_eq z).symm
    rw [hfun] at hsum
    convert hsum using 1; simp only [L']; ring
  have hL'_d : ∀ x, HasDerivAt L' (L'' x) x := fun x => by
    have hs := (Real.hasDerivAt_sin (ang x)).comp x (hang_d x)
    have hc := (Real.hasDerivAt_cos (ang x)).comp x (hang_d x)
    have h1 := (hs.const_mul (-2)).mul (hDj_d x)
    have h2 := (hc.const_mul 2).mul (hDj'_d x)
    have h3 := ((hg'_d x).const_mul 4).mul hs
    have h4 := ((hg_d x).const_mul 4).mul hc
    have hsum := ((h1.add h2).add h3).add h4
    have hfun : (((fun y => -2 * (Real.sin ∘ ang) y) * Dj + (fun y => 2 * (Real.cos ∘ ang) y) * Dj') +
        (fun y => 4 * (1 - 2 * y ^ 2)) * (Real.sin ∘ ang)) + (fun y => 4 * NearMain.gVir y) * (Real.cos ∘ ang) = L' := by
      funext z; simp [L']
    rw [hfun] at hsum
    convert hsum using 1; simp only [Function.comp_apply, L'']; ring
  -- Check L' 0 = L'0!
  have hL'0_eq : L' 0 = L'0 := by
    have hre2 : chi ^ 2 + psi ^ 2 = Re2 := by
      simp only [Re2, chi, psi, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := (by decide : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) j
    rcases hj4 with rfl | rfl | rfl | rfl
    · simp only [L', L'0, ang, Dj, Dj', rx, ry, rx', ry', NearMain.gVir, c, s]
      simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add, zero_sub, Real.sin_neg, Real.cos_neg]
      linear_combination 2 * Real.sin p * hre2
    · simp only [L', L'0, ang, Dj, Dj', rx, ry, rx', ry', NearMain.gVir, c, s]
      simp only [Fin.val_one, Nat.cast_one, one_mul, add_zero, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
      linear_combination -2 * Real.cos p * hre2
    · simp only [L', L'0, ang, Dj, Dj', rx, ry, rx', ry', NearMain.gVir, c, s]
      simp only [Fin.val_two, Nat.cast_ofNat, add_zero]
      rw [show (2 : ℝ) * (Real.pi / 2) - p = Real.pi - p by ring, Real.sin_pi_sub, Real.cos_pi_sub]
      linear_combination -2 * Real.sin p * hre2
    · simp only [L', L'0, ang, Dj, Dj', rx, ry, rx', ry', NearMain.gVir, c, s]
      have h3v : (((3 : Fin 4).val : ℝ)) = 3 := by norm_num
      rw [h3v, add_zero]
      rw [show (3 : ℝ) * (Real.pi / 2) - p = (Real.pi / 2 - p) + Real.pi by ring,
          Real.sin_add_pi, Real.cos_add_pi, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
      linear_combination 2 * Real.cos p * hre2
  -- Bound |L'' x| ≤ 2 * Kval for all x ∈ [-Th, Th]!
  have hL''_le : ∀ x ∈ Set.Icc (-Th) Th, L'' x ≤ 2 * Kval := by
    intro x hx
    have hxabs : |x| ≤ Th := abs_le.mpr hx
    have hx2 : x ^ 2 ≤ Th ^ 2 := by rw [← sq_abs x]; nlinarith only [hxabs, abs_nonneg x]
    -- Bound ‖f_j(x)‖ ≤ pMax, ‖f_j'(x)‖ ≤ fpMax, ‖f_j''(x)‖ ≤ 2 ellMax!
    have hpMax_pos : 0 < pMax := lt_of_lt_of_le haf (le_max_left _ _)
    have hellMax_pos : 0 < ellMax := lt_of_lt_of_le (by linarith only [hl0_neg]) (le_max_left _ _)
    have hf_sq : rx x ^ 2 + ry x ^ 2 ≤ pMax ^ 2 := by
      have h1 : af ≤ pMax := le_max_left _ _; have h2 : bf ≤ pMax := le_max_right _ _
      have h0_id : 2 * af * ell0 + (k / bf) ^ 2 = -2 := by rw [hl0_eq]; field_simp [ne_of_gt haf, ne_of_gt hbf]; ring
      have h1_id : 2 * bf * ell1 + (k / af) ^ 2 = -2 := by rw [hl1_eq]; field_simp [ne_of_gt haf, ne_of_gt hbf]; ring
      have hl0x : ell0 ^ 2 * x ^ 2 ≤ 2 := le_trans (mul_le_mul_of_nonneg_left hx2 (sq_nonneg ell0)) hl0_Th
      have hl1x : ell1 ^ 2 * x ^ 2 ≤ 2 := le_trans (mul_le_mul_of_nonneg_left hx2 (sq_nonneg ell1)) hl1_Th
      fin_cases j
      · simp only [rx, ry]
        have heq : (af + ell0 * x ^ 2) ^ 2 + (k / bf * x) ^ 2 = af ^ 2 - x ^ 2 * (2 - ell0 ^ 2 * x ^ 2) := by
          linear_combination x ^ 2 * h0_id
        rw [heq]; nlinarith only [hl0x, sq_nonneg x, h1, haf]
      · simp only [rx, ry]
        have heq : (-(k / af) * x) ^ 2 + (bf + ell1 * x ^ 2) ^ 2 = bf ^ 2 - x ^ 2 * (2 - ell1 ^ 2 * x ^ 2) := by
          linear_combination x ^ 2 * h1_id
        rw [heq]; nlinarith only [hl1x, sq_nonneg x, h2, hbf]
      · simp only [rx, ry]
        have heq : (-(af + ell0 * x ^ 2)) ^ 2 + (-(k / bf) * x) ^ 2 = af ^ 2 - x ^ 2 * (2 - ell0 ^ 2 * x ^ 2) := by
          linear_combination x ^ 2 * h0_id
        rw [heq]; nlinarith only [hl0x, sq_nonneg x, h1, haf]
      · simp only [rx, ry]
        have heq : (k / af * x) ^ 2 + (-(bf + ell1 * x ^ 2)) ^ 2 = bf ^ 2 - x ^ 2 * (2 - ell1 ^ 2 * x ^ 2) := by
          linear_combination x ^ 2 * h1_id
        rw [heq]; nlinarith only [hl1x, sq_nonneg x, h2, hbf]
    have hDj_le : Dj x ≤ 4 * pMax ^ 2 := by
      have hze2 : chi ^ 2 + psi ^ 2 ≤ pMax ^ 2 := by
        have : chi ^ 2 + psi ^ 2 = ‖ze‖ ^ 2 := by simp only [chi, psi, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [this]; nlinarith only [hze_norm, norm_nonneg ze, hpMax_pos]
      simp only [Dj]
      nlinarith only [hze2, hf_sq, sq_nonneg (chi + rx x), sq_nonneg (psi + ry x)]
    have hDj_nn : 0 ≤ Dj x := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hfp_sq : rx' x ^ 2 + ry' x ^ 2 ≤ fpMax ^ 2 := by
      have hk1 : k / af ≤ kMax := le_max_left _ _; have hk2 : k / bf ≤ kMax := le_max_right _ _
      have hl1 : -ell0 ≤ ellMax := le_max_left _ _; have hl2 : -ell1 ≤ ellMax := le_max_right _ _
      have hkMax_pos : 0 < kMax := lt_of_lt_of_le (div_pos hk haf) hk1
      have hprod_nn : 0 ≤ kMax * (2 * ellMax * Th) :=
        mul_nonneg (le_of_lt hkMax_pos) (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hellMax_pos)) hTh)
      have he0_sq : (2 * ell0 * x) ^ 2 ≤ (2 * ellMax * Th) ^ 2 := by
        have hab : |2 * ell0 * x| ≤ 2 * ellMax * Th := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_neg hl0_neg]
          nlinarith only [hxabs, hl1, abs_nonneg x, hellMax_pos]
        rw [← sq_abs (2 * ell0 * x)]; nlinarith only [hab, abs_nonneg (2 * ell0 * x)]
      have he1_sq : (2 * ell1 * x) ^ 2 ≤ (2 * ellMax * Th) ^ 2 := by
        have hab : |2 * ell1 * x| ≤ 2 * ellMax * Th := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_neg hl1_neg]
          nlinarith only [hxabs, hl2, abs_nonneg x, hellMax_pos]
        rw [← sq_abs (2 * ell1 * x)]; nlinarith only [hab, abs_nonneg (2 * ell1 * x)]
      have hk1_sq : (k / af) ^ 2 ≤ kMax ^ 2 := by nlinarith only [hk1, div_pos hk haf]
      have hk2_sq : (k / bf) ^ 2 ≤ kMax ^ 2 := by nlinarith only [hk2, div_pos hk hbf]
      have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := (by decide : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) j
      rcases hj4 with rfl | rfl | rfl | rfl <;> simp only [rx', ry', fpMax, neg_sq] <;>
        nlinarith only [he0_sq, he1_sq, hk1_sq, hk2_sq, hprod_nn]
    have hfpMax_nn : 0 ≤ fpMax := by
      have : 0 < kMax := lt_of_lt_of_le (div_pos hk haf) (le_max_left _ _)
      positivity
    have hDj'_le : |Dj' x| ≤ d1 := by
      have hcs : (Dj' x) ^ 2 ≤ 4 * Dj x * (rx' x ^ 2 + ry' x ^ 2) := by
        simp only [Dj', Dj]; nlinarith only [sq_nonneg ((chi - rx x) * ry' x - (psi - ry x) * rx' x)]
      have hsq : (Dj' x) ^ 2 ≤ d1 ^ 2 := by
        have h1 : 4 * Dj x * (rx' x ^ 2 + ry' x ^ 2) ≤ 4 * (4 * pMax ^ 2) * fpMax ^ 2 := by
          have := mul_le_mul hDj_le hfp_sq (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
          linarith only [this]
        have hd1_sq : 4 * (4 * pMax ^ 2) * fpMax ^ 2 = d1 ^ 2 := by simp only [d1]; ring
        linarith only [hcs, h1, hd1_sq]
      exact abs_le_of_sq_le_sq hsq (by positivity)
    have hDj''_le : |Dj'' x| ≤ d2 := by
      have hsec : rx'' x ^ 2 + ry'' x ^ 2 ≤ (2 * ellMax) ^ 2 := by
        have hl1 : -ell0 ≤ ellMax := le_max_left _ _; have hl2 : -ell1 ≤ ellMax := le_max_right _ _
        have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := (by decide : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) j
        rcases hj4 with rfl | rfl | rfl | rfl <;> simp only [rx'', ry'', neg_sq] <;>
          nlinarith only [hl1, hl2, hl0_neg, hl1_neg]
      have hterm2 : |-2 * (chi - rx x) * rx'' x - 2 * (psi - ry x) * ry'' x| ≤ 8 * pMax * ellMax := by
        have hcs : (-2 * (chi - rx x) * rx'' x - 2 * (psi - ry x) * ry'' x) ^ 2 ≤ 4 * Dj x * (rx'' x ^ 2 + ry'' x ^ 2) := by
          simp only [Dj]; nlinarith only [sq_nonneg ((chi - rx x) * ry'' x - (psi - ry x) * rx'' x)]
        have hsq : (-2 * (chi - rx x) * rx'' x - 2 * (psi - ry x) * ry'' x) ^ 2 ≤ (8 * pMax * ellMax) ^ 2 := by
          have h1 := mul_le_mul hDj_le hsec (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
          have h2 : 4 * (4 * pMax ^ 2) * (2 * ellMax) ^ 2 = (8 * pMax * ellMax) ^ 2 := by ring
          linarith only [hcs, h1, h2]
        exact abs_le_of_sq_le_sq hsq (by positivity)
      simp only [Dj'', d2]
      calc |2 * (rx' x ^ 2 + ry' x ^ 2) - 2 * (chi - rx x) * rx'' x - 2 * (psi - ry x) * ry'' x|
          = |2 * (rx' x ^ 2 + ry' x ^ 2) + (-2 * (chi - rx x) * rx'' x - 2 * (psi - ry x) * ry'' x)| := by ring_nf
        _ ≤ |2 * (rx' x ^ 2 + ry' x ^ 2)| + |-2 * (chi - rx x) * rx'' x - 2 * (psi - ry x) * ry'' x| := abs_add_le _ _
        _ ≤ 2 * fpMax ^ 2 + 8 * pMax * ellMax := by
            rw [abs_of_nonneg (by positivity)]; linarith only [hfp_sq, hterm2]
    have hg_abs : |NearMain.gVir x| ≤ Th := by
      unfold NearMain.gVir
      have hfac : x - (2 / 3 : ℝ) * x ^ 3 = x * (1 - (2 / 3 : ℝ) * x ^ 2) := by ring
      rw [hfac, abs_mul]
      have h1 : 0 ≤ 1 - (2 / 3 : ℝ) * x ^ 2 := by nlinarith only [hx2, h2Th2]
      have h2 : 1 - (2 / 3 : ℝ) * x ^ 2 ≤ 1 := by nlinarith only [sq_nonneg x]
      rw [abs_of_nonneg h1]; nlinarith only [hxabs, h1, h2, abs_nonneg x]
    have hg'_abs : |1 - 2 * x ^ 2| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith only [hx2, h2Th2, sq_nonneg x]
    -- Combine all 6 terms of L'' x using |cos| ≤ 1 and |sin| ≤ 1!
    have hc1 := Real.abs_cos_le_one (ang x); have hs1 := Real.abs_sin_le_one (ang x)
    have ht1 : -2 * Real.cos (ang x) * Dj x ≤ 8 * pMax ^ 2 := by
      have : |-2 * Real.cos (ang x) * Dj x| ≤ 8 * pMax ^ 2 := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hDj_nn]
        nlinarith only [hc1, hDj_le, hDj_nn, abs_nonneg (Real.cos (ang x))]
      exact le_trans (le_abs_self _) this
    have ht2 : -4 * Real.sin (ang x) * Dj' x ≤ 4 * d1 := by
      have : |-4 * Real.sin (ang x) * Dj' x| ≤ 4 * d1 := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have := mul_le_mul hs1 hDj'_le (abs_nonneg _) zero_le_one
        linarith
      exact le_trans (le_abs_self _) this
    have ht3 : 2 * Real.cos (ang x) * Dj'' x ≤ 2 * d2 := by
      have : |2 * Real.cos (ang x) * Dj'' x| ≤ 2 * d2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := mul_le_mul hc1 hDj''_le (abs_nonneg _) zero_le_one
        linarith
      exact le_trans (le_abs_self _) this
    have ht4 : -16 * x * Real.sin (ang x) ≤ 16 * Th := by
      have : |-16 * x * Real.sin (ang x)| ≤ 16 * Th := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
        have := mul_le_mul hxabs hs1 (abs_nonneg _) hTh
        linarith
      exact le_trans (le_abs_self _) this
    have ht5 : 8 * (1 - 2 * x ^ 2) * Real.cos (ang x) ≤ 8 := by
      have : |8 * (1 - 2 * x ^ 2) * Real.cos (ang x)| ≤ 8 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        have := mul_le_mul hg'_abs hc1 (abs_nonneg _) zero_le_one
        linarith
      exact le_trans (le_abs_self _) this
    have ht6 : -4 * NearMain.gVir x * Real.sin (ang x) ≤ 4 * Th := by
      have : |-4 * NearMain.gVir x * Real.sin (ang x)| ≤ 4 * Th := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have := mul_le_mul hg_abs hs1 (abs_nonneg _) hTh
        linarith
      exact le_trans (le_abs_self _) this
    simp only [L'', Kval]; linarith
  rw [← hL'0_eq]
  exact taylor_second_order_le hTh (fun x _ => hL_d x) (fun x _ => hL'_d x) hL''_le t ht

set_option maxHeartbeats 4000000 in
/-- Main Case Contradiction Theorem:
If a `NearState np T` falls into case `cp` (`dLo ≤ (X0+X2) - (X1+X3) ≤ dHi`) and the exact
rational certificates `checkCaseScalars`, `checkMainTree`, `checkStrayTree (orient 0)`,
and `checkStrayTree (orient 1)` ALL return `true`, then `False`! -/
theorem near_case_impossible {m : ℕ} {np : NearChecker.NearParams} {cp : NearChecker.CaseParams}
    (hSc : NearBase.ValidNearScalars np) (hC : NearMain.ValidCaseScalars np cp)
    {T : Macrostate m} (ns : NearBase.NearState np T)
    (hcase_lo : (cp.dLo : ℝ) ≤ (ns.X 0 + ns.X 2) - (ns.X 1 + ns.X 3))
    (hcase_hi : (ns.X 0 + ns.X 2) - (ns.X 1 + ns.X 3) ≤ (cp.dHi : ℝ))
    {mainTree : NearChecker.MainTree}
    {strayTree0 strayTree1 : NearChecker.StrayTree}
    (hMain : NearChecker.checkMainTree np cp mainTree np.m3 np.M np.m3 np.M np.m3 np.M = true)
    (hStray0 : NearChecker.checkStrayTree np cp (NearChecker.orientParams np cp false)
      strayTree0 (np.h - np.alpha) NearChecker.pi4UpQ 0 cp.rTop0 = true)
    (hStray1 : NearChecker.checkStrayTree np cp (NearChecker.orientParams np cp true)
      strayTree1 (np.h - np.alpha) NearChecker.pi4UpQ 0 cp.rTop1 = true) :
    False := by
  classical
  -- Step 1: Invoke Part 2 (Main-cluster estimate + verified caps Meven, Modd, SadjC)!
  obtain ⟨hCaps, hQBB⟩ := NearMain.main_cluster_estimate hSc hC ns hcase_lo hcase_hi hMain
  let a : ℝ := (cp.a : ℝ); let b : ℝ := (cp.b : ℝ); let k : ℝ := (np.k : ℝ)
  let ell0 : ℝ := (NearChecker.caseEll0 np cp : ℝ)
  let ell1 : ℝ := (NearChecker.caseEll1 np cp : ℝ)
  let Th : ℝ := (np.h : ℝ) + (np.alpha : ℝ)
  let cB : ℝ := (cp.gB : ℝ) - (NearChecker.caseRrem np cp : ℝ)
  let Kval : ℝ := (NearChecker.caseKval np cp : ℝ)
  let pMax : ℝ := max a b
  let Cmin : ℝ := (cp.Cmin : ℝ)
  let fB : Fin m → ℂ := fun p => NearMain.fMain a b k ell0 ell1 (ns.j p) (ns.t p)
  let Bg : Fin 4 → Finset (Fin m) := fun r => ns.B.filter fun p => ns.j p = r
  have hB_disj : ∀ r1 r2 : Fin 4, r1 ≠ r2 → Disjoint (Bg r1) (Bg r2) := by
    intro r1 r2 hne; rw [Finset.disjoint_left]; intro p h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hB_biUnion : ns.B = Finset.univ.biUnion Bg := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Bg, Finset.mem_filter]
    exact ⟨fun hp => ⟨ns.j p, hp, rfl⟩, fun ⟨_, hp, _⟩ => hp⟩
  have hsum_B : ∀ g : Fin m → ℝ, ∑ p ∈ ns.B, g p = ∑ r : Fin 4, ∑ p ∈ Bg r, g p := fun g => by
    conv_lhs => rw [hB_biUnion]
    exact Finset.sum_biUnion fun r1 _ r2 _ hne => hB_disj r1 r2 hne
  have hUt_le : ∑ p ∈ ns.B, T.x p * |ns.t p| ≤ Real.sqrt ns.V := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq ns.B (fun p => Real.sqrt (T.x p)) (fun p => Real.sqrt (T.x p) * |ns.t p|)
    have h1 : (∑ p ∈ ns.B, Real.sqrt (T.x p) * (Real.sqrt (T.x p) * |ns.t p|)) = ∑ p ∈ ns.B, T.x p * |ns.t p| :=
      Finset.sum_congr rfl fun p _ => by rw [← mul_assoc, Real.mul_self_sqrt (T.hx_nonneg p)]
    have h2 : (∑ p ∈ ns.B, Real.sqrt (T.x p) ^ 2) ≤ 1 := by
      calc (∑ p ∈ ns.B, Real.sqrt (T.x p) ^ 2) = ∑ p ∈ ns.B, T.x p := Finset.sum_congr rfl fun p _ => Real.sq_sqrt (T.hx_nonneg p)
        _ ≤ ∑ p : Fin m, T.x p := Finset.sum_le_univ_sum_of_nonneg T.hx_nonneg
        _ = 1 := T.hx_sum
    have h3 : (∑ p ∈ ns.B, (Real.sqrt (T.x p) * |ns.t p|) ^ 2) = ns.V := by
      rw [ns.hV_def]; exact Finset.sum_congr rfl fun p _ => by rw [mul_pow, Real.sq_sqrt (T.hx_nonneg p), sq_abs]
    rw [h1, h3] at hcs
    have hV_nn : 0 ≤ ns.V := by rw [ns.hV_def]; exact Finset.sum_nonneg fun p _ => mul_nonneg (T.hx_nonneg p) (sq_nonneg _)
    have hsq : (∑ p ∈ ns.B, T.x p * |ns.t p|) ^ 2 ≤ (Real.sqrt ns.V) ^ 2 := by
      rw [Real.sq_sqrt hV_nn]; nlinarith
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
  have hsqrtV_le_alpha : Real.sqrt ns.V ≤ (np.alpha : ℝ) := by
    have hV_nn : 0 ≤ ns.V := by rw [ns.hV_def]; exact Finset.sum_nonneg fun p _ => mul_nonneg (T.hx_nonneg p) (sq_nonneg _)
    have hPhi_le : (np.Phi : ℝ) ≤ (np.alpha : ℝ) ^ 2 := by
      nlinarith [hSc.halpha_bnd, hSc.hbeta_nn, sq_nonneg (np.alpha : ℝ)]
    exact (Real.sqrt_le_iff).mpr ⟨hSc.halpha_nn, le_trans ns.hV_le hPhi_le⟩
  -- Step 2: For EACH stray cluster e ∈ E, construct f_e, W_e ≥ Cmin, s_e > 0 satisfying Eq. (D10)!
  have hstray_exists : ∀ e ∈ ns.E,
      ∃ (fe : ℂ) (We se : ℝ),
        ‖fe‖ ≤ pMax ∧ Cmin ≤ We ∧ 0 < se ∧
        Cmin / 2 ≤ We * se ∧
        2 * ∑ p ∈ ns.B, T.N e p * Real.cos (T.θ e - T.θ p) * ‖fe - fB p‖ ^ 2 +
          4 * ∑ p ∈ ns.B, T.N p e * NearMain.gVir (ns.t p) * Real.sin (T.θ p - T.θ e) ≤
        T.x e * (-2 * (cp.gam : ℝ) * We ^ 2 * se ^ 2 +
          We * se * |Real.sin (2 * ns.u e)| * Real.sqrt ns.V +
          8 * (NearChecker.rt2UpQ : ℝ) * pMax ^ 2 * se * ns.b + Kval * ns.V) := by
    intro e he
    -- Fold θ_e - ū into nearest corner m_e and offset v_e ∈ [-π/4, π/4]:
    obtain ⟨me, ve, hve_lo, hve_hi, ke, hke⟩ := NearBase.nearest_corner_decomp (T.θ e - ns.ubar)
    -- Show |ve| ≥ h - α and |ve| ≤ π/4 and |ns.u e| ≥ |ve| - α (Wait: |ve| ≤ |ns.u e| + |ū| => |ns.u e| ≥ |ve| - α!):
    have hdist_bnd : |ns.u e| - (np.alpha : ℝ) ≤ |ve| ∧ |ve| - (np.alpha : ℝ) ≤ |ns.u e| := by
      -- Since T.θ e = j_e π/2 + u_e + 2π k_0 and T.θ e - ū = m_e π/2 + v_e + 2π k_e,
      -- u_e - ū - v_e is an integer multiple of π/2!
      obtain ⟨k0, hk0⟩ := ns.hphase e
      have hdiff_int : ∃ qz : ℤ, ns.u e - ns.ubar - ve = (qz : ℝ) * (Real.pi / 2) := by
        refine ⟨(me.val : ℤ) + 4 * ke - ((ns.j e).val : ℤ) - 4 * k0, ?_⟩
        push_cast; linarith
      obtain ⟨qz, hqz⟩ := hdiff_int
      have hpi4 : Real.pi / 4 < (NearChecker.pi4UpQ : ℝ) := by
        simpa [NearChecker.pi4UpQ] using TrigBounds.pi_div_four_lt
      have hu_abs : |ns.u e| ≤ Real.pi / 4 := abs_le.mpr ⟨ns.hu_lo e, ns.hu_hi e⟩
      have hv_abs : |ve| ≤ Real.pi / 4 := abs_le.mpr ⟨hve_lo, hve_hi⟩
      have ha_small : (np.alpha : ℝ) < Real.pi / 4 := by
        have h1 : (np.alpha : ℝ) < (np.h : ℝ) / 2 := by linarith [hSc.h2a_lt_h]
        have h2 : 2 * (np.h : ℝ) < (NearChecker.pi4UpQ : ℝ) := hSc.h2h_lt
        have h3 : (NearChecker.pi4UpQ : ℝ) < 1 := by norm_num [NearChecker.pi4UpQ]
        linarith [Real.pi_gt_three]
      -- |u_e - ū - v_e| ≤ π/4 + α + π/4 < 3π/4 < π, so qz ∈ {-1, 0, 1}!
      have hqz_cases : qz = 0 ∨ qz = 1 ∨ qz = -1 := by
        have habs : |(qz : ℝ) * (Real.pi / 2)| < Real.pi := by
          rw [← hqz]
          calc |ns.u e - ns.ubar - ve| ≤ |ns.u e - ns.ubar| + |ve| := abs_sub _ _
            _ ≤ |ns.u e| + |ns.ubar| + |ve| := by linarith [abs_sub (ns.u e) ns.ubar]
            _ < Real.pi := by linarith [ns.hubar_le]
        rw [abs_mul, abs_of_pos (half_pos Real.pi_pos)] at habs
        have hlt2 : |(qz : ℝ)| < 2 := by nlinarith [Real.pi_pos]
        have hlt2_z : |qz| < 2 := by exact_mod_cast hlt2
        have ⟨hlo_z, hhi_z⟩ := abs_lt.mp hlt2_z
        omega
      have hubar_b := abs_le.mp ns.hubar_le
      rcases hqz_cases with rfl | rfl | rfl
      · simp only [Int.cast_zero, zero_mul] at hqz
        constructor
        · have : |ns.u e| ≤ |ve| + |ns.ubar| := by
            rw [show ns.u e = ve + ns.ubar by linarith]; exact abs_add_le _ _
          linarith [ns.hubar_le]
        · have : |ve| ≤ |ns.u e| + |ns.ubar| := by
            rw [show ve = ns.u e - ns.ubar by linarith]; exact abs_sub _ _
          linarith [ns.hubar_le]
      · -- qz = 1: u_e - v_e = π/2 + ū; since u_e ≤ π/4 and v_e ≥ -π/4, u_e ≥ 0 and v_e ≤ 0, so |u_e| + |v_e| = π/2 + ū!
        simp only [Int.cast_one, one_mul] at hqz
        have hu_nn : 0 ≤ ns.u e := by linarith only [hqz, hve_lo, hubar_b.1, ha_small]
        have hv_np : ve ≤ 0 := by linarith only [hqz, ns.hu_hi e, hubar_b.1, ha_small]
        rw [abs_of_nonneg hu_nn, abs_of_nonpos hv_np]
        constructor <;> linarith only [hqz, hubar_b.1, hubar_b.2, ns.hu_hi e, hve_lo]
      · -- qz = -1: u_e - v_e = -π/2 + ū; symmetric!
        simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hqz
        have hu_np : ns.u e ≤ 0 := by linarith only [hqz, hve_hi, hubar_b.2, ha_small]
        have hv_nn : 0 ≤ ve := by linarith only [hqz, ns.hu_lo e, hubar_b.2, ha_small]
        rw [abs_of_nonpos hu_np, abs_of_nonneg hv_nn]
        constructor <;> linarith only [hqz, hubar_b.1, hubar_b.2, ns.hu_lo e, hve_hi]
    have hu_gt_h : (np.h : ℝ) < |ns.u e| := by
      have he' : e ∉ ns.B := by rw [ns.hE_def, Finset.mem_compl] at he; exact he
      exact lt_of_not_ge fun hle => he' ((ns.hB_def e).mpr hle)
    let p : ℝ := |ve|
    have hp_lo : (np.h : ℝ) - (np.alpha : ℝ) ≤ p := by linarith [hdist_bnd.1]
    have hp_hi : p ≤ Real.pi / 4 := abs_le.mpr ⟨hve_lo, hve_hi⟩
    have hp_pos : 0 < p := by linarith [hSc.h2a_lt_h, hSc.halpha_nn]
    let sgn : ℝ := if 0 ≤ ve then 1 else -1
    have hsgn_v : sgn * ve = p := by
      simp only [sgn, p]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    have hsgn_sq : sgn * sgn = 1 := by simp only [sgn]; split_ifs <;> norm_num
    -- Orientation and folded group bijection perm : Fin 4 → Fin 4:
    let isOrient1 : Bool := (me == 1) || (me == 3)
    let op : NearChecker.OrientParams := NearChecker.orientParams np cp isOrient1
    let perm : Fin 4 → Fin 4 := fun r => if 0 ≤ ve then me + r else me - r
    have hperm_bij : Function.Bijective perm := by
      refine ⟨fun r1 r2 h => ?_, fun s => ?_⟩
      · simp only [perm] at h; split_ifs at h
        · exact add_left_cancel h
        · have h' := congr_arg (me - ·) h; simpa [sub_sub_cancel] using h'
      · refine ⟨if 0 ≤ ve then s - me else me - s, ?_⟩
        simp only [perm]; split_ifs <;> simp [add_sub_cancel, sub_sub_cancel]
    let af : ℝ := (op.af : ℝ); let bf : ℝ := (op.bf : ℝ)
    let ell0f : ℝ := if !isOrient1 then ell0 else ell1
    let ell1f : ℝ := if !isOrient1 then ell1 else ell0
    -- Folded weights W r = ∑_{a ∈ Bg (perm r)} x_a P_{e a}:
    let W : Fin 4 → ℝ := fun r => ∑ a ∈ Bg (perm r), T.x a * T.P e a
    have hW_nn : ∀ r, 0 ≤ W r := fun r => Finset.sum_nonneg fun a _ => mul_nonneg (T.hx_nonneg a) (T.hP_nonneg e a)
    have hW_le_X : ∀ r, W r ≤ ns.X (perm r) := fun r => by
      rw [ns.hX_def (perm r)]; exact Finset.sum_le_sum fun a _ => by nlinarith [T.hx_nonneg a, T.hP_le_one e a]
    -- Phase relation under fold: for a ∈ Bg (perm r), θ_a - θ_e = sgn * (r * π/2 + sgn * t_a - p) + 2π * int!
    have hfold_trig : ∀ (r : Fin 4), ∀ a ∈ Bg (perm r),
        Real.cos (T.θ a - T.θ e) = Real.cos ((r.val : ℝ) * (Real.pi / 2) + sgn * ns.t a - p) ∧
        Real.sin (T.θ a - T.θ e) = sgn * Real.sin ((r.val : ℝ) * (Real.pi / 2) + sgn * ns.t a - p) := by
      intro r a ha
      have hja : ns.j a = perm r := (Finset.mem_filter.mp ha).2
      obtain ⟨ka, hka⟩ := ns.hphase a
      have harg_int : ∃ qz : ℤ, T.θ a - T.θ e = sgn * ((r.val : ℝ) * (Real.pi / 2) + sgn * ns.t a - p) + (qz : ℝ) * (2 * Real.pi) := by
        have h1 : T.θ a - T.θ e = (((perm r).val : ℝ) - (me.val : ℝ)) * (Real.pi / 2) + ns.t a - ve + ((ka - ke : ℤ) : ℝ) * (2 * Real.pi) := by
          rw [hka, hja, ns.ht_def a]; push_cast; linarith only [hke]
        have h2 : ∃ qm : ℤ, (((perm r).val : ℝ) - (me.val : ℝ)) * (Real.pi / 2) =
            sgn * ((r.val : ℝ) * (Real.pi / 2)) + (qm : ℝ) * (2 * Real.pi) := by
          simp only [perm, sgn]; split_ifs
          · refine ⟨if me.val + r.val < 4 then 0 else -1, ?_⟩
            split_ifs with h
            · have hv : ((me + r).val : ℕ) = me.val + r.val := by rw [Fin.val_add]; omega
              rw [hv]; push_cast; ring
            · have hv : ((me + r).val : ℕ) = me.val + r.val - 4 := by rw [Fin.val_add]; omega
              rw [hv, Nat.cast_sub (by omega)]; push_cast; ring
          · refine ⟨if r.val ≤ me.val then 0 else 1, ?_⟩
            split_ifs with h
            · have hv : ((me - r).val : ℕ) = me.val - r.val := by rw [Fin.val_sub]; omega
              rw [hv, Nat.cast_sub (by omega)]; push_cast; ring
            · have hv : ((me - r).val : ℕ) = me.val + 4 - r.val := by rw [Fin.val_sub]; omega
              rw [hv, Nat.cast_sub (by omega)]; push_cast; ring
        obtain ⟨qm, hqm⟩ := h2
        refine ⟨ka - ke + qm, ?_⟩
        have hss : sgn * (sgn * ns.t a) = ns.t a := by rw [← mul_assoc, hsgn_sq, one_mul]
        have hsp : sgn * p = ve := by rw [← hsgn_v, ← mul_assoc, hsgn_sq, one_mul]
        rw [h1, hqm]; push_cast; linarith
      obtain ⟨qz, hqz⟩ := harg_int
      rw [hqz, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
      simp only [sgn]; split_ifs
      · simp
      · simp only [neg_one_mul, Real.cos_neg, Real.sin_neg, and_self]
    -- Sum of W r ≥ μ - b, and folded torque balance |s(W 2 - W 0) + c(W 1 - W 3)| ≤ √V + b!
    let c := Real.cos p; let s := Real.sin p
    have hc_ge_rt2 : 1 / (NearChecker.rt2UpQ : ℝ) ≤ c := by
      have hc_ge : Real.cos (Real.pi / 4) ≤ c :=
        Real.strictAntiOn_cos.antitoneOn ⟨le_of_lt hp_pos, by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hp_hi
      rw [Real.cos_pi_div_four] at hc_ge
      have hrt : Real.sqrt 2 < (NearChecker.rt2UpQ : ℝ) := by
        simpa [NearChecker.rt2UpQ] using TrigBounds.sqrt_two_lt
      have h1 : 1 / (NearChecker.rt2UpQ : ℝ) ≤ Real.sqrt 2 / 2 := by
        rw [div_le_div_iff₀ (by norm_num [NearChecker.rt2UpQ]) (by norm_num)]
        nlinarith only [hrt, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
      linarith only [hc_ge, h1]
    have hc_pos : 0 < c := lt_of_lt_of_le (by norm_num [NearChecker.rt2UpQ]) hc_ge_rt2
    have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi hp_pos (by linarith [Real.pi_pos])
    have hs_le_c : s ≤ c := by
      have h1 : s ≤ Real.sin (Real.pi / 4) :=
        Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hp_hi
      have h2 : Real.cos (Real.pi / 4) ≤ c :=
        Real.strictAntiOn_cos.antitoneOn ⟨le_of_lt hp_pos, by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hp_hi
      rw [Real.sin_pi_div_four] at h1; rw [Real.cos_pi_div_four] at h2; linarith
    have hW_sum : (np.mu : ℝ) - ns.b ≤ W 0 + W 1 + W 2 + W 3 := by
      have hsumW : W 0 + W 1 + W 2 + W 3 = ∑ a ∈ ns.B, T.x a * T.P e a := by
        rw [← Fin.sum_univ_four, hsum_B]
        exact (Equiv.ofBijective perm hperm_bij).sum_comp fun r => ∑ a ∈ Bg r, T.x a * T.P e a
      have hdeg := ns.hLS.hdeg e
      have hsplit : T.deg e = (∑ a ∈ ns.B, T.x a * T.P e a) + ∑ e' ∈ ns.E, T.x e' * T.P e e' := by
        unfold Macrostate.deg; rw [ns.hE_def, Finset.sum_add_sum_compl]
      have hE_le : ∑ e' ∈ ns.E, T.x e' * T.P e e' ≤ ns.b := by
        rw [ns.hb_def]; exact Finset.sum_le_sum fun e' _ => by nlinarith [T.hx_nonneg e', T.hP_le_one e e']
      linarith
    have htorq_err : |s * (W 2 - W 0) + c * (W 1 - W 3)| ≤ Real.sqrt ns.V + ns.b := by
      -- From T.torque e = 0: ∑_{a ∈ B} x_a P_{ea} sin(θ_a - θ_e) = -∑_{e' ∈ E} x_{e'} P_{ee'} sin(θ_e - θ_{e'})!
      have hFe : ∑ a ∈ ns.B, T.x a * T.P e a * Real.sin (T.θ a - T.θ e) =
          ∑ e' ∈ ns.E, T.x e' * T.P e e' * Real.sin (T.θ e - T.θ e') := by
        have h0 := ns.hLS.heq e
        unfold Macrostate.torque at h0
        have huniv : (Finset.univ : Finset (Fin m)) = ns.B ∪ ns.E := by rw [ns.hE_def]; simp
        have hd : Disjoint ns.B ns.E := by rw [ns.hE_def]; exact disjoint_compl_right
        rw [huniv, Finset.sum_union hd] at h0
        have hneg : ∑ a ∈ ns.B, T.x a * T.P e a * Real.sin (T.θ e - T.θ a) =
            -(∑ a ∈ ns.B, T.x a * T.P e a * Real.sin (T.θ a - T.θ e)) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [show T.θ e - T.θ a = -(T.θ a - T.θ e) by ring, Real.sin_neg]; ring
        linarith
      -- Rewrite ∑_{a ∈ B} x_a P_{ea} sin(θ_a - θ_e) via hfold_trig and compare with t_a = 0!
      have hideal_sin : sgn * (s * (W 2 - W 0) + c * (W 1 - W 3)) =
          ∑ r : Fin 4, ∑ a ∈ Bg (perm r), T.x a * T.P e a * (sgn * Real.sin ((r.val : ℝ) * (Real.pi / 2) - p)) := by
        rw [Fin.sum_univ_four]
        have h3v : ((3 : Fin 4).val : ℝ) = 3 := by norm_num
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3v, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
          zero_mul, zero_sub, one_mul, Real.sin_neg, Real.sin_pi_div_two_sub]
        have hs2 : Real.sin ((2 : ℝ) * (Real.pi / 2) - p) = Real.sin p := by
          rw [show (2 : ℝ) * (Real.pi / 2) - p = Real.pi - p by ring, Real.sin_pi_sub]
        have hs3 : Real.sin ((3 : ℝ) * (Real.pi / 2) - p) = -Real.cos p := by
          rw [show (3 : ℝ) * (Real.pi / 2) - p = (Real.pi / 2 - p) + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two_sub]
        rw [hs2, hs3]; simp only [← Finset.sum_mul, W, c, s]; ring
      have hB_eq : ∑ a ∈ ns.B, T.x a * T.P e a * Real.sin (T.θ a - T.θ e) =
          ∑ r : Fin 4, ∑ a ∈ Bg (perm r), T.x a * T.P e a * (sgn * Real.sin ((r.val : ℝ) * (Real.pi / 2) + sgn * ns.t a - p)) := by
        rw [hsum_B, ← (Equiv.ofBijective perm hperm_bij).sum_comp fun r => ∑ a ∈ Bg r, T.x a * T.P e a * Real.sin (T.θ a - T.θ e)]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a ha => ?_
        rw [(hfold_trig r a ha).2]
      have hsgn_abs : |sgn| = 1 := by simp only [sgn]; split_ifs <;> norm_num
      have hdiff_sin : |sgn * (s * (W 2 - W 0) + c * (W 1 - W 3)) - ∑ a ∈ ns.B, T.x a * T.P e a * Real.sin (T.θ a - T.θ e)| ≤
          ∑ a ∈ ns.B, T.x a * |ns.t a| := by
        rw [hideal_sin, hB_eq, ← Finset.sum_sub_distrib]
        calc |∑ r : Fin 4, ((∑ a ∈ Bg (perm r), T.x a * T.P e a * (sgn * Real.sin ((r.val : ℝ) * (Real.pi / 2) - p))) -
                (∑ a ∈ Bg (perm r), T.x a * T.P e a * (sgn * Real.sin ((r.val : ℝ) * (Real.pi / 2) + sgn * ns.t a - p))))|
            ≤ ∑ r : Fin 4, ∑ a ∈ Bg (perm r), |T.x a * T.P e a * (sgn * (Real.sin ((r.val : ℝ) * (Real.pi / 2) - p) -
                Real.sin ((r.val : ℝ) * (Real.pi / 2) + sgn * ns.t a - p)))| := by
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun r _ => ?_)
              rw [← Finset.sum_sub_distrib]
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => le_of_eq (by ring_nf))
          _ ≤ ∑ r : Fin 4, ∑ a ∈ Bg (perm r), T.x a * |ns.t a| := by
              refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun a _ => ?_
              rw [abs_mul, abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_nonneg (T.hx_nonneg a), abs_of_nonneg (T.hP_nonneg e a)]
              have hlip : |Real.sin ((r.val : ℝ) * (Real.pi / 2) - p) - Real.sin ((r.val : ℝ) * (Real.pi / 2) + sgn * ns.t a - p)| ≤ |ns.t a| := by
                have h := Real.abs_sin_sub_sin_le ((r.val : ℝ) * (Real.pi / 2) - p) ((r.val : ℝ) * (Real.pi / 2) + sgn * ns.t a - p)
                have hd : |((r.val : ℝ) * (Real.pi / 2) - p) - ((r.val : ℝ) * (Real.pi / 2) + sgn * ns.t a - p)| = |ns.t a| := by
                  rw [show ((r.val : ℝ) * (Real.pi / 2) - p) - ((r.val : ℝ) * (Real.pi / 2) + sgn * ns.t a - p) = -(sgn * ns.t a) by ring,
                      abs_neg, abs_mul, hsgn_abs, one_mul]
                linarith
              have hP1 : T.P e a * |Real.sin ((r.val : ℝ) * (Real.pi / 2) - p) - Real.sin ((r.val : ℝ) * (Real.pi / 2) + sgn * ns.t a - p)| ≤ 1 * |ns.t a| :=
                mul_le_mul (T.hP_le_one e a) hlip (abs_nonneg _) zero_le_one
              nlinarith only [hP1, T.hx_nonneg a]
          _ = ∑ a ∈ ns.B, T.x a * |ns.t a| := by
              rw [hsum_B]; exact (Equiv.ofBijective perm hperm_bij).sum_comp fun r => ∑ a ∈ Bg r, T.x a * |ns.t a|
      have hE_abs : |∑ e' ∈ ns.E, T.x e' * T.P e e' * Real.sin (T.θ e - T.θ e')| ≤ ns.b := by
        rw [ns.hb_def]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun e' _ => ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (T.hx_nonneg e'), abs_of_nonneg (T.hP_nonneg e e')]
        have hP1 : T.P e e' * |Real.sin (T.θ e - T.θ e')| ≤ 1 * 1 :=
          mul_le_mul (T.hP_le_one e e') (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
        nlinarith only [hP1, T.hx_nonneg e']
      have h1 : |s * (W 2 - W 0) + c * (W 1 - W 3)| = |sgn * (s * (W 2 - W 0) + c * (W 1 - W 3))| := by
        rw [abs_mul, hsgn_abs, one_mul]
      rw [h1]
      have htri := abs_sub_abs_le_abs_sub (sgn * (s * (W 2 - W 0) + c * (W 1 - W 3))) (∑ a ∈ ns.B, T.x a * T.P e a * Real.sin (T.θ a - T.θ e))
      have hdiff_E : |sgn * (s * (W 2 - W 0) + c * (W 1 - W 3)) - ∑ e' ∈ ns.E, T.x e' * T.P e e' * Real.sin (T.θ e - T.θ e')| ≤ Real.sqrt ns.V := by
        rw [← hFe]; exact le_trans hdiff_sin hUt_le
      rw [hFe] at htri
      linarith only [htri, hdiff_E, hE_abs]
    -- Verify op bounds: X (perm 0), X (perm 2) ≤ M_f; X (perm 1), X (perm 3) ≤ M_o; etc.!
    have hop_caps : ns.X (perm 0) ≤ (op.Mf : ℝ) ∧ ns.X (perm 2) ≤ (op.Mf : ℝ) ∧
        ns.X (perm 1) ≤ (op.Mo : ℝ) ∧ ns.X (perm 3) ≤ (op.Mo : ℝ) ∧
        ns.X (perm 0) + ns.X (perm 2) ≤ (op.SfHi : ℝ) ∧ ns.X (perm 1) + ns.X (perm 3) ≤ (op.SoHi : ℝ) ∧
        ns.X (perm 0) + ns.X (perm 1) ≤ (cp.SadjC : ℝ) ∧ ns.X (perm 2) + ns.X (perm 3) ≤ (cp.SadjC : ℝ) := by
      have hb_nn : 0 ≤ ns.b := by rw [ns.hb_def]; exact Finset.sum_nonneg fun e' _ => T.hx_nonneg e'
      have hsE : ns.X 0 + ns.X 2 ≤ min (2 * (np.M : ℝ)) ((1 + (cp.dHi : ℝ)) / 2) :=
        le_min (by linarith [ns.hX_hi 0, ns.hX_hi 2]) (by linarith [ns.hX_sum, hcase_hi, hb_nn])
      have hsO : ns.X 1 + ns.X 3 ≤ min (2 * (np.M : ℝ)) ((1 - (cp.dLo : ℝ)) / 2) :=
        le_min (by linarith [ns.hX_hi 1, ns.hX_hi 3]) (by linarith [ns.hX_sum, hcase_lo, hb_nn])
      have hme4 : me = 0 ∨ me = 1 ∨ me = 2 ∨ me = 3 := (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) me
      have hb0 : ((0 : Fin 4) == 1 || (0 : Fin 4) == 3) = false := rfl
      have hb1 : ((1 : Fin 4) == 1 || (1 : Fin 4) == 3) = true := rfl
      have hb2 : ((2 : Fin 4) == 1 || (2 : Fin 4) == 3) = false := rfl
      have hb3 : ((3 : Fin 4) == 1 || (3 : Fin 4) == 3) = true := rfl
      simp only [op, NearChecker.orientParams, isOrient1, perm]
      rcases hme4 with rfl | rfl | rfl | rfl <;>
        simp only [hb0, hb1, hb2, hb3, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
        split_ifs <;>
        simp only [Fin.reduceAdd, Fin.reduceSub, Rat.cast_min, Rat.cast_mul, Rat.cast_div,
          Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat, Rat.cast_one] <;>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (first | exact hCaps.1 | exact hCaps.2.1 | exact hCaps.2.2.1 | exact hCaps.2.2.2.1 |
          exact hCaps.2.2.2.2.1 | exact hCaps.2.2.2.2.2.1 | exact hCaps.2.2.2.2.2.2.1 | exact hCaps.2.2.2.2.2.2.2 |
          linarith only [hCaps.2.2.2.2.1] | linarith only [hCaps.2.2.2.2.2.1] | linarith only [hCaps.2.2.2.2.2.2.1] | linarith only [hCaps.2.2.2.2.2.2.2] |
          linarith only [hsE] | linarith only [hsO])
    -- Apply exact torque correction on (W 1, W 3) within [0, op.Mot]^2!
    let y : ℝ := (s / c) * (W 0 - W 2)
    have hdel_le : |y - (W 1 - W 3)| ≤ (Real.sqrt ns.V + ns.b) / c := by
      have heq : y - (W 1 - W 3) = -(s * (W 2 - W 0) + c * (W 1 - W 3)) / c := by
        simp only [y]; field_simp [ne_of_gt hc_pos]; ring
      rw [heq, abs_div, abs_neg, abs_of_pos hc_pos]
      exact div_le_div_of_nonneg_right htorq_err (le_of_lt hc_pos)
    have hdel_eta : |y - (W 1 - W 3)| ≤ (np.etaTorq : ℝ) := by
      have h1 : (Real.sqrt ns.V + ns.b) / c ≤ (NearChecker.rt2UpQ : ℝ) * ((np.alpha : ℝ) + (np.beta : ℝ)) := by
        have hnum : Real.sqrt ns.V + ns.b ≤ (np.alpha : ℝ) + (np.beta : ℝ) := add_le_add hsqrtV_le_alpha ns.hb_le
        have hden : 1 / c ≤ (NearChecker.rt2UpQ : ℝ) := by
          rw [div_le_iff₀ hc_pos]
          have hrt_pos : (0 : ℝ) < (NearChecker.rt2UpQ : ℝ) := by norm_num [NearChecker.rt2UpQ]
          have := mul_le_mul_of_nonneg_left hc_ge_rt2 (le_of_lt hrt_pos)
          rw [mul_one_div, div_self (ne_of_gt hrt_pos)] at this
          linarith only [this]
        have hnn : 0 ≤ Real.sqrt ns.V + ns.b := add_nonneg (Real.sqrt_nonneg _) (by rw [ns.hb_def]; exact Finset.sum_nonneg fun e' _ => T.hx_nonneg e')
        rw [div_eq_mul_one_div, mul_comm (NearChecker.rt2UpQ : ℝ)]
        exact mul_le_mul hnum hden (by positivity) (add_nonneg hSc.halpha_nn hSc.hbeta_nn)
      linarith [hSc.hetaTorq_bnd]
    have hMot_bounds : (op.Mo : ℝ) ≤ (op.Mot : ℝ) ∧ |y| ≤ (op.Mot : ℝ) := by
      have hMo_le_M : (op.Mo : ℝ) ≤ (np.M : ℝ) := by
        simp only [op, NearChecker.orientParams]; split_ifs <;> [exact hC.hModd_le; exact hC.hMeven_le]
      have hMf_le_M : (op.Mf : ℝ) ≤ (np.M : ℝ) := by
        simp only [op, NearChecker.orientParams]; split_ifs <;> [exact hC.hMeven_le; exact hC.hModd_le]
      have heta_nn : 0 ≤ (np.etaTorq : ℝ) := le_trans (mul_nonneg (by norm_num [NearChecker.rt2UpQ]) (add_nonneg hSc.halpha_nn hSc.hbeta_nn)) hSc.hetaTorq_bnd
      have hMot_eq : (op.Mot : ℝ) = min (np.M : ℝ) ((op.Mo : ℝ) + (np.etaTorq : ℝ)) := by
        simp only [op, NearChecker.orientParams]; split_ifs <;> simp [Rat.cast_min, Rat.cast_add]
      rw [hMot_eq]
      constructor
      · exact le_min hMo_le_M (by linarith)
      · refine le_min ?_ ?_
        · have hy1 : |y| ≤ |W 0 - W 2| := by
            simp only [y, abs_mul, abs_of_pos (div_pos hs_pos hc_pos)]
            have hsc : s / c ≤ 1 := (div_le_one hc_pos).mpr hs_le_c
            nlinarith only [hsc, abs_nonneg (W 0 - W 2)]
          have hw02 : |W 0 - W 2| ≤ (op.Mf : ℝ) := by
            rw [abs_le]; constructor <;> linarith [hW_nn 0, hW_nn 2, hW_le_X 0, hW_le_X 2, hop_caps.1, hop_caps.2.1]
          linarith
        · have hw13 : |W 1 - W 3| ≤ (op.Mo : ℝ) := by
            rw [abs_le]; constructor <;> linarith [hW_nn 1, hW_nn 3, hW_le_X 1, hW_le_X 3, hop_caps.2.2.1, hop_caps.2.2.2.1]
          have htri : |y| ≤ |W 1 - W 3| + |y - (W 1 - W 3)| := by
            simpa using abs_add_le (W 1 - W 3) (y - (W 1 - W 3))
          linarith
    obtain ⟨W1', W3', hW1'_nn, hW1'_le, hW3'_nn, hW3'_le, hW13_y, hW13_l1⟩ :=
      torque_correction_exists (hW_nn 1) (le_trans (le_trans (hW_le_X 1) hop_caps.2.2.1) hMot_bounds.1)
        (hW_nn 3) (le_trans (le_trans (hW_le_X 3) hop_caps.2.2.2.1) hMot_bounds.1)
        (abs_le.mp hMot_bounds.2).1 (abs_le.mp hMot_bounds.2).2
    -- Set A = W 0 + W 2, B = W1' + W3', r = |W 0 - W 2| / c!
    let A : ℝ := W 0 + W 2
    let B : ℝ := W1' + W3'
    let r : ℝ := |W 0 - W 2| / c
    have hr_nn : 0 ≤ r := div_nonneg (abs_nonneg _) (le_of_lt hc_pos)
    have hrc_eq : r * c = |W 0 - W 2| := by simp only [r]; field_simp [ne_of_gt hc_pos]
    have hrs_eq : r * s = |W1' - W3'| := by
      rw [hW13_y]; simp only [y, r, abs_mul, abs_of_pos (div_pos hs_pos hc_pos)]; field_simp [ne_of_gt hc_pos]
    have hAB_q : (np.q : ℝ) ≤ A + B := by
      have hdiff : |(W1' + W3') - (W 1 + W 3)| ≤ |W1' - W 1| + |W3' - W 3| := by
        rw [show (W1' + W3') - (W 1 + W 3) = (W1' - W 1) + (W3' - W 3) by ring]; exact abs_add_le _ _
      have h1 := (abs_le.mp hdiff).1
      linarith [hW_sum, hW13_l1, hdel_eta, ns.hb_le, hSc.hq_bnd]
    -- Verify ALL preconditions of checkStrayTree_sound and call it on strayTree0 / strayTree1!
    have hrc_Mf : r * c ≤ (op.Mf : ℝ) := by
      rw [hrc_eq, abs_le]; constructor <;> linarith [hW_nn 0, hW_nn 2, hW_le_X 0, hW_le_X 2, hop_caps.1, hop_caps.2.1]
    have hrs_Mot : r * s ≤ (op.Mot : ℝ) := by
      rw [hrs_eq, abs_le]; constructor <;> linarith
    have hr_top : r ≤ (op.rTop : ℝ) := by
      have hsq : r ^ 2 ≤ (op.rTop : ℝ) ^ 2 := by
        have hcs := Real.sin_sq_add_cos_sq p
        have h1 : r ^ 2 = (r * c) ^ 2 + (r * s) ^ 2 := by dsimp only [c, s]; linear_combination -r ^ 2 * hcs
        have h2 : (r * c) ^ 2 + (r * s) ^ 2 ≤ (op.Mf : ℝ) ^ 2 + (op.Mot : ℝ) ^ 2 := by
          nlinarith only [hrc_Mf, hrs_Mot, mul_nonneg hr_nn (le_of_lt hc_pos), mul_nonneg hr_nn (le_of_lt hs_pos)]
        have h3 : (op.Mf : ℝ) ^ 2 + (op.Mot : ℝ) ^ 2 ≤ (op.rTop : ℝ) ^ 2 := by
          simp only [op, NearChecker.orientParams]; split_ifs
          · simpa only [Rat.cast_min, Rat.cast_add] using hC.hrTop0
          · simpa only [Rat.cast_min, Rat.cast_add] using hC.hrTop1
        linarith
      have hrTop_nn : 0 ≤ (op.rTop : ℝ) := by
        simp only [op, NearChecker.orientParams]; split_ifs
        · exact le_of_lt hC.hrTop0_pos
        · exact le_of_lt hC.hrTop1_pos
      exact le_of_sq_le_sq hsq hrTop_nn
    have hSadj : r * (c + s) ≤ 2 * (cp.SadjC : ℝ) - (np.q : ℝ) := by
      -- Since W1' - W3' = (s/c)(W 0 - W 2) has the SAME sign as W 0 - W 2:
      -- r*(c + s) = |(W 0 - W 2) + (W1' - W3')| = |(W 0 + W 1) - (W 2 + W 3) + (y - (W 1 - W 3))| ≤ 2 S_adj - (μ - β) + η_torq ≤ 2 S_adj - q!
      have hsame_sign : r * (c + s) = |(W 0 - W 2) + (W1' - W3')| := by
        have h1 : (W 0 - W 2) + (W1' - W3') = (W 0 - W 2) * (1 + s / c) := by rw [hW13_y]; simp only [y]; ring
        rw [h1, abs_mul, abs_of_pos (by positivity : 0 < 1 + s / c)]
        simp only [r]; field_simp [ne_of_gt hc_pos]
      rw [hsame_sign]
      have hrew : (W 0 - W 2) + (W1' - W3') = ((W 0 + W 1) - (W 2 + W 3)) + (y - (W 1 - W 3)) := by rw [hW13_y]; ring
      rw [hrew]
      have hdiff_le : |(W 0 + W 1) - (W 2 + W 3)| ≤ 2 * (cp.SadjC : ℝ) - ((np.mu : ℝ) - ns.b) := by
        rw [abs_le]; constructor <;>
          linarith [hW_sum, hW_le_X 0, hW_le_X 1, hW_le_X 2, hW_le_X 3, hop_caps.2.2.2.2.2.2.1, hop_caps.2.2.2.2.2.2.2]
      calc |((W 0 + W 1) - (W 2 + W 3)) + (y - (W 1 - W 3))|
          ≤ |(W 0 + W 1) - (W 2 + W 3)| + |y - (W 1 - W 3)| := abs_add_le _ _
        _ ≤ 2 * (cp.SadjC : ℝ) - ((np.mu : ℝ) - ns.b) + (np.etaTorq : ℝ) := add_le_add hdiff_le hdel_eta
        _ ≤ 2 * (cp.SadjC : ℝ) - (np.q : ℝ) := by linarith [ns.hb_le, hSc.hq_bnd]
    -- Choose Xmax = max(X(perm 0), X(perm 2)) and Xopp = its opposite:
    let jmax : Fin 4 := if W 2 ≤ W 0 then perm 0 else perm 2
    let jopp : Fin 4 := jmax + 2
    have hXmax_ge : r * c ≤ ns.X jmax := by
      rw [hrc_eq]; simp only [jmax]; split_ifs with h
      · rw [abs_of_nonneg (by linarith)]; linarith [hW_le_X 0, hW_nn 2]
      · rw [abs_of_neg (by linarith)]; linarith [hW_le_X 2, hW_nn 0]
    have hB_sum : B ≤ 1 - ns.X jmax - ns.X jopp + (np.etaTorq : ℝ) := by
      have hme4 : me = 0 ∨ me = 1 ∨ me = 2 ∨ me = 3 := (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) me
      have hsum_j : ns.X jmax + ns.X jopp = ns.X (perm 0) + ns.X (perm 2) := by
        simp only [jmax, jopp, perm]; rcases hme4 with rfl | rfl | rfl | rfl <;> split_ifs <;> simp only [Fin.reduceAdd, Fin.reduceSub] <;> ring
      have hsum4 : ns.X (perm 0) + ns.X (perm 2) + (ns.X (perm 1) + ns.X (perm 3)) ≤ 1 := by
        have hb_nn : 0 ≤ ns.b := by rw [ns.hb_def]; exact Finset.sum_nonneg fun e' _ => T.hx_nonneg e'
        simp only [perm]; rcases hme4 with rfl | rfl | rfl | rfl <;> split_ifs <;> simp only [Fin.reduceAdd, Fin.reduceSub] <;> linarith only [ns.hX_sum, hb_nn]
      have hB_W : B ≤ W 1 + W 3 + (np.etaTorq : ℝ) := by
        have : (W1' + W3') - (W 1 + W 3) ≤ |W1' - W 1| + |W3' - W 3| := by
          linarith [le_abs_self (W1' - W 1), le_abs_self (W3' - W 3)]
        linarith [hW13_l1, hdel_eta]
      linarith [hW_le_X 1, hW_le_X 3]
    -- Invoke checkStrayTree_sound!
    have haf_pos : 0 < af := by simp only [af, op, NearChecker.orientParams]; split_ifs <;> [exact hC.ha_pos; exact hC.hb_pos]
    have hbf_pos : 0 < bf := by simp only [bf, op, NearChecker.orientParams]; split_ifs <;> [exact hC.hb_pos; exact hC.ha_pos]
    have hpyth_f : af ^ 2 + bf ^ 2 = 2 := by
      simp only [af, bf, op, NearChecker.orientParams]; split_ifs <;> linarith [hC.hpyth]
    have hMf_Mot_q : (op.Mf : ℝ) + (op.Mot : ℝ) ≤ (np.q : ℝ) := by
      have h1 : (op.Mf : ℝ) ≤ (np.M : ℝ) := by simp only [op, NearChecker.orientParams]; split_ifs <;> [exact hC.hMeven_le; exact hC.hModd_le]
      have h2 : (op.Mot : ℝ) ≤ (np.M : ℝ) := by
        simp only [op, NearChecker.orientParams]; split_ifs <;> simp [Rat.cast_min]
      linarith [hSc.h2M_lt_q]
    have hst_chk : NearChecker.checkStrayTree np cp op (if !isOrient1 then strayTree0 else strayTree1)
        (np.h - np.alpha) NearChecker.pi4UpQ 0 op.rTop = true := by
      simp only [op, NearChecker.orientParams]
      cases h : isOrient1
      · simpa [NearChecker.orientParams, h] using hStray0
      · simpa [NearChecker.orientParams, h] using hStray1
    obtain ⟨CL, sigL, RL, zL, cL, hsigL_pos, hsigL_le, hCmin_le_CL, hcL_pos, hcL_le_c,
        hRL_ge1, hBA_le_RL, hA_pos, hzL_nn, hzL_ge, hCeven_le, hCodd_le, hHr_ge⟩ :=
      NearChecker.checkStrayTree_sound (np := np) (cp := cp) (op := op)
        haf_pos hbf_pos hpyth_f hSc.hk_pos hC.hgam_pos hSc.h2M_mono (by linarith [hSc.h1_3M]) hMf_Mot_q hSc.halpha_nn
        hp_lo hp_hi hSc.h2a_lt_h hr_nn hSadj hrc_Mf hrs_Mot
        hXmax_ge (ns.hX_hi jmax) (ns.hX_lo jopp) (ns.hX_hi jopp) (ns.hX_opp jmax) hB_sum
        (by rw [hrc_eq, abs_le]; constructor <;> linarith [hW_nn 0, hW_nn 2])
        (le_trans (add_le_add (hW_le_X 0) (hW_le_X 2)) hop_caps.2.2.2.2.1)
        (by rw [hrc_eq]; rcases le_total (W 2) (W 0) with h | h
            · rw [abs_of_nonneg (by linarith)]; linarith [hW_le_X 0, hop_caps.1]
            · rw [abs_of_nonpos (by linarith)]; linarith [hW_le_X 2, hop_caps.2.1])
        (by rw [hrs_eq, abs_le]; constructor <;> linarith)
        (by have : (W1' + W3') - (W 1 + W 3) ≤ (np.etaTorq : ℝ) := by
              linarith [le_abs_self (W1' - W 1), le_abs_self (W3' - W 3), hW13_l1, hdel_eta]
            linarith [hW_le_X 1, hW_le_X 3, hop_caps.2.2.2.2.2.1])
        (by rw [hrs_eq]; rcases le_total W3' W1' with h | h
            · rw [abs_of_nonneg (by linarith)]; linarith
            · rw [abs_of_nonpos (by linarith)]; linarith)
        hAB_q (if !isOrient1 then strayTree0 else strayTree1)
        (np.h - np.alpha) NearChecker.pi4UpQ 0 op.rTop
        (by push_cast; rfl) (le_refl _) (by norm_num)
        (by push_cast; exact hp_lo) (le_of_lt (lt_of_le_of_lt hp_hi (by simpa [NearChecker.pi4UpQ] using TrigBounds.pi_div_four_lt)))
        (by push_cast; exact hr_nn) hr_top hst_chk
    -- Construct ideal folded vector ze = Re * Hr_vec / Hr (with ‖ze‖ = Re ≤ pMax)!
    let Re : ℝ := Real.sqrt (af ^ 2 * c ^ 2 + bf ^ 2 * s ^ 2)
    let Hr : ℝ := Real.sqrt (af ^ 2 * c ^ 2 * A ^ 2 + bf ^ 2 * s ^ 2 * B ^ 2)
    have hRe_pos : 0 < Re := Real.sqrt_pos.mpr (by positivity)
    have hHr_pos : 0 < Hr := Real.sqrt_pos.mpr (by positivity)
    have hRe_le_pMax : Re ≤ pMax := by
      have hpMax_pos : 0 < pMax := lt_of_lt_of_le hC.ha_pos (le_max_left _ _)
      have h1 : af ≤ pMax := by simp only [af, pMax, op, NearChecker.orientParams]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
      have h2 : bf ≤ pMax := by simp only [bf, pMax, op, NearChecker.orientParams]; split_ifs <;> [exact le_max_right _ _; exact le_max_left _ _]
      have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq p
      have haf2 : af ^ 2 ≤ pMax ^ 2 := by nlinarith only [h1, haf_pos]
      have hbf2 : bf ^ 2 ≤ pMax ^ 2 := by nlinarith only [h2, hbf_pos]
      exact Real.sqrt_le_iff.mpr ⟨le_of_lt hpMax_pos, by nlinarith only [haf2, hbf2, hcs, sq_nonneg c, sq_nonneg s]⟩
    let chi : ℝ := Re * (af * c * A) / Hr
    let psi : ℝ := Re * (bf * s * B) / Hr
    let ze : ℂ := (chi : ℂ) + (psi : ℂ) * Complex.I
    have hze_norm : ‖ze‖ = Re := by
      have hsq : ‖ze‖ ^ 2 = Re ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [ze, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one, zero_add]
        simp only [chi, psi]
        have hHr2 : Hr ^ 2 = af ^ 2 * c ^ 2 * A ^ 2 + bf ^ 2 * s ^ 2 * B ^ 2 := Real.sq_sqrt (by positivity)
        field_simp [ne_of_gt hHr_pos]; linear_combination -Re ^ 2 * hHr2
      exact (sq_eq_sq₀ (norm_nonneg ze) (le_of_lt hRe_pos)).mp hsq
    -- Unfold ze back to global frame fe:
    let rotFactor : ℂ := match me with | 0 => 1 | 1 => Complex.I | 2 => -1 | 3 => -Complex.I
    let fe : ℂ := rotFactor * (if 0 ≤ ve then ze else starRingEnd ℂ ze)
    have hrot_norm : ‖rotFactor‖ = 1 := by
      have hme4 : me = 0 ∨ me = 1 ∨ me = 2 ∨ me = 3 := (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) me
      rcases hme4 with rfl | rfl | rfl | rfl <;> simp [rotFactor]
    have hfe_norm : ‖fe‖ ≤ pMax := by
      rw [show fe = rotFactor * _ from rfl, norm_mul, hrot_norm, one_mul]
      split_ifs <;> [rw [hze_norm]; rw [Complex.norm_conj, hze_norm]] <;> exact hRe_le_pMax
    -- Verify ‖fe - fB p_a‖^2 = ‖ze - fMain af bf k ell0f ell1f r (sgn * t_a)‖^2 for p_a ∈ Bg (perm r)!
    have hnorm_fold : ∀ (r : Fin 4), ∀ pa ∈ Bg (perm r),
        ‖fe - fB pa‖ ^ 2 = ‖ze - NearMain.fMain af bf k ell0f ell1f r (sgn * ns.t pa)‖ ^ 2 := by
      intro r pa ha
      have hja : ns.j pa = perm r := (Finset.mem_filter.mp ha).2
      have hfe_eq : fe - fB pa = rotFactor * (if 0 ≤ ve then ze - NearMain.fMain af bf k ell0f ell1f r (sgn * ns.t pa)
          else starRingEnd ℂ (ze - NearMain.fMain af bf k ell0f ell1f r (sgn * ns.t pa))) := by
        simp only [fe, fB, hja]
        have hf_match : NearMain.fMain a b k ell0 ell1 (perm r) (ns.t pa) =
            rotFactor * (if 0 ≤ ve then NearMain.fMain af bf k ell0f ell1f r (sgn * ns.t pa)
              else starRingEnd ℂ (NearMain.fMain af bf k ell0f ell1f r (sgn * ns.t pa))) := by
          have hme4 : me = 0 ∨ me = 1 ∨ me = 2 ∨ me = 3 := (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) me
          have hr4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) r
          have hb0 : ((0 : Fin 4) == 1 || (0 : Fin 4) == 3) = false := rfl
          have hb1 : ((1 : Fin 4) == 1 || (1 : Fin 4) == 3) = true := rfl
          have hb2 : ((2 : Fin 4) == 1 || (2 : Fin 4) == 3) = false := rfl
          have hb3 : ((3 : Fin 4) == 1 || (3 : Fin 4) == 3) = true := rfl
          simp only [perm, sgn, af, bf, ell0f, ell1f, op, NearChecker.orientParams, isOrient1, rotFactor]
          rcases hme4 with rfl | rfl | rfl | rfl <;>
            simp only [hb0, hb1, hb2, hb3, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
            rcases hr4 with rfl | rfl | rfl | rfl <;> split_ifs <;>
            simp only [Fin.reduceAdd, Fin.reduceSub, one_mul, neg_one_mul,
              NearMain.fMain, NearMain.F0, NearMain.F1] <;>
            apply Complex.ext <;>
            simp only [Complex.add_re, Complex.add_im,
              Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
              Complex.conj_re, Complex.conj_im] <;>
            ring
        rw [hf_match]; split_ifs <;> [ring; (rw [map_sub]; ring)]
      rw [hfe_eq, norm_mul, hrot_norm, one_mul]
      split_ifs <;> [rfl; rw [Complex.norm_conj]]
    -- Apply stray_edge_taylor_bound to EVERY a ∈ Bg (perm r), sum over B, and bound all 3 terms!
    let We : ℝ := CL / sigL
    have hsigL_le_2s : sigL ≤ min 1 (2 * s) := by
      have hsin_le1 : Real.sin (2 * (p - (np.alpha : ℝ))) ≤ 1 := Real.sin_le_one _
      have hsin_le2s : Real.sin (2 * (p - (np.alpha : ℝ))) ≤ 2 * s := by
        have h1 : Real.sin (2 * (p - (np.alpha : ℝ))) ≤ Real.sin (2 * p) :=
          Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.pi_pos, hSc.h2a_lt_h, hSc.halpha_nn], by linarith [hSc.halpha_nn]⟩
            ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith [hSc.halpha_nn])
        have h2 : Real.sin (2 * p) = 2 * s * c := Real.sin_two_mul p
        have hc_le1 : c ≤ 1 := Real.cos_le_one p
        nlinarith only [h1, h2, hc_le1, hs_pos]
      exact le_min (le_trans hsigL_le hsin_le1) (le_trans hsigL_le hsin_le2s)
    have hWe_ge_Cmin : Cmin ≤ We := by
      simp only [We]; rw [le_div_iff₀ hsigL_pos]
      have h1 : sigL ≤ 1 := le_trans hsigL_le_2s (min_le_left _ _)
      nlinarith only [h1, hCmin_le_CL, hC.hCmin_pos]
    have hWese_ge : Cmin / 2 ≤ We * s := by
      simp only [We]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) hsigL_pos]
      have h1 : sigL ≤ 2 * s := le_trans hsigL_le_2s (min_le_right _ _)
      have h2 : Cmin * sigL ≤ CL * (2 * s) :=
        mul_le_mul hCmin_le_CL h1 (le_of_lt hsigL_pos) (le_trans (le_of_lt hC.hCmin_pos) hCmin_le_CL)
      linarith only [h2]
    have hsigL_le_abs : sigL ≤ |Real.sin (2 * ns.u e)| := by
      have h1 : 2 * (p - (np.alpha : ℝ)) ≤ 2 * |ns.u e| := by linarith [hdist_bnd.2]
      have h2 : 2 * |ns.u e| ≤ Real.pi / 2 := by
        have : |ns.u e| ≤ Real.pi / 4 := abs_le.mpr ⟨ns.hu_lo e, ns.hu_hi e⟩
        linarith
      have h3 : Real.sin (2 * (p - (np.alpha : ℝ))) ≤ Real.sin (2 * |ns.u e|) :=
        Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos, hSc.h2a_lt_h, hSc.halpha_nn], by linarith [hSc.halpha_nn]⟩
          ⟨by linarith [Real.pi_pos, abs_nonneg (ns.u e)], h2⟩ h1
      have h4 : Real.sin (2 * |ns.u e|) = |Real.sin (2 * ns.u e)| := by
        rcases le_total 0 (ns.u e) with h | h
        · rw [abs_of_nonneg h] at h2 ⊢
          rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos, h2]))]
        · rw [abs_of_nonpos h] at h2 ⊢
          rw [show 2 * -ns.u e = -(2 * ns.u e) by ring, Real.sin_neg]
          have hnn : 0 ≤ -Real.sin (2 * ns.u e) := by
            rw [← Real.sin_neg]; exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos, h2])
          rw [abs_of_nonpos (by linarith)]
      linarith
    refine ⟨fe, We, s, hfe_norm, hWe_ge_Cmin, hs_pos, hWese_ge, ?_⟩
    -- Compute the folded sum of L_r(sgn * t_a) over all a ∈ B:
    have hsum_L : 2 * ∑ a ∈ ns.B, T.N e a * Real.cos (T.θ e - T.θ a) * ‖fe - fB a‖ ^ 2 +
        4 * ∑ a ∈ ns.B, T.N a e * NearMain.gVir (ns.t a) * Real.sin (T.θ a - T.θ e) =
        T.x e * ∑ r : Fin 4, ∑ a ∈ Bg (perm r), T.x a * T.P e a *
          (2 * Real.cos ((r.val : ℝ) * (Real.pi / 2) + sgn * ns.t a - p) *
              ‖ze - NearMain.fMain af bf k ell0f ell1f r (sgn * ns.t a)‖ ^ 2 +
           4 * NearMain.gVir (sgn * ns.t a) * Real.sin ((r.val : ℝ) * (Real.pi / 2) + sgn * ns.t a - p)) := by
      have hg_odd : ∀ x, NearMain.gVir (sgn * x) = sgn * NearMain.gVir x := fun x => by
        simp only [NearMain.gVir, sgn]; split_ifs <;> ring
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, hsum_B,
          ← (Equiv.ofBijective perm hperm_bij).sum_comp fun r => ∑ a ∈ Bg r, _]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha => ?_
      rw [hnorm_fold r a ha, hg_odd (ns.t a)]
      have hct := (hfold_trig r a ha).1
      have hst := (hfold_trig r a ha).2
      have hcos_sym : Real.cos (T.θ e - T.θ a) = Real.cos (T.θ a - T.θ e) := by
        rw [← Real.cos_neg]; congr 1; ring
      rw [hcos_sym, hct, hst, T.N_symm a e]; unfold Macrostate.N
      ring
    rw [hsum_L]
    apply mul_le_mul_of_nonneg_left _ (T.hx_nonneg e)
    -- Apply stray_edge_taylor_bound term-by-term!
    have hl0f_eq : ell0f = -(1 + k ^ 2 / (2 * bf ^ 2)) / af := by
      simp only [ell0f, af, bf, op, NearChecker.orientParams, ell0, ell1, NearChecker.caseEll0, NearChecker.caseEll1, k]
      split_ifs <;> (push_cast; ring)
    have hl1f_eq : ell1f = -(1 + k ^ 2 / (2 * af ^ 2)) / bf := by
      simp only [ell1f, af, bf, op, NearChecker.orientParams, ell0, ell1, NearChecker.caseEll0, NearChecker.caseEll1, k]
      split_ifs <;> (push_cast; ring)
    have hl0f_neg : ell0f < 0 := by simp only [ell0f]; split_ifs <;> [exact hC.hell0_neg; exact hC.hell1_neg]
    have hl1f_neg : ell1f < 0 := by simp only [ell1f]; split_ifs <;> [exact hC.hell1_neg; exact hC.hell0_neg]
    have hl0f_Th : ell0f ^ 2 * Th ^ 2 ≤ 2 := by simp only [ell0f]; split_ifs <;> [exact hC.hell0_Th; exact hC.hell1_Th]
    have hl1f_Th : ell1f ^ 2 * Th ^ 2 ≤ 2 := by simp only [ell1f]; split_ifs <;> [exact hC.hell1_Th; exact hC.hell0_Th]
    have hpMax_f : max af bf = pMax := by
      simp only [af, bf, pMax, op, NearChecker.orientParams]; split_ifs <;> [rfl; exact max_comm _ _]
    have hKval_f : (let pM := max af bf; let eM := max (-ell0f) (-ell1f); let kM := max (k / af) (k / bf);
        let fpM := kM + 2 * eM * Th; let d1 := 4 * pM * fpM; let d2 := 2 * fpM ^ 2 + 8 * pM * eM;
        4 * pM ^ 2 + 4 + 10 * Th + 2 * d1 + d2) = Kval := by
      have heM : max (-ell0f) (-ell1f) = max (-ell0) (-ell1) := by
        simp only [ell0f, ell1f]; split_ifs <;> [rfl; exact max_comm _ _]
      have hkM : max (k / af) (k / bf) = max (k / a) (k / b) := by
        simp only [af, bf, op, NearChecker.orientParams]; split_ifs <;> [rfl; exact max_comm _ _]
      dsimp only; rw [hpMax_f, heM, hkM]
      simp only [Kval, NearChecker.caseKval, pMax, Th, ell0, ell1, a, b, k]
      simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_neg, Rat.cast_max, Rat.cast_ofNat]
      ring
    -- Define L0 r and L'0 r:
    let L0 : Fin 4 → ℝ := fun r =>
      2 * Real.cos ((r.val : ℝ) * (Real.pi / 2) - p) * ‖ze - NearMain.fMain af bf k ell0f ell1f r 0‖ ^ 2
    let L'0 : Fin 4 → ℝ := fun r => match r with
      | 0 => 2 * s * (af ^ 2 + Re ^ 2 - 2) - 4 * af * chi * s - 4 * (k / bf) * c * psi
      | 1 => -2 * c * (bf ^ 2 + Re ^ 2 - 2) + 4 * bf * c * psi + 4 * (k / af) * s * chi
      | 2 => -2 * s * (af ^ 2 + Re ^ 2 - 2) - 4 * af * chi * s - 4 * (k / bf) * c * psi
      | 3 => 2 * c * (bf ^ 2 + Re ^ 2 - 2) + 4 * bf * c * psi + 4 * (k / af) * s * chi
    have htay_sum : ∑ r : Fin 4, ∑ a ∈ Bg (perm r), T.x a * T.P e a *
          (2 * Real.cos ((r.val : ℝ) * (Real.pi / 2) + sgn * ns.t a - p) *
              ‖ze - NearMain.fMain af bf k ell0f ell1f r (sgn * ns.t a)‖ ^ 2 +
           4 * NearMain.gVir (sgn * ns.t a) * Real.sin ((r.val : ℝ) * (Real.pi / 2) + sgn * ns.t a - p)) ≤
        (∑ r : Fin 4, W r * L0 r) +
        (∑ r : Fin 4, |L'0 r| * ∑ a ∈ Bg (perm r), T.x a * |ns.t a|) +
        Kval * ns.V := by
      have h1 : ∀ r : Fin 4, ∀ a ∈ Bg (perm r),
          2 * Real.cos ((r.val : ℝ) * (Real.pi / 2) + sgn * ns.t a - p) *
              ‖ze - NearMain.fMain af bf k ell0f ell1f r (sgn * ns.t a)‖ ^ 2 +
            4 * NearMain.gVir (sgn * ns.t a) * Real.sin ((r.val : ℝ) * (Real.pi / 2) + sgn * ns.t a - p) ≤
          L0 r + |L'0 r| * |ns.t a| + Kval * (ns.t a) ^ 2 := by
        intro r a ha
        have htb : |sgn * ns.t a| ≤ Th := by
          rw [abs_mul, show |sgn| = 1 by simp only [sgn]; split_ifs <;> norm_num, one_mul]
          exact ns.ht_bound a (Finset.mem_filter.mp ha).1
        have hst := stray_edge_taylor_bound (p := p) haf_pos hbf_pos hSc.hk_pos (by linarith [hSc.hh_pos, hSc.halpha_nn])
          hSc.h2Th2 hl0f_eq hl1f_eq hl0f_neg hl1f_neg hl0f_Th hl1f_Th (by rw [hze_norm, hpMax_f]; exact hRe_le_pMax) r (sgn * ns.t a) htb
        dsimp only at hst
        rw [hKval_f, hze_norm] at hst
        have hL0_match : (2 * Real.cos ((r.val : ℝ) * (Real.pi / 2) + 0 - p) * ‖ze - NearMain.fMain af bf k ell0f ell1f r 0‖ ^ 2 +
            4 * NearMain.gVir 0 * Real.sin ((r.val : ℝ) * (Real.pi / 2) + 0 - p)) = L0 r := by
          simp only [L0, NearMain.gVir, add_zero, zero_pow (by norm_num : 3 ≠ 0), mul_zero, sub_zero, zero_mul]
        rw [hL0_match] at hst
        have hsq : (sgn * ns.t a) ^ 2 = (ns.t a) ^ 2 := by rw [mul_pow, show sgn ^ 2 = 1 by simp only [sgn]; split_ifs <;> norm_num, one_mul]
        have hlin : L'0 r * (sgn * ns.t a) ≤ |L'0 r| * |ns.t a| := by
          calc L'0 r * (sgn * ns.t a) ≤ |L'0 r * (sgn * ns.t a)| := le_abs_self _
            _ = |L'0 r| * |ns.t a| := by rw [abs_mul, abs_mul, show |sgn| = 1 by simp only [sgn]; split_ifs <;> norm_num, one_mul]
        have hL'0_eq : ∀ r' : Fin 4, (match r' with
            | 0 => 2 * Real.sin p * (af ^ 2 + Re ^ 2 - 2) - 4 * af * ze.re * Real.sin p - 4 * ((np.k : ℝ) / bf) * Real.cos p * ze.im
            | 1 => -2 * Real.cos p * (bf ^ 2 + Re ^ 2 - 2) + 4 * bf * Real.cos p * ze.im + 4 * ((np.k : ℝ) / af) * Real.sin p * ze.re
            | 2 => -2 * Real.sin p * (af ^ 2 + Re ^ 2 - 2) - 4 * af * ze.re * Real.sin p - 4 * ((np.k : ℝ) / bf) * Real.cos p * ze.im
            | 3 => 2 * Real.cos p * (bf ^ 2 + Re ^ 2 - 2) + 4 * bf * Real.cos p * ze.im + 4 * ((np.k : ℝ) / af) * Real.sin p * ze.re) = L'0 r' := fun r' => by
          rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) r' with rfl | rfl | rfl | rfl <;>
            simp only [L'0, ze, c, s, k, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one, zero_add] <;>
            ring
        rw [hL'0_eq r, hsq] at hst
        change _ ≤ _ at hst
        linarith only [hst, hlin]
      have h2 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) fun r _ =>
        Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h1 r a ha) (mul_nonneg (T.hx_nonneg a) (T.hP_nonneg e a))
      have h2_rhs : ∑ r : Fin 4, ∑ a ∈ Bg (perm r), T.x a * T.P e a * (L0 r + |L'0 r| * |ns.t a| + Kval * (ns.t a) ^ 2) =
          (∑ r : Fin 4, ∑ a ∈ Bg (perm r), T.x a * T.P e a * L0 r) +
          (∑ r : Fin 4, ∑ a ∈ Bg (perm r), T.x a * T.P e a * (|L'0 r| * |ns.t a|)) +
          (∑ r : Fin 4, ∑ a ∈ Bg (perm r), T.x a * T.P e a * (Kval * (ns.t a) ^ 2)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
      rw [h2_rhs] at h2
      have hp1 : ∑ r : Fin 4, ∑ a ∈ Bg (perm r), T.x a * T.P e a * L0 r = ∑ r : Fin 4, W r * L0 r := by
        refine Finset.sum_congr rfl fun r _ => by rw [← Finset.sum_mul]
      have hp2 : ∑ r : Fin 4, ∑ a ∈ Bg (perm r), T.x a * T.P e a * (|L'0 r| * |ns.t a|) ≤
          ∑ r : Fin 4, |L'0 r| * ∑ a ∈ Bg (perm r), T.x a * |ns.t a| := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ => ?_
        have hP1 : T.x a * T.P e a ≤ T.x a := mul_le_of_le_one_right (T.hx_nonneg a) (T.hP_le_one e a)
        have hmul := mul_le_mul_of_nonneg_right hP1 (mul_nonneg (abs_nonneg (L'0 r)) (abs_nonneg (ns.t a)))
        linarith only [hmul]
      have hp3 : ∑ r : Fin 4, ∑ a ∈ Bg (perm r), T.x a * T.P e a * (Kval * (ns.t a) ^ 2) ≤ Kval * ns.V := by
        have hK_nn : 0 ≤ Kval := by
          rw [← hKval_f]; have hpM : 0 < max af bf := lt_of_lt_of_le haf_pos (le_max_left _ _)
          have heM : 0 < max (-ell0f) (-ell1f) := lt_of_lt_of_le (by linarith) (le_max_left _ _)
          have hkM : 0 < max (k / af) (k / bf) := lt_of_lt_of_le (div_pos hSc.hk_pos haf_pos) (le_max_left _ _)
          have hTh_nn : 0 ≤ Th := by linarith [hSc.hh_pos, hSc.halpha_nn]
          positivity
        rw [ns.hV_def, hsum_B, ← (Equiv.ofBijective perm hperm_bij).sum_comp fun r => ∑ a ∈ Bg r, T.x a * (ns.t a) ^ 2, Finset.mul_sum]
        refine Finset.sum_le_sum fun r _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ => ?_
        have hP1 : T.x a * T.P e a ≤ T.x a := mul_le_of_le_one_right (T.hx_nonneg a) (T.hP_le_one e a)
        have hmul := mul_le_mul_of_nonneg_right hP1 (mul_nonneg hK_nn (sq_nonneg (ns.t a)))
        linarith only [hmul]
      linarith only [h2, hp1, hp2, hp3]
    -- Bound ∑ W r * L0 r = 2 G_ideal(W~, ze) + torque error!
    have hL0_vals : L0 0 = 2 * c * (Re ^ 2 + af ^ 2 - 2 * af * chi) ∧
        L0 1 = 2 * s * (Re ^ 2 + bf ^ 2 - 2 * bf * psi) ∧
        L0 2 = -2 * c * (Re ^ 2 + af ^ 2 + 2 * af * chi) ∧
        L0 3 = -2 * s * (Re ^ 2 + bf ^ 2 + 2 * bf * psi) := by
      have hre2 : chi ^ 2 + psi ^ 2 = Re ^ 2 := by
        rw [← hze_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [ze, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
      have hnorm0 : ∀ rx ry : ℝ, ‖ze - ((rx : ℂ) + (ry : ℂ) * Complex.I)‖ ^ 2 = Re ^ 2 + rx ^ 2 + ry ^ 2 - 2 * rx * chi - 2 * ry * psi := by
        intro rx ry; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [ze, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; linear_combination hre2
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [L0, Fin.val_zero, Nat.cast_zero, zero_mul, zero_sub, Real.cos_neg, NearMain.fMain, NearMain.F0,
          zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, c]
        rw [hnorm0 af 0]; ring
      · simp only [L0, Fin.val_one, Nat.cast_one, one_mul, Real.cos_pi_div_two_sub, NearMain.fMain, NearMain.F1,
          zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, s]
        rw [show Complex.I * ((bf : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = ((0 : ℝ) : ℂ) + (bf : ℂ) * Complex.I by push_cast; ring]
        rw [hnorm0 0 bf]; ring
      · simp only [L0, Fin.val_two, Nat.cast_ofNat, NearMain.fMain, NearMain.F0,
          zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, c]
        rw [show (2 : ℝ) * (Real.pi / 2) - p = Real.pi - p by ring, Real.cos_pi_sub]
        rw [show -((af : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = ((-af : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I by push_cast; ring]
        rw [hnorm0 (-af) 0]; ring
      · have h3v : ((3 : Fin 4).val : ℝ) = 3 := by norm_num
        simp only [L0, h3v, NearMain.fMain, NearMain.F1,
          zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, s]
        rw [show (3 : ℝ) * (Real.pi / 2) - p = (Real.pi / 2 - p) + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two_sub]
        rw [show -(Complex.I * ((bf : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) = ((0 : ℝ) : ℂ) + ((-bf : ℝ) : ℂ) * Complex.I by push_cast; ring]
        rw [hnorm0 0 (-bf)]; ring
    have hG_ideal : W 0 * L0 0 + W1' * L0 1 + W 2 * L0 2 + W3' * L0 3 ≤ -2 * (cp.gam : ℝ) * We ^ 2 * s ^ 2 := by
      have hRe2_eq : Re ^ 2 = af ^ 2 * c ^ 2 + bf ^ 2 * s ^ 2 := Real.sq_sqrt (by positivity)
      have hHr2_eq : Hr ^ 2 = af ^ 2 * c ^ 2 * A ^ 2 + bf ^ 2 * s ^ 2 * B ^ 2 := Real.sq_sqrt (by positivity)
      have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq p
      -- Exact algebraic miracle: c(W0 - W2)(Re^2 + af^2) + s(W1' - W3')(Re^2 + bf^2) = ((W0 - W2)/c) * 2 Re^2!
      have hid : W 0 * L0 0 + W1' * L0 1 + W 2 * L0 2 + W3' * L0 3 =
          4 * ((W 0 - W 2) / c) * Re ^ 2 - 4 * Re * Hr := by
        rw [hL0_vals.1, hL0_vals.2.1, hL0_vals.2.2.1, hL0_vals.2.2.2]
        have h1 : 2 * c * (W 0 - W 2) * (Re ^ 2 + af ^ 2) + 2 * s * (W1' - W3') * (Re ^ 2 + bf ^ 2) =
            4 * ((W 0 - W 2) / c) * Re ^ 2 := by
          rw [hW13_y]; simp only [y]; field_simp [ne_of_gt hc_pos]; linear_combination 2 * (W 0 - W 2) * (Re ^ 2 * hcs - hRe2_eq)
        have h2 : -4 * af * c * (W 0 + W 2) * chi - 4 * bf * s * (W1' + W3') * psi = -4 * Re * Hr := by
          have hnum : -4 * af * c * A * (Re * (af * c * A)) - 4 * bf * s * B * (Re * (bf * s * B)) = -4 * Re * Hr ^ 2 := by
            linear_combination 4 * Re * hHr2_eq
          change -4 * af * c * A * chi - 4 * bf * s * B * psi = -4 * Re * Hr
          simp only [chi, psi]
          rw [show -4 * af * c * A * (Re * (af * c * A) / Hr) - 4 * bf * s * B * (Re * (bf * s * B) / Hr) =
              (-4 * af * c * A * (Re * (af * c * A)) - 4 * bf * s * B * (Re * (bf * s * B))) / Hr by ring, hnum]
          field_simp [ne_of_gt hHr_pos]
        linarith
      rw [hid]
      have h1 : (W 0 - W 2) / c ≤ r := by simp only [r]; exact div_le_div_of_nonneg_right (le_abs_self _) (le_of_lt hc_pos)
      have h2 : 4 * ((W 0 - W 2) / c) * Re ^ 2 - 4 * Re * Hr ≤ -4 * Re * (Hr - r * Re) := by nlinarith only [h1, sq_nonneg Re]
      have h3 : -4 * Re * (Hr - r * Re) ≤ -2 * (cp.gam : ℝ) * We ^ 2 * s ^ 2 := by
        simp only [We]
        have h4 : (cp.gam : ℝ) / (2 * Re) * (CL / sigL) ^ 2 * s ^ 2 ≤ Hr - r * Re := by linarith [hHr_ge]
        have h5 := mul_le_mul_of_nonneg_left h4 (by linarith [hRe_pos] : 0 ≤ 4 * Re)
        have h6 : 4 * Re * ((cp.gam : ℝ) / (2 * Re) * (CL / sigL) ^ 2 * s ^ 2) = 2 * (cp.gam : ℝ) * (CL / sigL) ^ 2 * s ^ 2 := by
          field_simp [ne_of_gt hRe_pos]; ring
        linarith
      linarith
    -- Bound torque error (W 1 - W1') L0 1 + (W 3 - W3') L0 3 AND derivative |L'0 r|!
    have hpsi_nn : 0 ≤ psi := by
      have hB_nn : 0 ≤ B := add_nonneg hW1'_nn hW3'_nn
      simp only [psi]; positivity
    have hchi_nn : 0 ≤ chi := by
      have hA_nn : 0 ≤ A := add_nonneg (hW_nn 0) (hW_nn 2)
      simp only [chi]; positivity
    have hchi_le_Re : chi ≤ Re := by
      have : chi ^ 2 ≤ Re ^ 2 := by
        have hre2 : chi ^ 2 + psi ^ 2 = Re ^ 2 := by
          rw [← hze_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [ze, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
        linarith [sq_nonneg psi]
      exact le_of_sq_le_sq this (le_of_lt hRe_pos)
    have hpsi_le_Re : psi ≤ Re := by
      have : psi ^ 2 ≤ Re ^ 2 := by
        have hre2 : chi ^ 2 + psi ^ 2 = Re ^ 2 := by
          rw [← hze_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [ze, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
        linarith [sq_nonneg chi]
      exact le_of_sq_le_sq this (le_of_lt hRe_pos)
    have hcpsi_le : c * psi ≤ Re * (bf / af) * RL * s := by
      -- c * psi = (bf / af) * (B / A) * s * chi ≤ (bf / af) * RL * s * Re!
      have hrel : c * psi = (bf / af) * (B / A) * s * chi := by
        simp only [chi, psi]; field_simp [ne_of_gt haf_pos, ne_of_gt hA_pos, ne_of_gt hHr_pos]
        rw [mul_div_cancel_right₀ _ (ne_of_gt hA_pos)]
      rw [hrel]
      have h1 : B / A ≤ RL := hBA_le_RL
      have h2 : 0 ≤ (bf / af) * s := by positivity
      have h3 : 0 ≤ B / A := div_nonneg (add_nonneg hW1'_nn hW3'_nn) (le_of_lt hA_pos)
      have h4 : (B / A) * chi ≤ RL * Re := mul_le_mul h1 hchi_le_Re hchi_nn (le_trans h3 h1)
      have h5 := mul_le_mul_of_nonneg_left h4 h2
      linarith only [h5]
    have hpsi_le_zL : psi ≤ zL := by
      have h1 : psi ≤ Re * (bf / af) * RL * s / c := (le_div_iff₀ hc_pos).mpr (by linarith)
      exact le_trans (le_min hpsi_le_Re h1) hzL_ge
    have htorq_L0 : (W 1 - W1') * L0 1 + (W 3 - W3') * L0 3 ≤
        2 * (Re ^ 2 + bf ^ 2 + 2 * bf * zL) / c * s * Real.sqrt ns.V +
        8 * (NearChecker.rt2UpQ : ℝ) * pMax ^ 2 * s * ns.b := by
      have hmax_L : max |L0 1| |L0 3| ≤ 2 * s * (Re ^ 2 + bf ^ 2 + 2 * bf * psi) := by
        rw [hL0_vals.2.1, hL0_vals.2.2.2]
        have h1 : |2 * s * (Re ^ 2 + bf ^ 2 - 2 * bf * psi)| ≤ 2 * s * (Re ^ 2 + bf ^ 2 + 2 * bf * psi) := by
          rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * s)]
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          rw [abs_le]; constructor <;> nlinarith only [sq_nonneg (Re - bf), hpsi_le_Re, hpsi_nn, hbf_pos]
        have h3 : |-2 * s * (Re ^ 2 + bf ^ 2 + 2 * bf * psi)| = 2 * s * (Re ^ 2 + bf ^ 2 + 2 * bf * psi) := by
          rw [show -2 * s * (Re ^ 2 + bf ^ 2 + 2 * bf * psi) = -(2 * s * (Re ^ 2 + bf ^ 2 + 2 * bf * psi)) by ring,
              abs_neg, abs_of_nonneg (by positivity)]
        exact max_le h1 (le_of_eq h3)
      have hlin : (W 1 - W1') * L0 1 + (W 3 - W3') * L0 3 ≤ (|W1' - W 1| + |W3' - W 3|) * (2 * s * (Re ^ 2 + bf ^ 2 + 2 * bf * psi)) := by
        have h1 : (W 1 - W1') * L0 1 ≤ |W1' - W 1| * |L0 1| := by
          calc (W 1 - W1') * L0 1 ≤ |(W 1 - W1') * L0 1| := le_abs_self _
            _ = |W1' - W 1| * |L0 1| := by rw [abs_mul, abs_sub_comm]
        have h3 : (W 3 - W3') * L0 3 ≤ |W3' - W 3| * |L0 3| := by
          calc (W 3 - W3') * L0 3 ≤ |(W 3 - W3') * L0 3| := le_abs_self _
            _ = |W3' - W 3| * |L0 3| := by rw [abs_mul, abs_sub_comm]
        have hm1 : |L0 1| ≤ 2 * s * (Re ^ 2 + bf ^ 2 + 2 * bf * psi) := le_trans (le_max_left _ _) hmax_L
        have hm3 : |L0 3| ≤ 2 * s * (Re ^ 2 + bf ^ 2 + 2 * bf * psi) := le_trans (le_max_right _ _) hmax_L
        nlinarith only [h1, h3, hm1, hm3, abs_nonneg (W1' - W 1), abs_nonneg (W3' - W 3)]
      rw [hW13_l1] at hlin
      have hV_term : (Real.sqrt ns.V / c) * (2 * s * (Re ^ 2 + bf ^ 2 + 2 * bf * psi)) ≤
          2 * (Re ^ 2 + bf ^ 2 + 2 * bf * zL) / c * s * Real.sqrt ns.V := by
        have hnum : Re ^ 2 + bf ^ 2 + 2 * bf * psi ≤ Re ^ 2 + bf ^ 2 + 2 * bf * zL := by nlinarith only [hpsi_le_zL, hbf_pos]
        have h1 : 0 ≤ Real.sqrt ns.V / c * (2 * s) := by positivity
        have h2 : (Real.sqrt ns.V / c) * (2 * s * (Re ^ 2 + bf ^ 2 + 2 * bf * zL)) =
            2 * (Re ^ 2 + bf ^ 2 + 2 * bf * zL) / c * s * Real.sqrt ns.V := by ring
        nlinarith only [hnum, h1, h2]
      have hb_term : (ns.b / c) * (2 * s * (Re ^ 2 + bf ^ 2 + 2 * bf * psi)) ≤
          8 * (NearChecker.rt2UpQ : ℝ) * pMax ^ 2 * s * ns.b := by
        have hbf_le : bf ≤ pMax := by simp only [bf, pMax, op, NearChecker.orientParams]; split_ifs <;> [exact le_max_right _ _; exact le_max_left _ _]
        have h1 : Re ^ 2 + bf ^ 2 + 2 * bf * psi ≤ 4 * pMax ^ 2 := by nlinarith only [hRe_le_pMax, hbf_le, hpsi_le_Re, hRe_pos, hbf_pos, hpsi_nn]
        have h2 : 1 / c ≤ (NearChecker.rt2UpQ : ℝ) := by
          rw [div_le_iff₀ hc_pos]
          have hrt_pos : (0 : ℝ) < (NearChecker.rt2UpQ : ℝ) := by norm_num [NearChecker.rt2UpQ]
          have := mul_le_mul_of_nonneg_left hc_ge_rt2 (le_of_lt hrt_pos)
          rw [mul_one_div, div_self (ne_of_gt hrt_pos)] at this
          linarith only [this]
        have hb_nn : 0 ≤ ns.b := by rw [ns.hb_def]; exact Finset.sum_nonneg fun e' _ => T.hx_nonneg e'
        have h3 : (ns.b / c) * (2 * s * (4 * pMax ^ 2)) = (1 / c) * (8 * pMax ^ 2 * s * ns.b) := by ring
        have h4 : 0 ≤ 8 * pMax ^ 2 * s * ns.b := by positivity
        have h5 : (ns.b / c) * (2 * s * (Re ^ 2 + bf ^ 2 + 2 * bf * psi)) ≤ (ns.b / c) * (2 * s * (4 * pMax ^ 2)) := by
          have hbc : 0 ≤ (ns.b / c) * (2 * s) := mul_nonneg (div_nonneg hb_nn (le_of_lt hc_pos)) (by linarith only [hs_pos])
          nlinarith only [h1, hbc]
        nlinarith only [h2, h3, h4, h5]
      have hsplit : (Real.sqrt ns.V + ns.b) / c * (2 * s * (Re ^ 2 + bf ^ 2 + 2 * bf * psi)) =
          (Real.sqrt ns.V / c) * (2 * s * (Re ^ 2 + bf ^ 2 + 2 * bf * psi)) +
          (ns.b / c) * (2 * s * (Re ^ 2 + bf ^ 2 + 2 * bf * psi)) := by ring
      have hmul := mul_le_mul_of_nonneg_right hdel_le (by positivity : 0 ≤ 2 * s * (Re ^ 2 + bf ^ 2 + 2 * bf * psi))
      linarith
    -- Bound |L'0 r| + Ctorq ≤ CL * s for ALL r : Fin 4!
    have hL'0_le : ∀ r : Fin 4, |L'0 r| + 2 * (Re ^ 2 + bf ^ 2 + 2 * bf * zL) / c * s ≤ CL * s := by
      have hRe2_eq : Re ^ 2 = af ^ 2 * c ^ 2 + bf ^ 2 * s ^ 2 := Real.sq_sqrt (by positivity)
      have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq p
      have heven_id : af ^ 2 + Re ^ 2 - 2 = (af ^ 2 - bf ^ 2) * c ^ 2 := by
        linear_combination hRe2_eq + hpyth_f + bf ^ 2 * hcs
      have hodd_id : bf ^ 2 + Re ^ 2 - 2 = (bf ^ 2 - af ^ 2) * s ^ 2 := by
        linear_combination hRe2_eq + hpyth_f + af ^ 2 * hcs
      have hk_pos : 0 < k := hSc.hk_pos
      have hc2_le1 : c ^ 2 ≤ 1 := by nlinarith only [Real.cos_le_one p, Real.neg_one_le_cos p]
      have hc_le1 : c ≤ 1 := Real.cos_le_one p
      have hr4 : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by decide
      intro r
      rcases hr4 r with rfl | rfl | rfl | rfl
      · -- r = 0
        have habs : |L'0 0| ≤ (2 * (|af ^ 2 - bf ^ 2| + 2 * af * Re) + 4 * (k / bf) * (Re * (bf / af) * RL)) * s := by
          simp only [L'0, heven_id]
          have h1 : |2 * s * ((af ^ 2 - bf ^ 2) * c ^ 2)| ≤ 2 * |af ^ 2 - bf ^ 2| * s := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hs_pos, abs_of_nonneg (sq_nonneg c)]
            have ha := mul_le_mul_of_nonneg_left hc2_le1 (mul_nonneg (by linarith only [hs_pos] : 0 ≤ 2 * s) (abs_nonneg (af ^ 2 - bf ^ 2)))
            linarith only [ha]
          have h2 : |4 * af * chi * s| ≤ 4 * af * Re * s := by
            rw [abs_of_nonneg (by positivity)]; nlinarith only [hchi_le_Re, mul_nonneg (by linarith only [haf_pos] : 0 ≤ 4 * af) (le_of_lt hs_pos)]
          have h3 : |4 * (k / bf) * c * psi| ≤ 4 * (k / bf) * (Re * (bf / af) * RL) * s := by
            rw [abs_of_nonneg (by positivity)]; have hk0 : 0 ≤ 4 * (k / bf) := by positivity
            nlinarith only [hcpsi_le, hk0]
          have htri1 := abs_sub (2 * s * ((af ^ 2 - bf ^ 2) * c ^ 2) - 4 * af * chi * s) (4 * (k / bf) * c * psi)
          have htri2 := abs_sub (2 * s * ((af ^ 2 - bf ^ 2) * c ^ 2)) (4 * af * chi * s)
          linarith only [htri1, htri2, h1, h2, h3]
        have hct_le : 2 * (Re ^ 2 + bf ^ 2 + 2 * bf * zL) / c ≤ 2 * (Re ^ 2 + bf ^ 2 + 2 * bf * zL) / cL :=
          div_le_div_of_nonneg_left (by positivity) hcL_pos hcL_le_c
        have hct_s := mul_le_mul_of_nonneg_right hct_le (le_of_lt hs_pos)
        have hCe_s := mul_le_mul_of_nonneg_right hCeven_le (le_of_lt hs_pos)
        linarith only [habs, hct_s, hCe_s]
      · -- r = 1
        have habs : |L'0 1| ≤ (2 * (|bf ^ 2 - af ^ 2| * s + 2 * bf * (Re * (bf / af) * RL)) + 4 * (k / af) * Re) * s := by
          simp only [L'0, hodd_id]
          have h1 : |-2 * c * ((bf ^ 2 - af ^ 2) * s ^ 2)| ≤ 2 * |bf ^ 2 - af ^ 2| * s * s := by
            rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hc_pos, abs_of_nonneg (sq_nonneg s)]
            have ha := mul_le_mul_of_nonneg_right hc_le1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg (abs_nonneg (bf ^ 2 - af ^ 2)) (sq_nonneg s)))
            linarith only [ha]
          have h2 : |4 * bf * c * psi| ≤ 4 * bf * (Re * (bf / af) * RL) * s := by
            rw [abs_of_nonneg (by positivity)]; nlinarith only [hbf_pos, hcpsi_le]
          have h3 : |4 * (k / af) * s * chi| ≤ 4 * (k / af) * Re * s := by
            rw [abs_of_nonneg (by positivity)]; have hk1 : 0 ≤ 4 * (k / af) * s := by positivity
            nlinarith only [hchi_le_Re, hk1]
          have htri1 := abs_add_le (-2 * c * ((bf ^ 2 - af ^ 2) * s ^ 2) + 4 * bf * c * psi) (4 * (k / af) * s * chi)
          have htri2 := abs_add_le (-2 * c * ((bf ^ 2 - af ^ 2) * s ^ 2)) (4 * bf * c * psi)
          linarith only [htri1, htri2, h1, h2, h3]
        have hct_le : 2 * (Re ^ 2 + bf ^ 2 + 2 * bf * zL) / c ≤ 2 * (Re ^ 2 + bf ^ 2 + 2 * bf * zL) / cL :=
          div_le_div_of_nonneg_left (by positivity) hcL_pos hcL_le_c
        have hct_s := mul_le_mul_of_nonneg_right hct_le (le_of_lt hs_pos)
        have hCo_s := mul_le_mul_of_nonneg_right hCodd_le (le_of_lt hs_pos)
        linarith only [habs, hct_s, hCo_s]
      · -- r = 2
        have habs : |L'0 2| ≤ (2 * (|af ^ 2 - bf ^ 2| + 2 * af * Re) + 4 * (k / bf) * (Re * (bf / af) * RL)) * s := by
          simp only [L'0, heven_id]
          have h1 : |-2 * s * ((af ^ 2 - bf ^ 2) * c ^ 2)| ≤ 2 * |af ^ 2 - bf ^ 2| * s := by
            rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hs_pos, abs_of_nonneg (sq_nonneg c)]
            have ha := mul_le_mul_of_nonneg_left hc2_le1 (mul_nonneg (by linarith only [hs_pos] : 0 ≤ 2 * s) (abs_nonneg (af ^ 2 - bf ^ 2)))
            linarith only [ha]
          have h2 : |4 * af * chi * s| ≤ 4 * af * Re * s := by
            rw [abs_of_nonneg (by positivity)]; nlinarith only [hchi_le_Re, mul_nonneg (by linarith only [haf_pos] : 0 ≤ 4 * af) (le_of_lt hs_pos)]
          have h3 : |4 * (k / bf) * c * psi| ≤ 4 * (k / bf) * (Re * (bf / af) * RL) * s := by
            rw [abs_of_nonneg (by positivity)]; have hk0 : 0 ≤ 4 * (k / bf) := by positivity
            nlinarith only [hcpsi_le, hk0]
          have htri1 := abs_sub (-2 * s * ((af ^ 2 - bf ^ 2) * c ^ 2) - 4 * af * chi * s) (4 * (k / bf) * c * psi)
          have htri2 := abs_sub (-2 * s * ((af ^ 2 - bf ^ 2) * c ^ 2)) (4 * af * chi * s)
          linarith only [htri1, htri2, h1, h2, h3]
        have hct_le : 2 * (Re ^ 2 + bf ^ 2 + 2 * bf * zL) / c ≤ 2 * (Re ^ 2 + bf ^ 2 + 2 * bf * zL) / cL :=
          div_le_div_of_nonneg_left (by positivity) hcL_pos hcL_le_c
        have hct_s := mul_le_mul_of_nonneg_right hct_le (le_of_lt hs_pos)
        have hCe_s := mul_le_mul_of_nonneg_right hCeven_le (le_of_lt hs_pos)
        linarith only [habs, hct_s, hCe_s]
      · -- r = 3
        have habs : |L'0 3| ≤ (2 * (|bf ^ 2 - af ^ 2| * s + 2 * bf * (Re * (bf / af) * RL)) + 4 * (k / af) * Re) * s := by
          simp only [L'0, hodd_id]
          have h1 : |2 * c * ((bf ^ 2 - af ^ 2) * s ^ 2)| ≤ 2 * |bf ^ 2 - af ^ 2| * s * s := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hc_pos, abs_of_nonneg (sq_nonneg s)]
            have ha := mul_le_mul_of_nonneg_right hc_le1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg (abs_nonneg (bf ^ 2 - af ^ 2)) (sq_nonneg s)))
            linarith only [ha]
          have h2 : |4 * bf * c * psi| ≤ 4 * bf * (Re * (bf / af) * RL) * s := by
            rw [abs_of_nonneg (by positivity)]; nlinarith only [hbf_pos, hcpsi_le]
          have h3 : |4 * (k / af) * s * chi| ≤ 4 * (k / af) * Re * s := by
            rw [abs_of_nonneg (by positivity)]; have hk1 : 0 ≤ 4 * (k / af) * s := by positivity
            nlinarith only [hchi_le_Re, hk1]
          have htri1 := abs_add_le (2 * c * ((bf ^ 2 - af ^ 2) * s ^ 2) + 4 * bf * c * psi) (4 * (k / af) * s * chi)
          have htri2 := abs_add_le (2 * c * ((bf ^ 2 - af ^ 2) * s ^ 2)) (4 * bf * c * psi)
          linarith only [htri1, htri2, h1, h2, h3]
        have hct_le : 2 * (Re ^ 2 + bf ^ 2 + 2 * bf * zL) / c ≤ 2 * (Re ^ 2 + bf ^ 2 + 2 * bf * zL) / cL :=
          div_le_div_of_nonneg_left (by positivity) hcL_pos hcL_le_c
        have hct_s := mul_le_mul_of_nonneg_right hct_le (le_of_lt hs_pos)
        have hCo_s := mul_le_mul_of_nonneg_right hCodd_le (le_of_lt hs_pos)
        linarith only [habs, hct_s, hCo_s]
    -- Combine htay_sum, hG_ideal, htorq_L0, hL'0_le!
    have hL0_split : ∑ r : Fin 4, W r * L0 r =
        (W 0 * L0 0 + W1' * L0 1 + W 2 * L0 2 + W3' * L0 3) + ((W 1 - W1') * L0 1 + (W 3 - W3') * L0 3) := by
      rw [Fin.sum_univ_four]; ring
    have hUt_sum : ∑ r : Fin 4, ∑ a ∈ Bg (perm r), T.x a * |ns.t a| ≤ Real.sqrt ns.V := by
      rw [hsum_B (fun a => T.x a * |ns.t a|),
          ← (Equiv.ofBijective perm hperm_bij).sum_comp fun r => ∑ a ∈ Bg r, T.x a * |ns.t a|] at hUt_le
      exact hUt_le
    have hderiv_comb : (∑ r : Fin 4, |L'0 r| * ∑ a ∈ Bg (perm r), T.x a * |ns.t a|) +
        2 * (Re ^ 2 + bf ^ 2 + 2 * bf * zL) / c * s * Real.sqrt ns.V ≤ CL * s * Real.sqrt ns.V := by
      have h1 : ∑ r : Fin 4, |L'0 r| * ∑ a ∈ Bg (perm r), T.x a * |ns.t a| ≤
          (CL * s - 2 * (Re ^ 2 + bf ^ 2 + 2 * bf * zL) / c * s) * ∑ r : Fin 4, ∑ a ∈ Bg (perm r), T.x a * |ns.t a| := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ => ?_
        have hnn : 0 ≤ ∑ a ∈ Bg (perm r), T.x a * |ns.t a| := Finset.sum_nonneg fun a _ => mul_nonneg (T.hx_nonneg a) (abs_nonneg _)
        exact mul_le_mul_of_nonneg_right (by linarith [hL'0_le r]) hnn
      have h2 : 0 ≤ CL * s - 2 * (Re ^ 2 + bf ^ 2 + 2 * bf * zL) / c * s := by
        linarith [hL'0_le 0, abs_nonneg (L'0 0)]
      nlinarith only [h1, h2, hUt_sum]
    have hCL_We : CL * s * Real.sqrt ns.V ≤ We * s * |Real.sin (2 * ns.u e)| * Real.sqrt ns.V := by
      have h1 : CL ≤ We * |Real.sin (2 * ns.u e)| := by
        simp only [We]; rw [div_mul_eq_mul_div, le_div_iff₀ hsigL_pos]
        nlinarith only [hC.hCmin_pos, hCmin_le_CL, hsigL_le_abs]
      have h2 : 0 ≤ s * Real.sqrt ns.V := mul_nonneg (le_of_lt hs_pos) (Real.sqrt_nonneg _)
      nlinarith only [h1, h2]
    linarith
  -- Step 3: Assemble global trial vector f : Fin m → ℂ and apply AM-GM Absorption!
  let f : Fin m → ℂ := fun p => if hp : p ∈ ns.E then (hstray_exists p hp).choose else fB p
  let We : Fin m → ℝ := fun p => if hp : p ∈ ns.E then (hstray_exists p hp).choose_spec.choose else 0
  let se : Fin m → ℝ := fun p => if hp : p ∈ ns.E then (hstray_exists p hp).choose_spec.choose_spec.choose else 0
  have hfE_norm : ∀ e ∈ ns.E, ‖f e‖ ≤ pMax := fun e he => by
    simp only [f, he, ↓reduceDIte]; exact (hstray_exists e he).choose_spec.choose_spec.choose_spec.1
  have hWe_ge : ∀ e ∈ ns.E, Cmin ≤ We e := fun e he => by
    simp only [We, he, ↓reduceDIte]; exact (hstray_exists e he).choose_spec.choose_spec.choose_spec.2.1
  have hse_pos : ∀ e ∈ ns.E, 0 < se e := fun e he => by
    simp only [se, he, ↓reduceDIte]; exact (hstray_exists e he).choose_spec.choose_spec.choose_spec.2.2.1
  have hWese_ge : ∀ e ∈ ns.E, Cmin / 2 ≤ We e * se e := fun e he => by
    simp only [We, se, he, ↓reduceDIte]; exact (hstray_exists e he).choose_spec.choose_spec.choose_spec.2.2.2.1
  have hstray_bnd : ∀ e ∈ ns.E,
      2 * ∑ p ∈ ns.B, T.N e p * Real.cos (T.θ e - T.θ p) * ‖f e - fB p‖ ^ 2 +
        4 * ∑ p ∈ ns.B, T.N p e * NearMain.gVir (ns.t p) * Real.sin (T.θ p - T.θ e) ≤
      T.x e * (-2 * (cp.gam : ℝ) * (We e) ^ 2 * (se e) ^ 2 +
        We e * se e * |Real.sin (2 * ns.u e)| * Real.sqrt ns.V +
        8 * (NearChecker.rt2UpQ : ℝ) * pMax ^ 2 * se e * ns.b + Kval * ns.V) := fun e he => by
    simp only [f, We, se, he, ↓reduceDIte]; exact (hstray_exists e he).choose_spec.choose_spec.choose_spec.2.2.2.2
  -- Split Q(f) = Q_BB + Q_BE + Q_EB + Q_EE!
  have hQ_split : T.hessQ f =
      (∑ p ∈ ns.B, ∑ q ∈ ns.B, T.N p q * Real.cos (T.θ p - T.θ q) * ‖fB p - fB q‖ ^ 2) +
      (∑ e ∈ ns.E, 2 * ∑ p ∈ ns.B, T.N e p * Real.cos (T.θ e - T.θ p) * ‖f e - fB p‖ ^ 2) +
      (∑ e ∈ ns.E, ∑ e' ∈ ns.E, T.N e e' * Real.cos (T.θ e - T.θ e') * ‖f e - f e'‖ ^ 2) := by
    unfold Macrostate.hessQ
    have huniv : (Finset.univ : Finset (Fin m)) = ns.B ∪ ns.E := by rw [ns.hE_def]; simp
    have hd : Disjoint ns.B ns.E := by rw [ns.hE_def]; exact disjoint_compl_right
    have hfB_eq : ∀ p ∈ ns.B, f p = fB p := fun p hp => by
      have hne : p ∉ ns.E := by rw [ns.hE_def, Finset.mem_compl]; exact not_not.mpr hp
      simp [f, hne]
    rw [huniv, Finset.sum_union hd]
    simp_rw [Finset.sum_union hd]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hBB : ∑ p ∈ ns.B, ∑ q ∈ ns.B, T.N p q * Real.cos (T.θ p - T.θ q) * ‖f p - f q‖ ^ 2 =
        ∑ p ∈ ns.B, ∑ q ∈ ns.B, T.N p q * Real.cos (T.θ p - T.θ q) * ‖fB p - fB q‖ ^ 2 :=
      Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => by rw [hfB_eq p hp, hfB_eq q hq]
    have hBE : ∑ p ∈ ns.B, ∑ e ∈ ns.E, T.N p e * Real.cos (T.θ p - T.θ e) * ‖f p - f e‖ ^ 2 =
        ∑ e ∈ ns.E, ∑ p ∈ ns.B, T.N e p * Real.cos (T.θ e - T.θ p) * ‖f e - fB p‖ ^ 2 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p hp => ?_
      rw [hfB_eq p hp, T.N_symm p e, norm_sub_rev (fB p) (f e), ← Real.cos_neg (T.θ e - T.θ p),
          show -(T.θ e - T.θ p) = T.θ p - T.θ e by ring]
    have hEB : ∑ e ∈ ns.E, ∑ p ∈ ns.B, T.N e p * Real.cos (T.θ e - T.θ p) * ‖f e - f p‖ ^ 2 =
        ∑ e ∈ ns.E, ∑ p ∈ ns.B, T.N e p * Real.cos (T.θ e - T.θ p) * ‖f e - fB p‖ ^ 2 :=
      Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p hp => by rw [hfB_eq p hp]
    rw [hBB, hBE, hEB]; simp_rw [two_mul, Finset.sum_add_distrib]; ring
  -- Bound stray-stray Q_EE ≤ 4 pMax^2 b^2!
  have hQEE_le : ∑ e ∈ ns.E, ∑ e' ∈ ns.E, T.N e e' * Real.cos (T.θ e - T.θ e') * ‖f e - f e'‖ ^ 2 ≤ 4 * pMax ^ 2 * ns.b ^ 2 := by
    have hpMax_nn : 0 ≤ pMax := le_trans (le_of_lt hC.ha_pos) (le_max_left _ _)
    calc ∑ e ∈ ns.E, ∑ e' ∈ ns.E, T.N e e' * Real.cos (T.θ e - T.θ e') * ‖f e - f e'‖ ^ 2
        ≤ ∑ e ∈ ns.E, ∑ e' ∈ ns.E, T.x e * T.x e' * (4 * pMax ^ 2) := by
          refine Finset.sum_le_sum fun e he => Finset.sum_le_sum fun e' he' => ?_
          have hnorm : ‖f e - f e'‖ ^ 2 ≤ 4 * pMax ^ 2 := by
            have h1 : ‖f e - f e'‖ ≤ 2 * pMax := le_trans (norm_sub_le _ _) (by linarith [hfE_norm e he, hfE_norm e' he'])
            nlinarith only [h1, norm_nonneg (f e - f e'), hpMax_nn]
          have hcos := Real.cos_le_one (T.θ e - T.θ e')
          have hN1 := T.N_nonneg e e'; have hN2 := T.N_le_mul e e'
          have h3 : T.N e e' * Real.cos (T.θ e - T.θ e') ≤ T.x e * T.x e' := by nlinarith only [hcos, hN1, hN2]
          nlinarith only [h3, hnorm, sq_nonneg ‖f e - f e'‖, mul_nonneg (T.hx_nonneg e) (T.hx_nonneg e')]
      _ = 4 * pMax ^ 2 * ns.b ^ 2 := by rw [ns.hb_def]; simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  -- Define J = ∑_{e ∈ E} x_e W_e^2 s_e^2 and bound b, ∑ x_e s_e, and Cauchy-Schwarz cross term!
  let J : ℝ := ∑ e ∈ ns.E, T.x e * (We e) ^ 2 * (se e) ^ 2
  have hJ_nn : 0 ≤ J := Finset.sum_nonneg fun e _ => by positivity [T.hx_nonneg e]
  have hV_nn : 0 ≤ ns.V := by rw [ns.hV_def]; exact Finset.sum_nonneg fun p _ => mul_nonneg (T.hx_nonneg p) (sq_nonneg _)
  have hb_nn : 0 ≤ ns.b := by rw [ns.hb_def]; exact Finset.sum_nonneg fun e _ => T.hx_nonneg e
  have hb_J : Cmin ^ 2 * ns.b / 4 ≤ J := by
    rw [ns.hb_def]; simp only [J]
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun e he => ?_
    have h1 := hWese_ge e he
    have h2 : Cmin ^ 2 / 4 ≤ (We e) ^ 2 * (se e) ^ 2 := by nlinarith only [h1, hC.hCmin_pos]
    have hx := T.hx_nonneg e
    nlinarith only [h2, hx]
  have hse_J : ∑ e ∈ ns.E, T.x e * se e ≤ 2 * J / Cmin ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hC.hCmin_pos)]
    simp only [J, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    have h1 := hWe_ge e he; have h2 := hWese_ge e he; have h3 := hse_pos e he
    have h4 : Cmin ^ 2 * se e ≤ 2 * (We e) ^ 2 * (se e) ^ 2 := by
      have ha : Cmin * (Cmin / 2) ≤ We e * (We e * se e) :=
        mul_le_mul h1 h2 (by linarith only [hC.hCmin_pos]) (le_trans (le_of_lt hC.hCmin_pos) h1)
      have hb := mul_le_mul_of_nonneg_right ha (le_of_lt h3)
      linarith only [hb]
    have hx := T.hx_nonneg e
    nlinarith only [h4, hx]
  have hcross : ∑ e ∈ ns.E, T.x e * (We e * se e * |Real.sin (2 * ns.u e)|) ≤ Real.sqrt ((np.Sstar : ℝ) * J) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq ns.E
      (fun e => Real.sqrt (T.x e) * (We e * se e)) (fun e => Real.sqrt (T.x e) * |Real.sin (2 * ns.u e)|)
    have h1 : (∑ e ∈ ns.E, (Real.sqrt (T.x e) * (We e * se e)) * (Real.sqrt (T.x e) * |Real.sin (2 * ns.u e)|)) =
        ∑ e ∈ ns.E, T.x e * (We e * se e * |Real.sin (2 * ns.u e)|) :=
      Finset.sum_congr rfl fun e _ => by
        calc (Real.sqrt (T.x e) * (We e * se e)) * (Real.sqrt (T.x e) * |Real.sin (2 * ns.u e)|)
            = (Real.sqrt (T.x e) * Real.sqrt (T.x e)) * (We e * se e * |Real.sin (2 * ns.u e)|) := by ring
          _ = T.x e * (We e * se e * |Real.sin (2 * ns.u e)|) := by rw [Real.mul_self_sqrt (T.hx_nonneg e)]
    have h2 : (∑ e ∈ ns.E, (Real.sqrt (T.x e) * (We e * se e)) ^ 2) = J := by
      simp only [J]; refine Finset.sum_congr rfl fun e _ => by rw [mul_pow, Real.sq_sqrt (T.hx_nonneg e)]; ring
    have h3 : (∑ e ∈ ns.E, (Real.sqrt (T.x e) * |Real.sin (2 * ns.u e)|) ^ 2) ≤ (np.Sstar : ℝ) := by
      calc (∑ e ∈ ns.E, (Real.sqrt (T.x e) * |Real.sin (2 * ns.u e)|) ^ 2)
          = ∑ e ∈ ns.E, T.x e * Real.sin (2 * ns.u e) ^ 2 :=
            Finset.sum_congr rfl fun e _ => by rw [mul_pow, Real.sq_sqrt (T.hx_nonneg e), sq_abs]
        _ ≤ ∑ p : Fin m, T.x p * Real.sin (2 * ns.u p) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun p => mul_nonneg (T.hx_nonneg p) (sq_nonneg _)
        _ ≤ (np.Sstar : ℝ) := ns.hsin2_sum
    rw [h1, h2] at hcs
    have hsq : (∑ e ∈ ns.E, T.x e * (We e * se e * |Real.sin (2 * ns.u e)|)) ^ 2 ≤ (np.Sstar : ℝ) * J := by nlinarith only [hcs, h3, hJ_nn]
    exact (Real.le_sqrt (Finset.sum_nonneg fun e he => mul_nonneg (T.hx_nonneg e)
      (mul_nonneg (mul_nonneg (le_trans (le_of_lt hC.hCmin_pos) (hWe_ge e he)) (le_of_lt (hse_pos e he))) (abs_nonneg _)))
      (mul_nonneg (le_of_lt hSc.hSstar_pos) hJ_nn)).mpr hsq
  -- Sum hstray_bnd over e ∈ E, add hQBB and hQEE_le!
  have hQ_tot : T.hessQ f ≤ -(cB - Kval * (np.beta : ℝ)) * ns.V -
      (2 * (cp.gam : ℝ) - 16 * pMax ^ 2 * ((NearChecker.rt2UpQ : ℝ) + 1) * (np.beta : ℝ) / Cmin ^ 2) * J +
      Real.sqrt ((np.Sstar : ℝ) * ns.V * J) := by
    have hsumE := Finset.sum_le_sum hstray_bnd
    have hBnd_swap : ∑ e ∈ ns.E, 4 * ∑ p ∈ ns.B, T.N p e * NearMain.gVir (ns.t p) * Real.sin (T.θ p - T.θ e) =
        4 * ∑ p ∈ ns.B, ∑ e ∈ ns.E, T.N p e * NearMain.gVir (ns.t p) * Real.sin (T.θ p - T.θ e) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [Finset.sum_add_distrib] at hsumE
    rw [hBnd_swap] at hsumE
    have hrhsE : ∑ e ∈ ns.E, T.x e * (-2 * (cp.gam : ℝ) * (We e) ^ 2 * (se e) ^ 2 +
        We e * se e * |Real.sin (2 * ns.u e)| * Real.sqrt ns.V +
        8 * (NearChecker.rt2UpQ : ℝ) * pMax ^ 2 * se e * ns.b + Kval * ns.V) =
        -2 * (cp.gam : ℝ) * J +
        (∑ e ∈ ns.E, T.x e * (We e * se e * |Real.sin (2 * ns.u e)|)) * Real.sqrt ns.V +
        8 * (NearChecker.rt2UpQ : ℝ) * pMax ^ 2 * ns.b * (∑ e ∈ ns.E, T.x e * se e) +
        Kval * ns.b * ns.V := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1; congr 1; congr 1
      · simp only [J, Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
      · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun e _ => by ring
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
      · rw [ns.hb_def, Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun e _ => by ring
    rw [hrhsE] at hsumE
    have hcross_V : (∑ e ∈ ns.E, T.x e * (We e * se e * |Real.sin (2 * ns.u e)|)) * Real.sqrt ns.V ≤
        Real.sqrt ((np.Sstar : ℝ) * ns.V * J) := by
      have h1 := mul_le_mul_of_nonneg_right hcross (Real.sqrt_nonneg ns.V)
      have h2 : Real.sqrt ((np.Sstar : ℝ) * J) * Real.sqrt ns.V = Real.sqrt ((np.Sstar : ℝ) * ns.V * J) := by
        rw [← Real.sqrt_mul (mul_nonneg (le_of_lt hSc.hSstar_pos) hJ_nn)]; congr 1; ring
      linarith
    have hb_sq_J : 4 * pMax ^ 2 * ns.b ^ 2 ≤ 16 * pMax ^ 2 * (np.beta : ℝ) / Cmin ^ 2 * J := by
      have h1 : ns.b ≤ 4 * J / Cmin ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hC.hCmin_pos)]; linarith
      have h2 : ns.b ^ 2 ≤ (np.beta : ℝ) * (4 * J / Cmin ^ 2) := by nlinarith only [h1, ns.hb_le, hb_nn]
      have : 4 * pMax ^ 2 * ((np.beta : ℝ) * (4 * J / Cmin ^ 2)) = 16 * pMax ^ 2 * (np.beta : ℝ) / Cmin ^ 2 * J := by ring
      nlinarith only [h2, this, sq_nonneg pMax]
    have hse_b_J : 8 * (NearChecker.rt2UpQ : ℝ) * pMax ^ 2 * ns.b * (∑ e ∈ ns.E, T.x e * se e) ≤
        16 * pMax ^ 2 * (NearChecker.rt2UpQ : ℝ) * (np.beta : ℝ) / Cmin ^ 2 * J := by
      have h1 : 8 * (NearChecker.rt2UpQ : ℝ) * pMax ^ 2 * ns.b * (∑ e ∈ ns.E, T.x e * se e) ≤
          8 * (NearChecker.rt2UpQ : ℝ) * pMax ^ 2 * (np.beta : ℝ) * (2 * J / Cmin ^ 2) := by
        have hrt_nn : (0 : ℝ) ≤ (NearChecker.rt2UpQ : ℝ) := by norm_num [NearChecker.rt2UpQ]
        have hpos : 0 ≤ 8 * (NearChecker.rt2UpQ : ℝ) * pMax ^ 2 := by positivity
        have hse_nn : 0 ≤ ∑ e ∈ ns.E, T.x e * se e := Finset.sum_nonneg fun e he => mul_nonneg (T.hx_nonneg e) (le_of_lt (hse_pos e he))
        have hnb := mul_le_mul ns.hb_le hse_J hse_nn hSc.hbeta_nn
        nlinarith only [hpos, hnb]
      have h2 : 8 * (NearChecker.rt2UpQ : ℝ) * pMax ^ 2 * (np.beta : ℝ) * (2 * J / Cmin ^ 2) =
          16 * pMax ^ 2 * (NearChecker.rt2UpQ : ℝ) * (np.beta : ℝ) / Cmin ^ 2 * J := by ring
      linarith
    have hKbV : Kval * ns.b * ns.V ≤ Kval * (np.beta : ℝ) * ns.V := by
      have hK_nn : 0 ≤ Kval := by
        have : 0 ≤ (NearChecker.caseKval np cp : ℝ) := by
          simp only [NearChecker.caseKval]; simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_max, Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat]
          have hpM : 0 < max a b := lt_of_lt_of_le hC.ha_pos (le_max_left _ _)
          have heM : 0 < max (-ell0) (-ell1) := lt_of_lt_of_le (by linarith [hC.hell0_neg]) (le_max_left _ _)
          have hkM : 0 < max (k / a) (k / b) := lt_of_lt_of_le (div_pos hSc.hk_pos hC.ha_pos) (le_max_left _ _)
          have hTh_nn : 0 ≤ Th := by linarith [hSc.hh_pos, hSc.halpha_nn]
          positivity
        exact this
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ns.hb_le hK_nn) hV_nn
    have hcomb : 16 * pMax ^ 2 * (NearChecker.rt2UpQ : ℝ) * (np.beta : ℝ) / Cmin ^ 2 * J +
        16 * pMax ^ 2 * (np.beta : ℝ) / Cmin ^ 2 * J =
        16 * pMax ^ 2 * ((NearChecker.rt2UpQ : ℝ) + 1) * (np.beta : ℝ) / Cmin ^ 2 * J := by ring
    linarith
  -- Step 4: AM-GM Absorption using 4 B' E' ≥ S* => Q(f) ≤ -d_c * (16 V + 4 b) ≤ -d_c * D4 < 0!
  let Bp : ℝ := cB - Kval * (np.beta : ℝ) - 16 * (cp.dCoeff : ℝ)
  let Ep : ℝ := 2 * (cp.gam : ℝ) - 16 * pMax ^ 2 * ((NearChecker.rt2UpQ : ℝ) + 1) * (np.beta : ℝ) / Cmin ^ 2 -
      16 * (cp.dCoeff : ℝ) / Cmin ^ 2
  have hBp_pos : 0 < Bp := by dsimp only [Bp, cB, Kval]; exact hC.hBp_pos
  have hEp_pos : 0 < Ep := by dsimp only [Ep, pMax, Cmin, a, b]; exact hC.hEp_pos
  have hAbsorb : (np.Sstar : ℝ) ≤ 4 * Bp * Ep := by
    dsimp only [Bp, Ep, cB, Kval, pMax, Cmin, a, b]; exact hC.hAbsorb
  have hAMGM : Real.sqrt ((np.Sstar : ℝ) * ns.V * J) ≤ Bp * ns.V + Ep * J := by
    have h1 : 0 ≤ (Real.sqrt (Bp * ns.V) - Real.sqrt (Ep * J)) ^ 2 := sq_nonneg _
    have h2 : 2 * Real.sqrt (Bp * ns.V * (Ep * J)) ≤ Bp * ns.V + Ep * J := by
      rw [Real.sqrt_mul (mul_nonneg (le_of_lt hBp_pos) hV_nn)]
      have s1 := Real.sq_sqrt (mul_nonneg (le_of_lt hBp_pos) hV_nn)
      have s2 := Real.sq_sqrt (mul_nonneg (le_of_lt hEp_pos) hJ_nn)
      nlinarith only [h1, s1, s2]
    have h3 : (np.Sstar : ℝ) * ns.V * J ≤ 4 * (Bp * ns.V * (Ep * J)) := by
      have : 4 * (Bp * ns.V * (Ep * J)) = (4 * Bp * Ep) * (ns.V * J) := by ring
      rw [this]; have := mul_le_mul_of_nonneg_right hAbsorb (mul_nonneg hV_nn hJ_nn)
      linarith
    have h4 : Real.sqrt ((np.Sstar : ℝ) * ns.V * J) ≤ 2 * Real.sqrt (Bp * ns.V * (Ep * J)) := by
      have hsqrt4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [show 2 * Real.sqrt (Bp * ns.V * (Ep * J)) = Real.sqrt (4 * (Bp * ns.V * (Ep * J))) by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]]
      exact Real.sqrt_le_sqrt h3
    linarith
  have h4b_le : 4 * ns.b ≤ 16 * J / Cmin ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hC.hCmin_pos)]; linarith
  have hQ_neg : T.hessQ f ≤ -(cp.dCoeff : ℝ) * (16 * ns.V + 4 * ns.b) := by
    have h1 : T.hessQ f ≤ -(cp.dCoeff : ℝ) * (16 * ns.V + 16 * J / Cmin ^ 2) := by
      have hid : -(cB - Kval * (np.beta : ℝ)) * ns.V -
          (2 * (cp.gam : ℝ) - 16 * pMax ^ 2 * ((NearChecker.rt2UpQ : ℝ) + 1) * (np.beta : ℝ) / Cmin ^ 2) * J +
          (Bp * ns.V + Ep * J) = -(cp.dCoeff : ℝ) * (16 * ns.V + 16 * J / Cmin ^ 2) := by
        simp only [Bp, Ep]; ring
      linarith
    nlinarith only [h1, h4b_le, hC.hdCoeff_pos]
  have hQ_strict : T.hessQ f < 0 := by
    have h1 : -(cp.dCoeff : ℝ) * (16 * ns.V + 4 * ns.b) ≤ -(cp.dCoeff : ℝ) * T.D4 := by
      nlinarith only [hC.hdCoeff_pos, ns.hD4_le_16V_4b]
    have h2 : -(cp.dCoeff : ℝ) * T.D4 < 0 := by nlinarith only [hC.hdCoeff_pos, ns.hD4_pos]
    linarith only [hQ_neg, h1, h2]
  linarith [ns.hLS.hhess f]

/-- Top-level 2-Case Near-Region Contradiction Theorem:
If `checkNearScalars np = true`, Case 0 (`dLo = 0, dHi = dSplit`) and Case 1 (`dLo = dSplit, dHi = 1`)
both pass all scalar, Main-3D, and Stray-2D checks, then NO linearly stable macrostate `T` with
`μ(T) ≥ np.mu` and `0 < D4 T ≤ np.Delta` can exist! -/
theorem near_region_impossible {m : ℕ} {np : NearChecker.NearParams}
    {cp0 cp1 : NearChecker.CaseParams}
    (hSc_chk : NearChecker.checkNearScalars np = true)
    (hC0_chk : NearChecker.checkCaseScalars np cp0 = true)
    (hC1_chk : NearChecker.checkCaseScalars np cp1 = true)
    (hd0_lo : cp0.dLo = 0) (hd01 : cp0.dHi = cp1.dLo) (hd1_hi : cp1.dHi = 1)
    (main0 : NearChecker.MainTree) (stray00 stray01 : NearChecker.StrayTree)
    (main1 : NearChecker.MainTree) (stray10 stray11 : NearChecker.StrayTree)
    (hM0 : NearChecker.checkMainTree np cp0 main0 np.m3 np.M np.m3 np.M np.m3 np.M = true)
    (hS00 : NearChecker.checkStrayTree np cp0 (NearChecker.orientParams np cp0 false) stray00 (np.h - np.alpha) NearChecker.pi4UpQ 0 cp0.rTop0 = true)
    (hS01 : NearChecker.checkStrayTree np cp0 (NearChecker.orientParams np cp0 true) stray01 (np.h - np.alpha) NearChecker.pi4UpQ 0 cp0.rTop1 = true)
    (hM1 : NearChecker.checkMainTree np cp1 main1 np.m3 np.M np.m3 np.M np.m3 np.M = true)
    (hS10 : NearChecker.checkStrayTree np cp1 (NearChecker.orientParams np cp1 false) stray10 (np.h - np.alpha) NearChecker.pi4UpQ 0 cp1.rTop0 = true)
    (hS11 : NearChecker.checkStrayTree np cp1 (NearChecker.orientParams np cp1 true) stray11 (np.h - np.alpha) NearChecker.pi4UpQ 0 cp1.rTop1 = true)
    (T0 : Macrostate m) (hLS : Macrostate.LinearlyStable (np.mu : ℝ) T0)
    (hD4_pos : 0 < T0.D4) (hD4_le : T0.D4 ≤ (np.Delta : ℝ)) :
    False := by
  have hSc := NearBase.validNearScalars_of_check hSc_chk
  have hC0 := NearMain.validCaseScalars_of_check hC0_chk
  have hC1 := NearMain.validCaseScalars_of_check hC1_chk
  obtain ⟨T, ⟨ns⟩⟩ := NearBase.exists_nearState hSc T0 hLS hD4_pos hD4_le
  have hdiff_nn : 0 ≤ (ns.X 0 + ns.X 2) - (ns.X 1 + ns.X 3) := by linarith [ns.hWLOG]
  have hdiff_le1 : (ns.X 0 + ns.X 2) - (ns.X 1 + ns.X 3) ≤ 1 := by
    have hX1 : 0 ≤ ns.X 1 := le_trans (le_of_lt hSc.hm3_pos) (ns.hX_lo 1)
    have hX3 : 0 ≤ ns.X 3 := le_trans (le_of_lt hSc.hm3_pos) (ns.hX_lo 3)
    have hb_nn : 0 ≤ ns.b := by rw [ns.hb_def]; exact Finset.sum_nonneg fun e _ => T.hx_nonneg e
    linarith [ns.hX_sum]
  rcases le_total ((ns.X 0 + ns.X 2) - (ns.X 1 + ns.X 3)) (cp0.dHi : ℝ) with hle | hge
  · exact near_case_impossible hSc hC0 ns (by rw [hd0_lo]; simpa using hdiff_nn) hle hM0 hS00 hS01
  · exact near_case_impossible hSc hC1 ns (by rw [← hd01]; exact hge) (by rw [hd1_hi]; simpa using hdiff_le1) hM1 hS10 hS11

/-- Top-level 3-Case Near-Region Contradiction Theorem:
If `checkNearScalars np = true`, Case 0 (`dLo = 0`), Case 1 (`cp0.dHi = cp1.dLo`), and
Case 2 (`cp1.dHi = cp2.dLo`, `cp2.dHi = 1`) all pass all scalar, Main-3D, and Stray-2D checks,
then NO linearly stable macrostate `T` with `μ(T) ≥ np.mu` and `0 < D4 T ≤ np.Delta` can exist. -/
theorem near_region_impossible_3case {m : ℕ} {np : NearChecker.NearParams}
    {cp0 cp1 cp2 : NearChecker.CaseParams}
    (hSc_chk : NearChecker.checkNearScalars np = true)
    (hC0_chk : NearChecker.checkCaseScalars np cp0 = true)
    (hC1_chk : NearChecker.checkCaseScalars np cp1 = true)
    (hC2_chk : NearChecker.checkCaseScalars np cp2 = true)
    (hd0_lo : cp0.dLo = 0) (hd01 : cp0.dHi = cp1.dLo)
    (hd12 : cp1.dHi = cp2.dLo) (hd2_hi : cp2.dHi = 1)
    (main0 : NearChecker.MainTree) (stray00 stray01 : NearChecker.StrayTree)
    (main1 : NearChecker.MainTree) (stray10 stray11 : NearChecker.StrayTree)
    (main2 : NearChecker.MainTree) (stray20 stray21 : NearChecker.StrayTree)
    (hM0 : NearChecker.checkMainTree np cp0 main0 np.m3 np.M np.m3 np.M np.m3 np.M = true)
    (hS00 : NearChecker.checkStrayTree np cp0 (NearChecker.orientParams np cp0 false) stray00 (np.h - np.alpha) NearChecker.pi4UpQ 0 cp0.rTop0 = true)
    (hS01 : NearChecker.checkStrayTree np cp0 (NearChecker.orientParams np cp0 true) stray01 (np.h - np.alpha) NearChecker.pi4UpQ 0 cp0.rTop1 = true)
    (hM1 : NearChecker.checkMainTree np cp1 main1 np.m3 np.M np.m3 np.M np.m3 np.M = true)
    (hS10 : NearChecker.checkStrayTree np cp1 (NearChecker.orientParams np cp1 false) stray10 (np.h - np.alpha) NearChecker.pi4UpQ 0 cp1.rTop0 = true)
    (hS11 : NearChecker.checkStrayTree np cp1 (NearChecker.orientParams np cp1 true) stray11 (np.h - np.alpha) NearChecker.pi4UpQ 0 cp1.rTop1 = true)
    (hM2 : NearChecker.checkMainTree np cp2 main2 np.m3 np.M np.m3 np.M np.m3 np.M = true)
    (hS20 : NearChecker.checkStrayTree np cp2 (NearChecker.orientParams np cp2 false) stray20 (np.h - np.alpha) NearChecker.pi4UpQ 0 cp2.rTop0 = true)
    (hS21 : NearChecker.checkStrayTree np cp2 (NearChecker.orientParams np cp2 true) stray21 (np.h - np.alpha) NearChecker.pi4UpQ 0 cp2.rTop1 = true)
    (T0 : Macrostate m) (hLS : Macrostate.LinearlyStable (np.mu : ℝ) T0)
    (hD4_pos : 0 < T0.D4) (hD4_le : T0.D4 ≤ (np.Delta : ℝ)) :
    False := by
  have hSc := NearBase.validNearScalars_of_check hSc_chk
  have hC0 := NearMain.validCaseScalars_of_check hC0_chk
  have hC1 := NearMain.validCaseScalars_of_check hC1_chk
  have hC2 := NearMain.validCaseScalars_of_check hC2_chk
  obtain ⟨T, ⟨ns⟩⟩ := NearBase.exists_nearState hSc T0 hLS hD4_pos hD4_le
  have hdiff_nn : 0 ≤ (ns.X 0 + ns.X 2) - (ns.X 1 + ns.X 3) := by linarith [ns.hWLOG]
  have hdiff_le1 : (ns.X 0 + ns.X 2) - (ns.X 1 + ns.X 3) ≤ 1 := by
    have hX1 : 0 ≤ ns.X 1 := le_trans (le_of_lt hSc.hm3_pos) (ns.hX_lo 1)
    have hX3 : 0 ≤ ns.X 3 := le_trans (le_of_lt hSc.hm3_pos) (ns.hX_lo 3)
    have hb_nn : 0 ≤ ns.b := by rw [ns.hb_def]; exact Finset.sum_nonneg fun e _ => T.hx_nonneg e
    linarith [ns.hX_sum]
  rcases le_total ((ns.X 0 + ns.X 2) - (ns.X 1 + ns.X 3)) (cp0.dHi : ℝ) with hle0 | hge0
  · exact near_case_impossible hSc hC0 ns (by rw [hd0_lo]; simpa using hdiff_nn) hle0 hM0 hS00 hS01
  · rcases le_total ((ns.X 0 + ns.X 2) - (ns.X 1 + ns.X 3)) (cp1.dHi : ℝ) with hle1 | hge1
    · exact near_case_impossible hSc hC1 ns (by rw [← hd01]; exact hge0) hle1 hM1 hS10 hS11
    · exact near_case_impossible hSc hC2 ns (by rw [← hd12]; exact hge1) (by rw [hd2_hi]; simpa using hdiff_le1) hM2 hS20 hS21

end KuramotoSync.NearStray

