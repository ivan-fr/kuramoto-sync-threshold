import KuramotoSync.NearBase
import Mathlib.Tactic

/-!
# Near-Region Part 2: 2-Case Pythagorean Rhombus Trial & Main-Cluster Estimate

For any `NearState np T` falling into a case `cp` (`a^2 + b^2 = 2`, `(X0+X2) - (X1+X3) ∈ [dLo, dHi]`)
with verified `checkCaseScalars np cp = true` and `checkMainTree np cp mainTree = true`:
1. Defines the rational Pythagorean Rhombus trial function on main clusters `B`:
   - Even (`j ∈ {0, 2}`): `f_a = (-1)^{j/2} * (a + ℓ_0 t_a^2 + i (k/b) t_a)`,
   - Odd (`j ∈ {1, 3}`): `f_a = (-1)^{(j-1)/2} * i * (b + ℓ_1 t_a^2 + i (k/a) t_a)`.
2. Proves the exact polynomial norm-squared identities (`|F_0(ξ) - i F_1(ζ)|^2 = 2 - 2(ξ^2+ζ^2) - 2k(ξ-ζ) + ...`)
   with ZERO `ξζ` cross term!
3. Proves the exact cubic virial cancellation (`4 ∑_B x_a g(t_a) F_a = 0`), remainder `R_rem`,
   Coupled Young weights via `checkMainTree_sound`, and opposite-edge drop, yielding:
   `Q_BB(f) ≤ -c_B * V + Bnd`!
-/

open scoped BigOperators
open Complex

namespace KuramotoSync.NearMain

/-- Unpacked real scalar inequalities for a case `cp` from `checkCaseScalars np cp = true`. -/
structure ValidCaseScalars (np : NearChecker.NearParams) (cp : NearChecker.CaseParams) : Prop where
  ha_pos : (0 : ℝ) < (cp.a : ℝ)
  hb_pos : (0 : ℝ) < (cp.b : ℝ)
  hpyth : (cp.a : ℝ) ^ 2 + (cp.b : ℝ) ^ 2 = 2
  hell0_neg : (NearChecker.caseEll0 np cp : ℝ) < 0
  hell1_neg : (NearChecker.caseEll1 np cp : ℝ) < 0
  hAc_neg : ((np.k : ℝ) / (cp.a : ℝ) * (NearChecker.caseEll0 np cp : ℝ) +
             (np.k : ℝ) / (cp.b : ℝ) * (NearChecker.caseEll1 np cp : ℝ)) / 2 < 0
  hell0_Th : (NearChecker.caseEll0 np cp : ℝ) ^ 2 * ((np.h : ℝ) + (np.alpha : ℝ)) ^ 2 ≤ 2
  hell1_Th : (NearChecker.caseEll1 np cp : ℝ) ^ 2 * ((np.h : ℝ) + (np.alpha : ℝ)) ^ 2 ≤ 2
  htau_pos : (0 : ℝ) < (cp.tau : ℝ)
  hgam_pos : (0 : ℝ) < (cp.gam : ℝ)
  hdCoeff_pos : (0 : ℝ) < (cp.dCoeff : ℝ)
  hCmin_pos : (0 : ℝ) < (cp.Cmin : ℝ)
  hRw_pos : (0 : ℝ) < (cp.Rw : ℝ)
  hcB_pos : (0 : ℝ) < (cp.gB : ℝ) - (NearChecker.caseRrem np cp : ℝ)
  hL_even : (0 : ℝ) < -(cp.gB : ℝ) - 4 * (np.k : ℝ) * ((np.M : ℝ) - 1 + (np.beta : ℝ)) -
      (2 * ((np.k : ℝ) ^ 2 / (cp.b : ℝ) ^ 2 + 2) + 4 * (np.k : ℝ)) * (cp.Meven : ℝ)
  hL_odd : (0 : ℝ) < -(cp.gB : ℝ) - 4 * (np.k : ℝ) * ((np.M : ℝ) - 1 + (np.beta : ℝ)) -
      (2 * ((np.k : ℝ) ^ 2 / (cp.a : ℝ) ^ 2 + 2) + 4 * (np.k : ℝ)) * (cp.Modd : ℝ)
  hL_even_m3 : (0 : ℝ) < -(cp.gB : ℝ) - 4 * (np.k : ℝ) * ((np.M : ℝ) - 1 + (np.beta : ℝ)) -
      (2 * ((np.k : ℝ) ^ 2 / (cp.b : ℝ) ^ 2 + 2) + 4 * (np.k : ℝ)) * (np.m3 : ℝ)
  hL_odd_m3 : (0 : ℝ) < -(cp.gB : ℝ) - 4 * (np.k : ℝ) * ((np.M : ℝ) - 1 + (np.beta : ℝ)) -
      (2 * ((np.k : ℝ) ^ 2 / (cp.a : ℝ) ^ 2 + 2) + 4 * (np.k : ℝ)) * (np.m3 : ℝ)
  hRw1 : (((np.M : ℝ) - (np.m3 : ℝ) + (cp.tau : ℝ)) / (cp.tau : ℝ)) *
      ((-(cp.gB : ℝ) - 4 * (np.k : ℝ) * ((np.M : ℝ) - 1 + (np.beta : ℝ)) -
        (2 * ((np.k : ℝ) ^ 2 / (cp.b : ℝ) ^ 2 + 2) + 4 * (np.k : ℝ)) * (np.m3 : ℝ)) /
       (-(cp.gB : ℝ) - 4 * (np.k : ℝ) * ((np.M : ℝ) - 1 + (np.beta : ℝ)) -
        (2 * ((np.k : ℝ) ^ 2 / (cp.a : ℝ) ^ 2 + 2) + 4 * (np.k : ℝ)) * (cp.Modd : ℝ))) ≤ (cp.Rw : ℝ) ^ 2
  hRw2 : (((np.M : ℝ) - (np.m3 : ℝ) + (cp.tau : ℝ)) / (cp.tau : ℝ)) *
      ((-(cp.gB : ℝ) - 4 * (np.k : ℝ) * ((np.M : ℝ) - 1 + (np.beta : ℝ)) -
        (2 * ((np.k : ℝ) ^ 2 / (cp.a : ℝ) ^ 2 + 2) + 4 * (np.k : ℝ)) * (np.m3 : ℝ)) /
       (-(cp.gB : ℝ) - 4 * (np.k : ℝ) * ((np.M : ℝ) - 1 + (np.beta : ℝ)) -
        (2 * ((np.k : ℝ) ^ 2 / (cp.b : ℝ) ^ 2 + 2) + 4 * (np.k : ℝ)) * (cp.Meven : ℝ))) ≤ (cp.Rw : ℝ) ^ 2
  hopp_pos0 : (0 : ℝ) < 4 * (cp.a : ℝ) ^ 2 + 2 * (cp.a : ℝ) * (NearChecker.caseEll0 np cp : ℝ) * (2 * ((np.h : ℝ) + (np.alpha : ℝ))) ^ 2
  hopp_pos1 : (0 : ℝ) < 4 * (cp.b : ℝ) ^ 2 + 2 * (cp.b : ℝ) * (NearChecker.caseEll1 np cp : ℝ) * (2 * ((np.h : ℝ) + (np.alpha : ℝ))) ^ 2
  h1_D2 : (0 : ℝ) < 1 - (2 * ((np.h : ℝ) + (np.alpha : ℝ))) ^ 2 / 2
  hopp_even : (0 : ℝ) ≤ 4 * (cp.a : ℝ) ^ 2 - (2 * (cp.a : ℝ) ^ 2 - 2 * (cp.a : ℝ) * (NearChecker.caseEll0 np cp : ℝ)) * (2 * ((np.h : ℝ) + (np.alpha : ℝ))) ^ 2 -
      (np.k : ℝ) * (1 + (cp.Rw : ℝ)) * (2 * ((np.h : ℝ) + (np.alpha : ℝ))) ^ 2
  hopp_odd : (0 : ℝ) ≤ 4 * (cp.b : ℝ) ^ 2 - (2 * (cp.b : ℝ) ^ 2 - 2 * (cp.b : ℝ) * (NearChecker.caseEll1 np cp : ℝ)) * (2 * ((np.h : ℝ) + (np.alpha : ℝ))) ^ 2 -
      (np.k : ℝ) * (1 + (cp.Rw : ℝ)) * (2 * ((np.h : ℝ) + (np.alpha : ℝ))) ^ 2
  hrTop0 : (cp.Meven : ℝ) ^ 2 + (min (np.M : ℝ) ((cp.Modd : ℝ) + (np.etaTorq : ℝ))) ^ 2 ≤ (cp.rTop0 : ℝ) ^ 2
  hrTop1 : (cp.Modd : ℝ) ^ 2 + (min (np.M : ℝ) ((cp.Meven : ℝ) + (np.etaTorq : ℝ))) ^ 2 ≤ (cp.rTop1 : ℝ) ^ 2
  hrTop0_pos : (0 : ℝ) < (cp.rTop0 : ℝ)
  hrTop1_pos : (0 : ℝ) < (cp.rTop1 : ℝ)
  hMeven_le : (cp.Meven : ℝ) ≤ (np.M : ℝ)
  hModd_le : (cp.Modd : ℝ) ≤ (np.M : ℝ)
  hBp_pos : (0 : ℝ) < ((cp.gB : ℝ) - (NearChecker.caseRrem np cp : ℝ)) - (NearChecker.caseKval np cp : ℝ) * (np.beta : ℝ) - 16 * (cp.dCoeff : ℝ)
  hEp_pos : (0 : ℝ) < 2 * (cp.gam : ℝ) - 16 * (max (cp.a : ℝ) (cp.b : ℝ)) ^ 2 * ((NearChecker.rt2UpQ : ℝ) + 1) * (np.beta : ℝ) / (cp.Cmin : ℝ) ^ 2 -
      16 * (cp.dCoeff : ℝ) / (cp.Cmin : ℝ) ^ 2
  hAbsorb : (np.Sstar : ℝ) ≤ 4 *
      (((cp.gB : ℝ) - (NearChecker.caseRrem np cp : ℝ)) - (NearChecker.caseKval np cp : ℝ) * (np.beta : ℝ) - 16 * (cp.dCoeff : ℝ)) *
      (2 * (cp.gam : ℝ) - 16 * (max (cp.a : ℝ) (cp.b : ℝ)) ^ 2 * ((NearChecker.rt2UpQ : ℝ) + 1) * (np.beta : ℝ) / (cp.Cmin : ℝ) ^ 2 -
       16 * (cp.dCoeff : ℝ) / (cp.Cmin : ℝ) ^ 2)

set_option maxHeartbeats 800000 in
lemma validCaseScalars_of_check {np : NearChecker.NearParams} {cp : NearChecker.CaseParams}
    (hchk : NearChecker.checkCaseScalars np cp = true) : ValidCaseScalars np cp := by
  unfold NearChecker.checkCaseScalars at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩, h27⟩, h27a⟩, h27b⟩, h28⟩, h29⟩, h30⟩, h31⟩, h32⟩
  refine ⟨by exact_mod_cast h1, by exact_mod_cast h2, ?_, by exact_mod_cast h4, by exact_mod_cast h5, ?_,
    ?_, ?_, by exact_mod_cast h9, by exact_mod_cast h10, by exact_mod_cast h11, by exact_mod_cast h12,
    by exact_mod_cast h13, by exact_mod_cast h14, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by exact_mod_cast h27a, by exact_mod_cast h27b,
    by exact_mod_cast h28, by exact_mod_cast h29, ?_, ?_, ?_⟩
  · have h := congr_arg (Rat.cast (K := ℝ)) h3; push_cast at h; simpa only [sq] using h
  · have h := (Rat.cast_lt (K := ℝ)).mpr h6; push_cast at h; exact h
  · have h := (Rat.cast_le (K := ℝ)).mpr h7; push_cast at h; convert h using 1; ring
  · have h := (Rat.cast_le (K := ℝ)).mpr h8; push_cast at h; convert h using 1; ring
  · have h := (Rat.cast_lt (K := ℝ)).mpr h15; push_cast at h; convert h using 1; ring
  · have h := (Rat.cast_lt (K := ℝ)).mpr h16; push_cast at h; convert h using 1; ring
  · have h := (Rat.cast_lt (K := ℝ)).mpr h17; push_cast at h; convert h using 1; ring
  · have h := (Rat.cast_lt (K := ℝ)).mpr h18; push_cast at h; convert h using 1; ring
  · have h := (Rat.cast_le (K := ℝ)).mpr h19; push_cast at h; convert h using 1 <;> ring
  · have h := (Rat.cast_le (K := ℝ)).mpr h20; push_cast at h; convert h using 1 <;> ring
  · have h := (Rat.cast_lt (K := ℝ)).mpr h21; push_cast at h; convert h using 1; ring
  · have h := (Rat.cast_lt (K := ℝ)).mpr h22; push_cast at h; convert h using 1; ring
  · have h := (Rat.cast_lt (K := ℝ)).mpr h23; push_cast at h; convert h using 1; ring
  · have h := (Rat.cast_le (K := ℝ)).mpr h24; push_cast at h; convert h using 1; ring
  · have h := (Rat.cast_le (K := ℝ)).mpr h25; push_cast at h; convert h using 1; ring
  · have h := (Rat.cast_le (K := ℝ)).mpr h26; simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_min] at h; convert h using 1 <;> ring
  · have h := (Rat.cast_le (K := ℝ)).mpr h27; simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_min] at h; convert h using 1 <;> ring
  · have h := (Rat.cast_lt (K := ℝ)).mpr h30; push_cast at h; exact h
  · have h := (Rat.cast_lt (K := ℝ)).mpr h31; simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_max, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat] at h; convert h using 1 <;> ring
  · have h := (Rat.cast_le (K := ℝ)).mpr h32; simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_max, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat] at h; convert h using 1 <;> ring

/-- Cubic virial multiplier `g(t) = t - 2 t^3 / 3`. -/
noncomputable def gVir (t : ℝ) : ℝ := t - (2 / 3 : ℝ) * t ^ 3

/-- Pythagorean Rhombus trial profile on even groups (`j ∈ {0, 2}`):
`F_0(t) = a + ℓ_0 t^2 + i (k / b) t`. -/
noncomputable def F0 (a b k ell0 t : ℝ) : ℂ :=
  ((a + ell0 * t ^ 2 : ℝ) : ℂ) + (((k / b) * t : ℝ) : ℂ) * Complex.I

/-- Pythagorean Rhombus trial profile on odd groups (`j ∈ {1, 3}`):
`F_1(t) = b + ℓ_1 t^2 + i (k / a) t`. -/
noncomputable def F1 (a b k ell1 t : ℝ) : ℂ :=
  ((b + ell1 * t ^ 2 : ℝ) : ℂ) + (((k / a) * t : ℝ) : ℂ) * Complex.I

/-- Main-cluster trial vector `f_main j t = i^j * F_{parity}(t)`. -/
noncomputable def fMain (a b k ell0 ell1 : ℝ) (j : Fin 4) (t : ℝ) : ℂ :=
  match j with
  | 0 => F0 a b k ell0 t
  | 1 => Complex.I * F1 a b k ell1 t
  | 2 => -(F0 a b k ell0 t)
  | 3 => -(Complex.I * F1 a b k ell1 t)

/-- Exact polynomial identity for adjacent even→odd trial norm squared (ZERO `ξζ` cross term!):
`|F_0(ξ) - i F_1(ζ)|^2 = 2 - 2(ξ^2 + ζ^2) - 2 k (ξ - ζ) + ℓ_0^2 ξ^4 + ℓ_1^2 ζ^4 + 2 (k ℓ_0 / a) ξ^2 ζ - 2 (k ℓ_1 / b) ξ ζ^2`. -/
lemma norm_sq_adj_even_odd {a b k ell0 ell1 : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hpyth : a ^ 2 + b ^ 2 = 2)
    (hl0 : ell0 = -(1 + k ^ 2 / (2 * b ^ 2)) / a)
    (hl1 : ell1 = -(1 + k ^ 2 / (2 * a ^ 2)) / b) (ξ ζ : ℝ) :
    ‖F0 a b k ell0 ξ - Complex.I * F1 a b k ell1 ζ‖ ^ 2 =
      2 - 2 * (ξ ^ 2 + ζ ^ 2) - 2 * k * (ξ - ζ) +
      ell0 ^ 2 * ξ ^ 4 + ell1 ^ 2 * ζ ^ 4 +
      2 * (k * ell0 / a) * ξ ^ 2 * ζ - 2 * (k * ell1 / b) * ξ * ζ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [F0, F1, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have h1 : 2 * a * ell0 + k ^ 2 / b ^ 2 = -2 := by rw [hl0]; field_simp [ha, hb]; ring
  have h2 : 2 * b * ell1 + k ^ 2 / a ^ 2 = -2 := by rw [hl1]; field_simp [ha, hb]; ring
  have h3 : 2 * a * (k / a) = 2 * k := by field_simp [ha]
  have h4 : 2 * b * (k / b) = 2 * k := by field_simp [hb]
  linear_combination hpyth + ξ ^ 2 * h1 + ζ ^ 2 * h2 + ζ * h3 - ξ * h4

/-- Exact polynomial identity for adjacent odd→even trial norm squared:
`|i F_1(ξ) + F_0(ζ)|^2 = 2 - 2(ξ^2 + ζ^2) - 2 k (ξ - ζ) + ℓ_1^2 ξ^4 + ℓ_0^2 ζ^4 + 2 (k ℓ_1 / b) ξ^2 ζ - 2 (k ℓ_0 / a) ξ ζ^2`. -/
lemma norm_sq_adj_odd_even {a b k ell0 ell1 : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hpyth : a ^ 2 + b ^ 2 = 2)
    (hl0 : ell0 = -(1 + k ^ 2 / (2 * b ^ 2)) / a)
    (hl1 : ell1 = -(1 + k ^ 2 / (2 * a ^ 2)) / b) (ξ ζ : ℝ) :
    ‖Complex.I * F1 a b k ell1 ξ + F0 a b k ell0 ζ‖ ^ 2 =
      2 - 2 * (ξ ^ 2 + ζ ^ 2) - 2 * k * (ξ - ζ) +
      ell1 ^ 2 * ξ ^ 4 + ell0 ^ 2 * ζ ^ 4 +
      2 * (k * ell1 / b) * ξ ^ 2 * ζ - 2 * (k * ell0 / a) * ξ * ζ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [F0, F1, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have h1 : 2 * a * ell0 + k ^ 2 / b ^ 2 = -2 := by rw [hl0]; field_simp [ha, hb]; ring
  have h2 : 2 * b * ell1 + k ^ 2 / a ^ 2 = -2 := by rw [hl1]; field_simp [ha, hb]; ring
  have h3 : 2 * a * (k / a) = 2 * k := by field_simp [ha]
  have h4 : 2 * b * (k / b) = 2 * k := by field_simp [hb]
  linear_combination hpyth + ζ ^ 2 * h1 + ξ ^ 2 * h2 - ξ * h3 + ζ * h4

/-- Same-group trial norm squared for even / odd groups. -/
lemma norm_sq_same_even (a b k ell0 ξ ζ : ℝ) :
    ‖F0 a b k ell0 ξ - F0 a b k ell0 ζ‖ ^ 2 = (k / b) ^ 2 * (ξ - ζ) ^ 2 + ell0 ^ 2 * (ξ ^ 2 - ζ ^ 2) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [F0, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma norm_sq_same_odd (a b k ell1 ξ ζ : ℝ) :
    ‖Complex.I * F1 a b k ell1 ξ - Complex.I * F1 a b k ell1 ζ‖ ^ 2 =
      (k / a) ^ 2 * (ξ - ζ) ^ 2 + ell1 ^ 2 * (ξ ^ 2 - ζ ^ 2) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [F1, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Opposite-group trial norm lower bound for even / odd groups. -/
lemma norm_sq_opp_even_ge {a b k ell0 D ξ ζ : ℝ} (ha : 0 < a) (hl0 : ell0 < 0)
    (hξ : |ξ| ≤ D / 2) (hζ : |ζ| ≤ D / 2) :
    4 * a ^ 2 + 2 * a * ell0 * D ^ 2 ≤ ‖F0 a b k ell0 ξ + F0 a b k ell0 ζ‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [F0, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have hsq : ξ ^ 2 + ζ ^ 2 ≤ D ^ 2 / 2 := by
    rw [← sq_abs ξ, ← sq_abs ζ]
    nlinarith [abs_nonneg ξ, abs_nonneg ζ]
  have hneg : 4 * a * ell0 ≤ 0 := by nlinarith [ha, hl0]
  have h3 : 4 * a * ell0 * (D ^ 2 / 2) ≤ 4 * a * ell0 * (ξ ^ 2 + ζ ^ 2) := by nlinarith [hneg, hsq]
  have h1 : (2 * a + ell0 * (ξ ^ 2 + ζ ^ 2)) ^ 2 ≥ 4 * a ^ 2 + 4 * a * ell0 * (ξ ^ 2 + ζ ^ 2) := by
    nlinarith [sq_nonneg (ell0 * (ξ ^ 2 + ζ ^ 2))]
  have h2 : 0 ≤ ((k / b) * ξ + (k / b) * ζ) ^ 2 := sq_nonneg _
  linarith

lemma norm_sq_opp_odd_ge {a b k ell1 D ξ ζ : ℝ} (hb : 0 < b) (hl1 : ell1 < 0)
    (hξ : |ξ| ≤ D / 2) (hζ : |ζ| ≤ D / 2) :
    4 * b ^ 2 + 2 * b * ell1 * D ^ 2 ≤ ‖Complex.I * F1 a b k ell1 ξ + Complex.I * F1 a b k ell1 ζ‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [F1, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have hsq : ξ ^ 2 + ζ ^ 2 ≤ D ^ 2 / 2 := by
    rw [← sq_abs ξ, ← sq_abs ζ]
    nlinarith [abs_nonneg ξ, abs_nonneg ζ]
  have hneg : 4 * b * ell1 ≤ 0 := by nlinarith [hb, hl1]
  have h3 : 4 * b * ell1 * (D ^ 2 / 2) ≤ 4 * b * ell1 * (ξ ^ 2 + ζ ^ 2) := by nlinarith [hneg, hsq]
  have h1 : (2 * b + ell1 * (ξ ^ 2 + ζ ^ 2)) ^ 2 ≥ 4 * b ^ 2 + 4 * b * ell1 * (ξ ^ 2 + ζ ^ 2) := by
    nlinarith [sq_nonneg (ell1 * (ξ ^ 2 + ζ ^ 2))]
  have h2 : 0 ≤ ((k / a) * ξ + (k / a) * ζ) ^ 2 := sq_nonneg _
  linarith

/-- Exact cubic cancellation remainder bound:
`4 (1 - ξ^2 - ζ^2) sin(ξ - ζ) - 4 (gVir ξ - gVir ζ) cos(ξ - ζ) ≤ (16/45) |v|^5 + (8/9) (ξ^2 + ξζ + ζ^2) |v|^3`. -/
lemma cubic_cancel_rem_le (ξ ζ : ℝ) :
    let v := ξ - ζ
    let C := ξ ^ 2 + ξ * ζ + ζ ^ 2
    4 * (1 - ξ ^ 2 - ζ ^ 2) * Real.sin v - 4 * (gVir ξ - gVir ζ) * Real.cos v ≤
      (16 / 45 : ℝ) * |v| ^ 5 + (8 / 9 : ℝ) * C * |v| ^ 3 := by
  intro v C
  have hC_nn : 0 ≤ C := by simp only [C]; nlinarith [sq_nonneg (ξ + ζ / 2), sq_nonneg ζ]
  have hid : 4 * (1 - ξ ^ 2 - ζ ^ 2) * Real.sin v - 4 * (gVir ξ - gVir ζ) * Real.cos v =
      4 * ((Real.sin v - v * Real.cos v - v ^ 3 / 3) +
           (v ^ 2 / 3) * (v - Real.sin v) -
           (2 * C / 3) * (Real.sin v - v * Real.cos v)) := by
    simp only [gVir, v, C]; ring
  rw [hid]
  have h1 := le_trans (le_abs_self _) (TrigBounds.abs_sin_sub_mul_cos_sub_cube_le v)
  have h2 := le_trans (le_abs_self _) (TrigBounds.abs_sub_sin_le v)
  have h3 := le_trans (neg_le_abs _) (TrigBounds.abs_sin_sub_mul_cos_le v)
  have hv2 : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
  have h2' : (v ^ 2 / 3) * (v - Real.sin v) ≤ |v| ^ 5 / 18 := by
    rw [hv2]; nlinarith [sq_nonneg |v|, abs_nonneg v]
  have h3' : -(2 * C / 3) * (Real.sin v - v * Real.cos v) ≤ (2 / 9 : ℝ) * C * |v| ^ 3 := by
    nlinarith [hC_nn]
  linarith

/-- Centered fourth-moment identities (O'Keeffe Eq. (D5)):
when `∑_B x_a t_a = 0`, `∑_{a,b ∈ B} x_a x_b (t_a - t_b)^4 = 2 (1-b) M_4 + 6 V^2`
and `∑_{a,b ∈ B} x_a x_b (t_a^2 + t_a t_b + t_b^2) (t_a - t_b)^2 = 2 (1-b) M_4`. -/
lemma centered_fourth_moments {m : ℕ} (T : Macrostate m) (B : Finset (Fin m)) (t : Fin m → ℝ)
    (hcent : ∑ a ∈ B, T.x a * t a = 0) :
    let M4 := ∑ a ∈ B, T.x a * (t a) ^ 4
    let V := ∑ a ∈ B, T.x a * (t a) ^ 2
    let massB := ∑ a ∈ B, T.x a
    (∑ a ∈ B, ∑ b ∈ B, T.x a * T.x b * (t a - t b) ^ 4 = 2 * massB * M4 + 6 * V ^ 2) ∧
    (∑ a ∈ B, ∑ b ∈ B, T.x a * T.x b * ((t a) ^ 2 + t a * t b + (t b) ^ 2) * (t a - t b) ^ 2 = 2 * massB * M4) := by
  intro M4 V massB
  have h3 : ∀ a b : Fin m, T.x a * T.x b * (t a - t b) ^ 4 =
      (T.x a * (t a) ^ 4) * T.x b - 4 * (T.x a * (t a) ^ 3) * (T.x b * t b) +
      6 * (T.x a * (t a) ^ 2) * (T.x b * (t b) ^ 2) - 4 * (T.x a * t a) * (T.x b * (t b) ^ 3) +
      T.x a * (T.x b * (t b) ^ 4) := fun a b => by ring
  have h4 : ∀ a b : Fin m, T.x a * T.x b * ((t a) ^ 2 + t a * t b + (t b) ^ 2) * (t a - t b) ^ 2 =
      (T.x a * (t a) ^ 4) * T.x b - (T.x a * (t a) ^ 3) * (T.x b * t b) -
      (T.x a * t a) * (T.x b * (t b) ^ 3) + T.x a * (T.x b * (t b) ^ 4) := fun a b => by ring
  have hprod_sum : ∀ (f g : Fin m → ℝ), ∑ a ∈ B, ∑ b ∈ B, f a * g b = (∑ a ∈ B, f a) * (∑ b ∈ B, g b) := by
    intro f g; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  constructor
  · simp_rw [h3]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have s1 := hprod_sum (fun a => T.x a * t a ^ 4) T.x
    have s2 : ∑ a ∈ B, ∑ b ∈ B, 4 * (T.x a * t a ^ 3) * (T.x b * t b) = 4 * (∑ a ∈ B, T.x a * t a ^ 3) * (∑ b ∈ B, T.x b * t b) := by
      have := hprod_sum (fun a => 4 * (T.x a * t a ^ 3)) (fun b => T.x b * t b)
      rw [this, ← Finset.mul_sum]
    have s3 : ∑ a ∈ B, ∑ b ∈ B, 6 * (T.x a * t a ^ 2) * (T.x b * t b ^ 2) = 6 * (∑ a ∈ B, T.x a * t a ^ 2) * (∑ b ∈ B, T.x b * t b ^ 2) := by
      have := hprod_sum (fun a => 6 * (T.x a * t a ^ 2)) (fun b => T.x b * t b ^ 2)
      rw [this, ← Finset.mul_sum]
    have s4 : ∑ a ∈ B, ∑ b ∈ B, 4 * (T.x a * t a) * (T.x b * t b ^ 3) = 4 * (∑ a ∈ B, T.x a * t a) * (∑ b ∈ B, T.x b * t b ^ 3) := by
      have := hprod_sum (fun a => 4 * (T.x a * t a)) (fun b => T.x b * t b ^ 3)
      rw [this, ← Finset.mul_sum]
    have s5 := hprod_sum T.x (fun b => T.x b * t b ^ 4)
    rw [s1, s2, s3, s4, s5, hcent]; simp only [M4, V, massB]; ring
  · simp_rw [h4, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hprod_sum (fun a => T.x a * t a ^ 4) T.x,
        hprod_sum (fun a => T.x a * t a ^ 3) (fun b => T.x b * t b),
        hprod_sum (fun a => T.x a * t a) (fun b => T.x b * t b ^ 3),
        hprod_sum T.x (fun b => T.x b * t b ^ 4), hcent]
    simp only [M4, massB]; ring

private lemma quarter_trig_aux (r : Fin 4) (x : ℝ) :
    (Real.sin (((r.val : ℝ) - ((r + 1 : Fin 4).val : ℝ)) * (Real.pi / 2) + x) = -Real.cos x ∧
     Real.cos (((r.val : ℝ) - ((r + 1 : Fin 4).val : ℝ)) * (Real.pi / 2) + x) = Real.sin x) ∧
    (Real.sin (((r.val : ℝ) - ((r + 2 : Fin 4).val : ℝ)) * (Real.pi / 2) + x) = -Real.sin x ∧
     Real.cos (((r.val : ℝ) - ((r + 2 : Fin 4).val : ℝ)) * (Real.pi / 2) + x) = -Real.cos x) ∧
    (Real.sin (((r.val : ℝ) - ((r + 3 : Fin 4).val : ℝ)) * (Real.pi / 2) + x) = Real.cos x ∧
     Real.cos (((r.val : ℝ) - ((r + 3 : Fin 4).val : ℝ)) * (Real.pi / 2) + x) = -Real.sin x) := by
  rcases r with ⟨v, hv⟩
  interval_cases v
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [show (((0 : ℕ) : ℝ) - (((⟨0, hv⟩ + 1 : Fin 4).val : ℕ) : ℝ)) * (Real.pi / 2) + x = x - Real.pi / 2 by norm_num [Fin.val_add]; ring]; exact Real.sin_sub_pi_div_two x
    · rw [show (((0 : ℕ) : ℝ) - (((⟨0, hv⟩ + 1 : Fin 4).val : ℕ) : ℝ)) * (Real.pi / 2) + x = x - Real.pi / 2 by norm_num [Fin.val_add]; ring]; exact Real.cos_sub_pi_div_two x
    · rw [show (((0 : ℕ) : ℝ) - (((⟨0, hv⟩ + 2 : Fin 4).val : ℕ) : ℝ)) * (Real.pi / 2) + x = x - Real.pi by norm_num [Fin.val_add]; ring]; exact Real.sin_sub_pi x
    · rw [show (((0 : ℕ) : ℝ) - (((⟨0, hv⟩ + 2 : Fin 4).val : ℕ) : ℝ)) * (Real.pi / 2) + x = x - Real.pi by norm_num [Fin.val_add]; ring]; exact Real.cos_sub_pi x
    · rw [show (((0 : ℕ) : ℝ) - (((⟨0, hv⟩ + 3 : Fin 4).val : ℕ) : ℝ)) * (Real.pi / 2) + x = (x + Real.pi / 2) + (-1 : ℤ) * (2 * Real.pi) by norm_num [Fin.val_add]; ring, Real.sin_add_int_mul_two_pi]; exact Real.sin_add_pi_div_two x
    · rw [show (((0 : ℕ) : ℝ) - (((⟨0, hv⟩ + 3 : Fin 4).val : ℕ) : ℝ)) * (Real.pi / 2) + x = (x + Real.pi / 2) + (-1 : ℤ) * (2 * Real.pi) by norm_num [Fin.val_add]; ring, Real.cos_add_int_mul_two_pi]; exact Real.cos_add_pi_div_two x
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [show (((1 : ℕ) : ℝ) - (((⟨1, hv⟩ + 1 : Fin 4).val : ℕ) : ℝ)) * (Real.pi / 2) + x = x - Real.pi / 2 by norm_num [Fin.val_add]; ring]; exact Real.sin_sub_pi_div_two x
    · rw [show (((1 : ℕ) : ℝ) - (((⟨1, hv⟩ + 1 : Fin 4).val : ℕ) : ℝ)) * (Real.pi / 2) + x = x - Real.pi / 2 by norm_num [Fin.val_add]; ring]; exact Real.cos_sub_pi_div_two x
    · rw [show (((1 : ℕ) : ℝ) - (((⟨1, hv⟩ + 2 : Fin 4).val : ℕ) : ℝ)) * (Real.pi / 2) + x = x - Real.pi by norm_num [Fin.val_add]; ring]; exact Real.sin_sub_pi x
    · rw [show (((1 : ℕ) : ℝ) - (((⟨1, hv⟩ + 2 : Fin 4).val : ℕ) : ℝ)) * (Real.pi / 2) + x = x - Real.pi by norm_num [Fin.val_add]; ring]; exact Real.cos_sub_pi x
    · rw [show (((1 : ℕ) : ℝ) - (((⟨1, hv⟩ + 3 : Fin 4).val : ℕ) : ℝ)) * (Real.pi / 2) + x = x + Real.pi / 2 by norm_num [Fin.val_add]; ring]; exact Real.sin_add_pi_div_two x
    · rw [show (((1 : ℕ) : ℝ) - (((⟨1, hv⟩ + 3 : Fin 4).val : ℕ) : ℝ)) * (Real.pi / 2) + x = x + Real.pi / 2 by norm_num [Fin.val_add]; ring]; exact Real.cos_add_pi_div_two x
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [show (((2 : ℕ) : ℝ) - (((⟨2, hv⟩ + 1 : Fin 4).val : ℕ) : ℝ)) * (Real.pi / 2) + x = x - Real.pi / 2 by norm_num [Fin.val_add]; ring]; exact Real.sin_sub_pi_div_two x
    · rw [show (((2 : ℕ) : ℝ) - (((⟨2, hv⟩ + 1 : Fin 4).val : ℕ) : ℝ)) * (Real.pi / 2) + x = x - Real.pi / 2 by norm_num [Fin.val_add]; ring]; exact Real.cos_sub_pi_div_two x
    · rw [show (((2 : ℕ) : ℝ) - (((⟨2, hv⟩ + 2 : Fin 4).val : ℕ) : ℝ)) * (Real.pi / 2) + x = x + Real.pi by norm_num [Fin.val_add]; ring]; exact Real.sin_add_pi x
    · rw [show (((2 : ℕ) : ℝ) - (((⟨2, hv⟩ + 2 : Fin 4).val : ℕ) : ℝ)) * (Real.pi / 2) + x = x + Real.pi by norm_num [Fin.val_add]; ring]; exact Real.cos_add_pi x
    · rw [show (((2 : ℕ) : ℝ) - (((⟨2, hv⟩ + 3 : Fin 4).val : ℕ) : ℝ)) * (Real.pi / 2) + x = x + Real.pi / 2 by norm_num [Fin.val_add]; ring]; exact Real.sin_add_pi_div_two x
    · rw [show (((2 : ℕ) : ℝ) - (((⟨2, hv⟩ + 3 : Fin 4).val : ℕ) : ℝ)) * (Real.pi / 2) + x = x + Real.pi / 2 by norm_num [Fin.val_add]; ring]; exact Real.cos_add_pi_div_two x
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [show (((3 : ℕ) : ℝ) - (((⟨3, hv⟩ + 1 : Fin 4).val : ℕ) : ℝ)) * (Real.pi / 2) + x = (x - Real.pi / 2) + (1 : ℤ) * (2 * Real.pi) by norm_num [Fin.val_add]; ring, Real.sin_add_int_mul_two_pi]; exact Real.sin_sub_pi_div_two x
    · rw [show (((3 : ℕ) : ℝ) - (((⟨3, hv⟩ + 1 : Fin 4).val : ℕ) : ℝ)) * (Real.pi / 2) + x = (x - Real.pi / 2) + (1 : ℤ) * (2 * Real.pi) by norm_num [Fin.val_add]; ring, Real.cos_add_int_mul_two_pi]; exact Real.cos_sub_pi_div_two x
    · rw [show (((3 : ℕ) : ℝ) - (((⟨3, hv⟩ + 2 : Fin 4).val : ℕ) : ℝ)) * (Real.pi / 2) + x = x + Real.pi by norm_num [Fin.val_add]; ring]; exact Real.sin_add_pi x
    · rw [show (((3 : ℕ) : ℝ) - (((⟨3, hv⟩ + 2 : Fin 4).val : ℕ) : ℝ)) * (Real.pi / 2) + x = x + Real.pi by norm_num [Fin.val_add]; ring]; exact Real.cos_add_pi x
    · rw [show (((3 : ℕ) : ℝ) - (((⟨3, hv⟩ + 3 : Fin 4).val : ℕ) : ℝ)) * (Real.pi / 2) + x = x + Real.pi / 2 by norm_num [Fin.val_add]; ring]; exact Real.sin_add_pi_div_two x
    · rw [show (((3 : ℕ) : ℝ) - (((⟨3, hv⟩ + 3 : Fin 4).val : ℕ) : ℝ)) * (Real.pi / 2) + x = x + Real.pi / 2 by norm_num [Fin.val_add]; ring]; exact Real.cos_add_pi_div_two x

set_option maxHeartbeats 600000 in
private lemma adj_pair_bound {a b k ell0 ell1 Th D ellMax Ac Bc : ℝ}
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hk_pos : 0 < k)
    (hpyth : a ^ 2 + b ^ 2 = 2)
    (hell0_eq : ell0 = -(1 + k ^ 2 / (2 * b ^ 2)) / a)
    (hell1_eq : ell1 = -(1 + k ^ 2 / (2 * a ^ 2)) / b)
    (hell0_neg : ell0 < 0) (hell1_neg : ell1 < 0)
    (hAc_eq : Ac = (k / a * ell0 + k / b * ell1) / 2)
    (hBc_eq : Bc = (k / a * ell0 - k / b * ell1) / 2)
    (hAc_neg : Ac < 0)
    (hellMax_eq : ellMax = max (-ell0) (-ell1))
    (hD_eq : D = 2 * Th) (hTh_pos : 0 < Th) (hD_le_pi : D ≤ Real.pi)
    (r : Fin 4) {ξ ζ Nval xyval : ℝ}
    (hξ : |ξ| ≤ Th) (hζ : |ζ| ≤ Th) (hN1 : 0 ≤ Nval) (hN2 : Nval ≤ xyval) :
    2 * Nval * Real.sin (ξ - ζ) * ‖fMain a b k ell0 ell1 r ξ - fMain a b k ell0 ell1 (r + 1) ζ‖ ^ 2 ≤
    4 * Nval * (gVir ξ - gVir ζ) * Real.cos (ξ - ζ) -
    4 * k * Nval * (ξ - ζ) ^ 2 +
    ((2 / 3 : ℝ) * k - Ac) * Nval * (ξ - ζ) ^ 4 +
    D * ((16 / 45 : ℝ) * Nval * (ξ - ζ) ^ 4 +
         (8 / 9 : ℝ) * Nval * (ξ ^ 2 + ξ * ζ + ζ ^ 2) * (ξ - ζ) ^ 2) +
    2 * ellMax ^ 2 * D * xyval * (ξ ^ 4 + ζ ^ 4) +
    8 * |Bc| * Th ^ 2 * xyval * (ξ ^ 2 + ζ ^ 2) := by
  set v := ξ - ζ
  have hvD : |v| ≤ D := by simp only [v, hD_eq]; linarith [abs_sub ξ ζ]
  have hv_pi : |v| ≤ Real.pi := le_trans hvD hD_le_pi
  have ha0 : a ≠ 0 := ne_of_gt ha_pos
  have hb0 : b ≠ 0 := ne_of_gt hb_pos
  have hnorm_exp : ∃ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) ∧
      ‖fMain a b k ell0 ell1 r ξ - fMain a b k ell0 ell1 (r + 1) ζ‖ ^ 2 =
        2 - 2 * (ξ ^ 2 + ζ ^ 2) - 2 * k * v +
        (if r = 0 ∨ r = 2 then ell0 ^ 2 * ξ ^ 4 + ell1 ^ 2 * ζ ^ 4 else ell1 ^ 2 * ξ ^ 4 + ell0 ^ 2 * ζ ^ 4) +
        2 * Ac * ξ * ζ * v + 2 * sgn * Bc * ξ * ζ * (ξ + ζ) := by
    have hr4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by revert r; decide
    rcases hr4 with rfl | rfl | rfl | rfl
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [if_pos (Or.inl rfl)]
      rw [show (0 + 1 : Fin 4) = 1 by decide]
      simp only [fMain]
      rw [norm_sq_adj_even_odd ha0 hb0 hpyth hell0_eq hell1_eq ξ ζ]
      rw [hAc_eq, hBc_eq]; simp only [v]; ring
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [if_neg (by decide)]
      rw [show (1 + 1 : Fin 4) = 2 by decide]
      simp only [fMain, sub_neg_eq_add]
      rw [norm_sq_adj_odd_even ha0 hb0 hpyth hell0_eq hell1_eq ξ ζ]
      rw [hAc_eq, hBc_eq]; simp only [v]; ring
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [if_pos (Or.inr rfl)]
      rw [show (2 + 1 : Fin 4) = 3 by decide]
      simp only [fMain, sub_neg_eq_add]
      rw [show -(F0 a b k ell0 ξ) + Complex.I * F1 a b k ell1 ζ = -(F0 a b k ell0 ξ - Complex.I * F1 a b k ell1 ζ) by ring,
          norm_neg, norm_sq_adj_even_odd ha0 hb0 hpyth hell0_eq hell1_eq ξ ζ]
      rw [hAc_eq, hBc_eq]; simp only [v]; ring
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [if_neg (by decide)]
      rw [show (3 + 1 : Fin 4) = 0 by decide]
      simp only [fMain]
      rw [show -(Complex.I * F1 a b k ell1 ξ) - F0 a b k ell0 ζ = -(Complex.I * F1 a b k ell1 ξ + F0 a b k ell0 ζ) by ring,
          norm_neg, norm_sq_adj_odd_even ha0 hb0 hpyth hell0_eq hell1_eq ξ ζ]
      rw [hAc_eq, hBc_eq]; simp only [v]; ring
  obtain ⟨sgn, hsgn, hnorm_exact⟩ := hnorm_exp
  have h1_rem := cubic_cancel_rem_le ξ ζ
  have h1_remD : (16 / 45 : ℝ) * |v| ^ 5 + (8 / 9 : ℝ) * (ξ ^ 2 + ξ * ζ + ζ ^ 2) * |v| ^ 3 ≤
      D * ((16 / 45 : ℝ) * v ^ 4 + (8 / 9 : ℝ) * (ξ ^ 2 + ξ * ζ + ζ ^ 2) * v ^ 2) := by
    have hC_nn : 0 ≤ ξ ^ 2 + ξ * ζ + ζ ^ 2 := by nlinarith [sq_nonneg (ξ + ζ / 2), sq_nonneg ζ]
    have hv2 : |v| ^ 2 = v ^ 2 := sq_abs v
    have hv4 : |v| ^ 4 = v ^ 4 := by rw [show |v| ^ 4 = (|v| ^ 2) ^ 2 by ring, hv2]; ring
    have h5 : |v| ^ 5 ≤ D * v ^ 4 := by
      rw [show |v| ^ 5 = |v| * |v| ^ 4 by ring, hv4]; exact mul_le_mul_of_nonneg_right hvD (by positivity)
    have h3 : |v| ^ 3 ≤ D * v ^ 2 := by
      rw [show |v| ^ 3 = |v| * |v| ^ 2 by ring, hv2]; exact mul_le_mul_of_nonneg_right hvD (sq_nonneg v)
    have ht1 : (16 / 45 : ℝ) * |v| ^ 5 ≤ (16 / 45 : ℝ) * (D * v ^ 4) := mul_le_mul_of_nonneg_left h5 (by norm_num)
    have ht2 : (8 / 9 : ℝ) * (ξ ^ 2 + ξ * ζ + ζ ^ 2) * |v| ^ 3 ≤ (8 / 9 : ℝ) * (ξ ^ 2 + ξ * ζ + ζ ^ 2) * (D * v ^ 2) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    linarith
  have h2_kv : -4 * k * (v * Real.sin v) ≤ -4 * k * v ^ 2 + (2 / 3 : ℝ) * k * v ^ 4 := by
    have hms := TrigBounds.mul_sin_ge_sq_sub_fourth v
    nlinarith only [hk_pos, hms]
  have h3_Ac : 4 * Ac * ξ * ζ * (v * Real.sin v) ≤ -Ac * v ^ 4 := by
    have hms := TrigBounds.mul_sin_nonneg_and_le_sq hv_pi
    have hxz : -(v ^ 2 / 4) ≤ ξ * ζ := by simp only [v]; nlinarith only [sq_nonneg (ξ + ζ)]
    have h1 : 4 * Ac * (ξ * ζ) ≤ -Ac * v ^ 2 := by nlinarith only [hAc_neg, hxz]
    have h2 : 4 * Ac * (ξ * ζ) * (v * Real.sin v) ≤ (-Ac * v ^ 2) * v ^ 2 := by
      have hpos : 0 ≤ -Ac * v ^ 2 := by nlinarith only [hAc_neg, sq_nonneg v]
      have ha : 4 * Ac * (ξ * ζ) * (v * Real.sin v) ≤ (-Ac * v ^ 2) * (v * Real.sin v) :=
        mul_le_mul_of_nonneg_right h1 hms.1
      have hb : (-Ac * v ^ 2) * (v * Real.sin v) ≤ (-Ac * v ^ 2) * v ^ 2 :=
        mul_le_mul_of_nonneg_left hms.2 hpos
      linarith only [ha, hb]
    linarith only [h2]
  have h4_quart : 2 * (if r = 0 ∨ r = 2 then ell0 ^ 2 * ξ ^ 4 + ell1 ^ 2 * ζ ^ 4 else ell1 ^ 2 * ξ ^ 4 + ell0 ^ 2 * ζ ^ 4) * Real.sin v ≤
      2 * ellMax ^ 2 * D * (ξ ^ 4 + ζ ^ 4) := by
    have hsinD : Real.sin v ≤ D := le_trans (le_trans (le_abs_self _) (TrigBounds.abs_sin_le_abs v)) hvD
    have hl0_le : ell0 ^ 2 ≤ ellMax ^ 2 := by
      have h1 : -ell0 ≤ ellMax := by rw [hellMax_eq]; exact le_max_left _ _
      nlinarith only [hell0_neg, h1]
    have hl1_le : ell1 ^ 2 ≤ ellMax ^ 2 := by
      have h1 : -ell1 ≤ ellMax := by rw [hellMax_eq]; exact le_max_right _ _
      nlinarith only [hell1_neg, h1]
    have hq_nn : 0 ≤ (if r = 0 ∨ r = 2 then ell0 ^ 2 * ξ ^ 4 + ell1 ^ 2 * ζ ^ 4 else ell1 ^ 2 * ξ ^ 4 + ell0 ^ 2 * ζ ^ 4) := by
      split_ifs <;> positivity
    have hq_le : (if r = 0 ∨ r = 2 then ell0 ^ 2 * ξ ^ 4 + ell1 ^ 2 * ζ ^ 4 else ell1 ^ 2 * ξ ^ 4 + ell0 ^ 2 * ζ ^ 4) ≤
        ellMax ^ 2 * (ξ ^ 4 + ζ ^ 4) := by
      split_ifs <;> nlinarith only [hl0_le, hl1_le, sq_nonneg (ξ ^ 2), sq_nonneg (ζ ^ 2)]
    have hD_nn : 0 ≤ D := by linarith only [hD_eq, hTh_pos]
    nlinarith only [hsinD, hq_nn, hq_le, hD_nn]
  have h5_Bc : 4 * sgn * Bc * ξ * ζ * (ξ + ζ) * Real.sin v ≤ 8 * |Bc| * Th ^ 2 * (ξ ^ 2 + ζ ^ 2) := by
    have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hsin_le : |Real.sin v| ≤ |ξ| + |ζ| :=
      le_trans (TrigBounds.abs_sin_le_abs v) (by simp only [v]; exact abs_sub ξ ζ)
    have h1 : 4 * sgn * Bc * ξ * ζ * (ξ + ζ) * Real.sin v ≤
        4 * |Bc| * (|ξ| * |ζ| * (|ξ| + |ζ|) * (|ξ| + |ζ|)) := by
      calc 4 * sgn * Bc * ξ * ζ * (ξ + ζ) * Real.sin v
          ≤ |4 * sgn * Bc * ξ * ζ * (ξ + ζ) * Real.sin v| := le_abs_self _
        _ = 4 * |sgn| * |Bc| * |ξ| * |ζ| * |ξ + ζ| * |Real.sin v| := by
            simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        _ = 4 * |Bc| * (|ξ| * |ζ| * |ξ + ζ| * |Real.sin v|) := by rw [hsgn_abs]; ring
        _ ≤ 4 * |Bc| * (|ξ| * |ζ| * (|ξ| + |ζ|) * (|ξ| + |ζ|)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have ha1 := abs_add_le ξ ζ
            have hnn1 : 0 ≤ |ξ| * |ζ| := by positivity
            have hprod : |ξ + ζ| * |Real.sin v| ≤ (|ξ| + |ζ|) * (|ξ| + |ζ|) :=
              mul_le_mul ha1 hsin_le (abs_nonneg _) (by positivity)
            have hmul' := mul_le_mul_of_nonneg_left hprod hnn1
            linarith only [hmul']
    have h2 : |ξ| * |ζ| * (|ξ| + |ζ|) * (|ξ| + |ζ|) ≤ 2 * Th ^ 2 * (ξ ^ 2 + ζ ^ 2) := by
      have ha : |ξ| * |ζ| ≤ (ξ ^ 2 + ζ ^ 2) / 2 := by nlinarith only [sq_nonneg (|ξ| - |ζ|), sq_abs ξ, sq_abs ζ]
      have hb' : (|ξ| + |ζ|) ^ 2 ≤ 2 * (ξ ^ 2 + ζ ^ 2) := by nlinarith only [sq_nonneg (|ξ| - |ζ|), sq_abs ξ, sq_abs ζ]
      have hc' : ξ ^ 2 + ζ ^ 2 ≤ 2 * Th ^ 2 := by rw [← sq_abs ξ, ← sq_abs ζ]; nlinarith only [hξ, hζ, abs_nonneg ξ, abs_nonneg ζ]
      have h1' : (|ξ| * |ζ|) * ((|ξ| + |ζ|) ^ 2) ≤ ((ξ ^ 2 + ζ ^ 2) / 2) * (2 * (ξ ^ 2 + ζ ^ 2)) :=
        mul_le_mul ha hb' (sq_nonneg _) (by positivity)
      have h2' : (ξ ^ 2 + ζ ^ 2) * (ξ ^ 2 + ζ ^ 2) ≤ (2 * Th ^ 2) * (ξ ^ 2 + ζ ^ 2) :=
        mul_le_mul_of_nonneg_right hc' (by positivity)
      linarith only [h1', h2']
    nlinarith only [h1, h2, abs_nonneg Bc]
  rw [hnorm_exact]
  have hcomb : 2 * Real.sin v * (2 - 2 * (ξ ^ 2 + ζ ^ 2) - 2 * k * v +
        (if r = 0 ∨ r = 2 then ell0 ^ 2 * ξ ^ 4 + ell1 ^ 2 * ζ ^ 4 else ell1 ^ 2 * ξ ^ 4 + ell0 ^ 2 * ζ ^ 4) +
        2 * Ac * ξ * ζ * v + 2 * sgn * Bc * ξ * ζ * (ξ + ζ)) ≤
      4 * (gVir ξ - gVir ζ) * Real.cos v - 4 * k * v ^ 2 +
      ((2 / 3 : ℝ) * k - Ac) * v ^ 4 +
      D * ((16 / 45 : ℝ) * v ^ 4 + (8 / 9 : ℝ) * (ξ ^ 2 + ξ * ζ + ζ ^ 2) * v ^ 2) +
      2 * ellMax ^ 2 * D * (ξ ^ 4 + ζ ^ 4) + 8 * |Bc| * Th ^ 2 * (ξ ^ 2 + ζ ^ 2) := by
    linarith only [h1_rem, h1_remD, h2_kv, h3_Ac, h4_quart, h5_Bc]
  have hmul := mul_le_mul_of_nonneg_left hcomb hN1
  have hpos1 : 0 ≤ 2 * ellMax ^ 2 * D * (ξ ^ 4 + ζ ^ 4) := by
    have : 0 ≤ D := by linarith only [hD_eq, hTh_pos]
    positivity
  have hpos2 : 0 ≤ 8 * |Bc| * Th ^ 2 * (ξ ^ 2 + ζ ^ 2) := by positivity
  nlinarith only [hmul, hN2, hpos1, hpos2]

set_option maxHeartbeats 2500000 in
/-- Main-Cluster Estimate Theorem (Part 2):
Under `ValidNearScalars`, `ValidCaseScalars`, and `checkMainTree = true`, the main-main Hessian
contribution `Q_BB` of our Pythagorean Rhombus trial vector satisfies:
`Q_BB ≤ -c_B * V + Bnd`,
where `Bnd = 4 ∑_{a ∈ B} ∑_{e ∈ E} N_{ae} gVir(t_a) sin(θ_a - θ_e)`! -/
theorem main_cluster_estimate {m : ℕ} {np : NearChecker.NearParams} {cp : NearChecker.CaseParams}
    (hSc : NearBase.ValidNearScalars np) (hC : ValidCaseScalars np cp)
    {T : Macrostate m} (ns : NearBase.NearState np T)
    (hcase_lo : (cp.dLo : ℝ) ≤ (ns.X 0 + ns.X 2) - (ns.X 1 + ns.X 3))
    (hcase_hi : (ns.X 0 + ns.X 2) - (ns.X 1 + ns.X 3) ≤ (cp.dHi : ℝ))
    {mainTree : NearChecker.MainTree}
    (hMain : NearChecker.checkMainTree np cp mainTree np.m3 np.M np.m3 np.M np.m3 np.M = true) :
    let a := (cp.a : ℝ); let b := (cp.b : ℝ); let k := (np.k : ℝ)
    let ell0 := (NearChecker.caseEll0 np cp : ℝ)
    let ell1 := (NearChecker.caseEll1 np cp : ℝ)
    let cB := (cp.gB : ℝ) - (NearChecker.caseRrem np cp : ℝ)
    let fB : Fin m → ℂ := fun p => fMain a b k ell0 ell1 (ns.j p) (ns.t p)
    (ns.X 0 ≤ (cp.Meven : ℝ) ∧ ns.X 2 ≤ (cp.Meven : ℝ) ∧ ns.X 1 ≤ (cp.Modd : ℝ) ∧ ns.X 3 ≤ (cp.Modd : ℝ) ∧
     ns.X 0 + ns.X 1 ≤ (cp.SadjC : ℝ) ∧ ns.X 1 + ns.X 2 ≤ (cp.SadjC : ℝ) ∧
     ns.X 2 + ns.X 3 ≤ (cp.SadjC : ℝ) ∧ ns.X 3 + ns.X 0 ≤ (cp.SadjC : ℝ)) ∧
    (∑ p ∈ ns.B, ∑ q ∈ ns.B, T.N p q * Real.cos (T.θ p - T.θ q) * ‖fB p - fB q‖ ^ 2 ≤
      -cB * ns.V + 4 * ∑ p ∈ ns.B, ∑ e ∈ ns.E, T.N p e * gVir (ns.t p) * Real.sin (T.θ p - T.θ e)) := by
  intro a b k ell0 ell1 cB fB
  -- Step 1: Extract exact Coupled Young & cap bounds from checkMainTree_sound!
  have hb_nn : 0 ≤ ns.b := by rw [ns.hb_def]; exact Finset.sum_nonneg fun e _ => T.hx_nonneg e
  have hCY := NearChecker.checkMainTree_sound hSc.hk_pos hC.htau_pos (le_of_lt hSc.hmu_2M) (le_of_lt hSc.h1_3M)
    ⟨ns.hX_lo 0, ns.hX_lo 1, ns.hX_lo 2, ns.hX_lo 3⟩
    ⟨ns.hX_hi 0, ns.hX_hi 1, ns.hX_hi 2, ns.hX_hi 3⟩
    (by linarith [ns.hX_sum, ns.hb_le]) (by linarith [ns.hX_sum, hb_nn])
    hcase_lo hcase_hi
    (by simpa using ns.hX_opp 0) (by simpa using ns.hX_opp 1)
    (by simpa using ns.hX_opp 2) (by simpa using ns.hX_opp 3)
    mainTree np.m3 np.M np.m3 np.M np.m3 np.M
    (le_refl _) (le_refl _) (le_refl _) (le_refl _) (le_refl _) (le_refl _)
    (ns.hX_lo 0) (ns.hX_hi 0) (ns.hX_lo 1) (ns.hX_hi 1) (ns.hX_lo 2) (ns.hX_hi 2) hMain
  refine ⟨⟨hCY.1, hCY.2.1, hCY.2.2.1, hCY.2.2.2.1,
    hCY.2.2.2.2.1, hCY.2.2.2.2.2.1, hCY.2.2.2.2.2.2.1, hCY.2.2.2.2.2.2.2.1⟩, ?_⟩
  -- Step 2: Partition B into Bg r = B.filter (ns.j · = r) and establish group trig identities
  classical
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
  have hdiff_t : ∀ p q : Fin m, ns.u p - ns.u q = ns.t p - ns.t q := fun p q => by
    rw [ns.ht_def p, ns.ht_def q]; ring
  have hdiff_trig : ∀ p q : Fin m,
      (ns.j p = ns.j q → Real.sin (T.θ p - T.θ q) = Real.sin (ns.t p - ns.t q) ∧
                         Real.cos (T.θ p - T.θ q) = Real.cos (ns.t p - ns.t q)) ∧
      (ns.j q = ns.j p + 1 → Real.sin (T.θ p - T.θ q) = -Real.cos (ns.t p - ns.t q) ∧
                             Real.cos (T.θ p - T.θ q) = Real.sin (ns.t p - ns.t q)) ∧
      (ns.j q = ns.j p + 2 → Real.sin (T.θ p - T.θ q) = -Real.sin (ns.t p - ns.t q) ∧
                             Real.cos (T.θ p - T.θ q) = -Real.cos (ns.t p - ns.t q)) ∧
      (ns.j q = ns.j p + 3 → Real.sin (T.θ p - T.θ q) = Real.cos (ns.t p - ns.t q) ∧
                             Real.cos (T.θ p - T.θ q) = -Real.sin (ns.t p - ns.t q)) := by
    intro p q; rw [← hdiff_t p q]
    obtain ⟨kp, hkp⟩ := ns.hphase p; obtain ⟨kq, hkq⟩ := ns.hphase q
    have hsub : T.θ p - T.θ q = ((ns.j p).val - (ns.j q).val : ℝ) * (Real.pi / 2) + (ns.u p - ns.u q) +
        ((kp - kq : ℤ) : ℝ) * (2 * Real.pi) := by rw [hkp, hkq]; push_cast; ring
    rw [hsub, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
    refine ⟨fun h => by rw [h]; simp,
      fun h => by rw [h]; exact (quarter_trig_aux (ns.j p) (ns.u p - ns.u q)).1,
      fun h => by rw [h]; exact (quarter_trig_aux (ns.j p) (ns.u p - ns.u q)).2.1,
      fun h => by rw [h]; exact (quarter_trig_aux (ns.j p) (ns.u p - ns.u q)).2.2⟩
  have hfin4_sum_shift : ∀ (r : Fin 4) (f : Fin 4 → ℝ), ∑ s : Fin 4, f s = f r + f (r + 1) + f (r + 2) + f (r + 3) := by
    intro r f
    have h4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
    rcases h4 r with rfl | rfl | rfl | rfl <;> rw [Fin.sum_univ_four] <;> simp only [Fin.reduceAdd] <;> ring
  -- Step 3: Key parameters and sums
  let Th : ℝ := (np.h : ℝ) + (np.alpha : ℝ)
  let D : ℝ := 2 * Th
  let ellMax : ℝ := max (-ell0) (-ell1)
  let Ac : ℝ := (k / a * ell0 + k / b * ell1) / 2
  let Bc : ℝ := (k / a * ell0 - k / b * ell1) / 2
  let Rrem : ℝ := (NearChecker.caseRrem np cp : ℝ)
  have hell0_eq : ell0 = -(1 + k ^ 2 / (2 * b ^ 2)) / a := by
    simp only [ell0, NearChecker.caseEll0, a, b, k]; push_cast; ring
  have hell1_eq : ell1 = -(1 + k ^ 2 / (2 * a ^ 2)) / b := by
    simp only [ell1, NearChecker.caseEll1, a, b, k]; push_cast; ring
  have hRrem_eq : Rrem = (2 * (np.M : ℝ) * ellMax ^ 2 + (2 / 3 : ℝ) * k - Ac + 16 * (np.M : ℝ) * |Bc|) * Th ^ 2 +
      (2 * k - 3 * Ac) * (np.Phi : ℝ) + (np.M : ℝ) * ellMax ^ 2 * D ^ 3 +
      D * ((56 / 45 : ℝ) * Th ^ 2 + (16 / 15 : ℝ) * (np.Phi : ℝ)) := by
    simp only [Rrem, NearChecker.caseRrem, ellMax, ell0, ell1, Ac, Bc, Th, D, a, b, k]
    simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_neg,
      Rat.cast_max, Rat.cast_abs, Rat.cast_ofNat, Rat.cast_one]
    ring
  let Sj : Fin 4 → ℝ := fun r => ∑ p ∈ Bg r, T.x p * (ns.t p) ^ 2
  let Tj : Fin 4 → ℝ := fun r => ∑ p ∈ Bg r, T.x p * ns.t p
  let Ssame : Fin 4 → ℝ := fun r => ∑ p ∈ Bg r, ∑ q ∈ Bg r, T.x p * T.x q * (ns.t p - ns.t q) ^ 2
  let AP : ℝ := ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.N p q * (ns.t p - ns.t q) ^ 2
  let O0 : ℝ := ∑ p ∈ Bg 0, ∑ q ∈ Bg 2, T.N p q
  let O1 : ℝ := ∑ p ∈ Bg 1, ∑ q ∈ Bg 3, T.N p q
  let Bnd : ℝ := 4 * ∑ p ∈ ns.B, ∑ e ∈ ns.E, T.N p e * gVir (ns.t p) * Real.sin (T.θ p - T.θ e)
  -- Helper: V = ∑_r Sj r, and ∑_r Tj r = 0!
  have hV_sum : ns.V = ∑ r : Fin 4, Sj r := by rw [ns.hV_def, hsum_B]
  have hT_sum : ∑ r : Fin 4, Tj r = 0 := by
    have := ns.ht_center; rw [hsum_B] at this; exact this
  -- Helper: Ssame r = 2 (X r * Sj r - Tj r ^ 2) ≤ 2 X r * Sj r
  have hSsame_le : ∀ r : Fin 4, Ssame r ≤ 2 * ns.X r * Sj r := fun r => by
    have hexp : Ssame r = 2 * ns.X r * Sj r - 2 * (Tj r) ^ 2 := by
      unfold Ssame Sj Tj; rw [ns.hX_def r]
      have h1 : ∀ p q : Fin m, T.x p * T.x q * (ns.t p - ns.t q) ^ 2 =
          (T.x p * (ns.t p) ^ 2) * T.x q + T.x p * (T.x q * (ns.t q) ^ 2) -
          2 * (T.x p * ns.t p) * (T.x q * ns.t q) := fun p q => by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have s1 : ∑ p ∈ Bg r, ∑ q ∈ Bg r, (T.x p * ns.t p ^ 2) * T.x q = (∑ p ∈ Bg r, T.x p * ns.t p ^ 2) * ∑ q ∈ Bg r, T.x q := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have s2 : ∑ p ∈ Bg r, ∑ q ∈ Bg r, T.x p * (T.x q * ns.t q ^ 2) = (∑ p ∈ Bg r, T.x p) * ∑ q ∈ Bg r, T.x q * ns.t q ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have s3 : ∑ p ∈ Bg r, ∑ q ∈ Bg r, 2 * (T.x p * ns.t p) * (T.x q * ns.t q) = 2 * (∑ p ∈ Bg r, T.x p * ns.t p) * ∑ q ∈ Bg r, T.x q * ns.t q := by
        calc ∑ p ∈ Bg r, ∑ q ∈ Bg r, 2 * (T.x p * ns.t p) * (T.x q * ns.t q)
            = ∑ p ∈ Bg r, (2 * (T.x p * ns.t p)) * ∑ q ∈ Bg r, T.x q * ns.t q :=
              Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum]
          _ = (∑ p ∈ Bg r, 2 * (T.x p * ns.t p)) * ∑ q ∈ Bg r, T.x q * ns.t q := by rw [← Finset.sum_mul]
          _ = 2 * (∑ p ∈ Bg r, T.x p * ns.t p) * ∑ q ∈ Bg r, T.x q * ns.t q := by rw [← Finset.mul_sum]
      rw [s1, s2, s3]; ring
    linarith [sq_nonneg (Tj r)]
  -- Step 4: Cubic virial identity: 4 ∑_{adj} N (g_p - g_q) cos v = 2 ∑_{same} N (g_p - g_q) sin v - 2 ∑_{opp} N (g_p - g_q) sin v + Bnd!
  have hvir : 4 * ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.N p q * (gVir (ns.t p) - gVir (ns.t q)) * Real.cos (ns.t p - ns.t q) =
      2 * ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg r, T.N p q * (gVir (ns.t p) - gVir (ns.t q)) * Real.sin (ns.t p - ns.t q) -
      2 * ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 2), T.N p q * (gVir (ns.t p) - gVir (ns.t q)) * Real.sin (ns.t p - ns.t q) +
      Bnd := by
    have h0 : 4 * ∑ p ∈ ns.B, T.x p * gVir (ns.t p) * T.torque p = 0 := by
      rw [Finset.sum_eq_zero fun p _ => by rw [ns.hLS.heq p, mul_zero], mul_zero]
    have htot : ∑ p ∈ ns.B, T.x p * gVir (ns.t p) * T.torque p =
        (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg r, T.N p q * gVir (ns.t p) * Real.sin (ns.t p - ns.t q)) +
        (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.N p q * gVir (ns.t p) * (-Real.cos (ns.t p - ns.t q))) +
        (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 2), T.N p q * gVir (ns.t p) * (-Real.sin (ns.t p - ns.t q))) +
        (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 3), T.N p q * gVir (ns.t p) * Real.cos (ns.t p - ns.t q)) +
        (∑ p ∈ ns.B, ∑ e ∈ ns.E, T.N p e * gVir (ns.t p) * Real.sin (T.θ p - T.θ e)) := by
      rw [hsum_B]
      have hrow : ∀ r : Fin 4, ∀ p ∈ Bg r, T.x p * gVir (ns.t p) * T.torque p =
          (∑ q ∈ Bg r, T.N p q * gVir (ns.t p) * Real.sin (ns.t p - ns.t q)) +
          (∑ q ∈ Bg (r + 1), T.N p q * gVir (ns.t p) * (-Real.cos (ns.t p - ns.t q))) +
          (∑ q ∈ Bg (r + 2), T.N p q * gVir (ns.t p) * (-Real.sin (ns.t p - ns.t q))) +
          (∑ q ∈ Bg (r + 3), T.N p q * gVir (ns.t p) * Real.cos (ns.t p - ns.t q)) +
          (∑ e ∈ ns.E, T.N p e * gVir (ns.t p) * Real.sin (T.θ p - T.θ e)) := by
        intro r p hp; have hjp : ns.j p = r := (Finset.mem_filter.mp hp).2
        unfold Macrostate.torque; rw [Finset.mul_sum]
        have huniv : (Finset.univ : Finset (Fin m)) = ns.B ∪ ns.E := by rw [ns.hE_def]; simp
        have hdBE : Disjoint ns.B ns.E := by rw [ns.hE_def]; exact disjoint_compl_right
        rw [huniv, Finset.sum_union hdBE, hsum_B]
        rw [hfin4_sum_shift r]
        refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) (congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_) ?_) ?_
        · refine Finset.sum_congr rfl fun q hq => ?_
          rw [((hdiff_trig p q).1 (by rw [hjp, (Finset.mem_filter.mp hq).2])).1]; unfold Macrostate.N; ring
        · refine Finset.sum_congr rfl fun q hq => ?_
          rw [((hdiff_trig p q).2.1 (by rw [hjp, (Finset.mem_filter.mp hq).2])).1]; unfold Macrostate.N; ring
        · refine Finset.sum_congr rfl fun q hq => ?_
          rw [((hdiff_trig p q).2.2.1 (by rw [hjp, (Finset.mem_filter.mp hq).2])).1]; unfold Macrostate.N; ring
        · refine Finset.sum_congr rfl fun q hq => ?_
          rw [((hdiff_trig p q).2.2.2 (by rw [hjp, (Finset.mem_filter.mp hq).2])).1]; unfold Macrostate.N; ring
        · refine Finset.sum_congr rfl fun e _ => by unfold Macrostate.N; ring
      have h1 : (∑ r : Fin 4, ∑ p ∈ Bg r, T.x p * gVir (ns.t p) * T.torque p) =
          ∑ r : Fin 4, ∑ p ∈ Bg r,
            ((∑ q ∈ Bg r, T.N p q * gVir (ns.t p) * Real.sin (ns.t p - ns.t q)) +
             (∑ q ∈ Bg (r + 1), T.N p q * gVir (ns.t p) * (-Real.cos (ns.t p - ns.t q))) +
             (∑ q ∈ Bg (r + 2), T.N p q * gVir (ns.t p) * (-Real.sin (ns.t p - ns.t q))) +
             (∑ q ∈ Bg (r + 3), T.N p q * gVir (ns.t p) * Real.cos (ns.t p - ns.t q)) +
             (∑ e ∈ ns.E, T.N p e * gVir (ns.t p) * Real.sin (T.θ p - T.θ e))) :=
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl (hrow r)
      rw [h1]; simp_rw [Finset.sum_add_distrib, ← hsum_B]
    -- Pair symmetric sums just as in NearBase:
    have hs1 : 2 * (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg r, T.N p q * gVir (ns.t p) * Real.sin (ns.t p - ns.t q)) =
        ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg r, T.N p q * (gVir (ns.t p) - gVir (ns.t q)) * Real.sin (ns.t p - ns.t q) := by
      have hsw : ∀ r : Fin 4, (∑ p ∈ Bg r, ∑ q ∈ Bg r, T.N p q * gVir (ns.t q) * Real.sin (ns.t p - ns.t q)) =
          -(∑ p ∈ Bg r, ∑ q ∈ Bg r, T.N p q * gVir (ns.t p) * Real.sin (ns.t p - ns.t q)) := fun r => by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun q _ => ?_
        rw [T.N_symm q p, show ns.t q - ns.t p = -(ns.t p - ns.t q) by ring, Real.sin_neg]; ring
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
      have hsp : (∑ p ∈ Bg r, ∑ q ∈ Bg r, T.N p q * (gVir (ns.t p) - gVir (ns.t q)) * Real.sin (ns.t p - ns.t q)) =
          (∑ p ∈ Bg r, ∑ q ∈ Bg r, T.N p q * gVir (ns.t p) * Real.sin (ns.t p - ns.t q)) -
          (∑ p ∈ Bg r, ∑ q ∈ Bg r, T.N p q * gVir (ns.t q) * Real.sin (ns.t p - ns.t q)) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun q _ => by ring
      rw [hsp, hsw r]; ring
    have hs2 : 2 * (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 2), T.N p q * gVir (ns.t p) * (-Real.sin (ns.t p - ns.t q))) =
        -(∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 2), T.N p q * (gVir (ns.t p) - gVir (ns.t q)) * Real.sin (ns.t p - ns.t q)) := by
      have hsw : (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 2), T.N p q * gVir (ns.t q) * Real.sin (ns.t p - ns.t q)) =
          -(∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 2), T.N p q * gVir (ns.t p) * Real.sin (ns.t p - ns.t q)) := by
        have h1 : ∀ r : Fin 4, (∑ p ∈ Bg r, ∑ q ∈ Bg (r + 2), T.N p q * gVir (ns.t q) * Real.sin (ns.t p - ns.t q)) =
            -(∑ p ∈ Bg (r + 2), ∑ q ∈ Bg (r + 2 + 2), T.N p q * gVir (ns.t p) * Real.sin (ns.t p - ns.t q)) := fun r => by
          have hr : r + 2 + 2 = r := by fin_cases r <;> decide
          rw [hr, Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun q _ => ?_
          rw [T.N_symm q p, show ns.t q - ns.t p = -(ns.t p - ns.t q) by ring, Real.sin_neg]; ring
        simp_rw [h1, Finset.sum_neg_distrib]; congr 1
        rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp only [Fin.reduceAdd]; ring
      have hsp : (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 2), T.N p q * (gVir (ns.t p) - gVir (ns.t q)) * Real.sin (ns.t p - ns.t q)) =
          (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 2), T.N p q * gVir (ns.t p) * Real.sin (ns.t p - ns.t q)) -
          (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 2), T.N p q * gVir (ns.t q) * Real.sin (ns.t p - ns.t q)) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun q _ => by ring
      have hneg : (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 2), T.N p q * gVir (ns.t p) * (-Real.sin (ns.t p - ns.t q))) =
          -(∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 2), T.N p q * gVir (ns.t p) * Real.sin (ns.t p - ns.t q)) := by
        simp_rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ =>
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [hneg, hsp, hsw]; ring
    have hs3 : (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.N p q * gVir (ns.t p) * (-Real.cos (ns.t p - ns.t q))) +
        (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 3), T.N p q * gVir (ns.t p) * Real.cos (ns.t p - ns.t q)) =
        -(∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.N p q * (gVir (ns.t p) - gVir (ns.t q)) * Real.cos (ns.t p - ns.t q)) := by
      have hsw : (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 3), T.N p q * gVir (ns.t p) * Real.cos (ns.t p - ns.t q)) =
          ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.N p q * gVir (ns.t q) * Real.cos (ns.t p - ns.t q) := by
        have h1 : ∀ r : Fin 4, (∑ p ∈ Bg r, ∑ q ∈ Bg (r + 3), T.N p q * gVir (ns.t p) * Real.cos (ns.t p - ns.t q)) =
            ∑ p ∈ Bg (r + 3), ∑ q ∈ Bg (r + 3 + 1), T.N p q * gVir (ns.t q) * Real.cos (ns.t p - ns.t q) := fun r => by
          have hr : r + 3 + 1 = r := by fin_cases r <;> decide
          rw [hr, Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          rw [T.N_symm q p, ← Real.cos_neg (ns.t p - ns.t q), show -(ns.t p - ns.t q) = ns.t q - ns.t p by ring]
        simp_rw [h1]; rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp only [Fin.reduceAdd]; ring
      rw [hsw, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    linarith [show Bnd = 4 * ∑ p ∈ ns.B, ∑ e ∈ ns.E, T.N p e * gVir (ns.t p) * Real.sin (T.θ p - T.θ e) from rfl]
  -- Step 5: Split Q_BB into same-group + 2 * adjacent + opposite-group and bound every term!
  have hQBB_eq : ∑ p ∈ ns.B, ∑ q ∈ ns.B, T.N p q * Real.cos (T.θ p - T.θ q) * ‖fB p - fB q‖ ^ 2 =
      (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg r, T.N p q * Real.cos (ns.t p - ns.t q) * ‖fB p - fB q‖ ^ 2) +
      (2 * ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.N p q * Real.sin (ns.t p - ns.t q) * ‖fB p - fB q‖ ^ 2) +
      (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 2), T.N p q * (-Real.cos (ns.t p - ns.t q)) * ‖fB p - fB q‖ ^ 2) := by
    rw [hsum_B]
    have hinner : ∀ r : Fin 4, ∀ p ∈ Bg r, ∑ q ∈ ns.B, T.N p q * Real.cos (T.θ p - T.θ q) * ‖fB p - fB q‖ ^ 2 =
        (∑ q ∈ Bg r, T.N p q * Real.cos (ns.t p - ns.t q) * ‖fB p - fB q‖ ^ 2) +
        (∑ q ∈ Bg (r + 1), T.N p q * Real.sin (ns.t p - ns.t q) * ‖fB p - fB q‖ ^ 2) +
        (∑ q ∈ Bg (r + 2), T.N p q * (-Real.cos (ns.t p - ns.t q)) * ‖fB p - fB q‖ ^ 2) +
        (∑ q ∈ Bg (r + 3), T.N p q * (-Real.sin (ns.t p - ns.t q)) * ‖fB p - fB q‖ ^ 2) := by
      intro r p hp; have hjp : ns.j p = r := (Finset.mem_filter.mp hp).2
      rw [hsum_B, hfin4_sum_shift r]
      refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_) ?_
      · refine Finset.sum_congr rfl fun q hq => ?_
        rw [((hdiff_trig p q).1 (by rw [hjp, (Finset.mem_filter.mp hq).2])).2]
      · refine Finset.sum_congr rfl fun q hq => ?_
        rw [((hdiff_trig p q).2.1 (by rw [hjp, (Finset.mem_filter.mp hq).2])).2]
      · refine Finset.sum_congr rfl fun q hq => ?_
        rw [((hdiff_trig p q).2.2.1 (by rw [hjp, (Finset.mem_filter.mp hq).2])).2]
      · refine Finset.sum_congr rfl fun q hq => ?_
        rw [((hdiff_trig p q).2.2.2 (by rw [hjp, (Finset.mem_filter.mp hq).2])).2]
    have h1 : (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ ns.B, T.N p q * Real.cos (T.θ p - T.θ q) * ‖fB p - fB q‖ ^ 2) =
        ∑ r : Fin 4, ∑ p ∈ Bg r,
          ((∑ q ∈ Bg r, T.N p q * Real.cos (ns.t p - ns.t q) * ‖fB p - fB q‖ ^ 2) +
           (∑ q ∈ Bg (r + 1), T.N p q * Real.sin (ns.t p - ns.t q) * ‖fB p - fB q‖ ^ 2) +
           (∑ q ∈ Bg (r + 2), T.N p q * (-Real.cos (ns.t p - ns.t q)) * ‖fB p - fB q‖ ^ 2) +
           (∑ q ∈ Bg (r + 3), T.N p q * (-Real.sin (ns.t p - ns.t q)) * ‖fB p - fB q‖ ^ 2)) :=
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl (hinner r)
    rw [h1]; simp_rw [Finset.sum_add_distrib]
    have hadj3 : (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 3), T.N p q * (-Real.sin (ns.t p - ns.t q)) * ‖fB p - fB q‖ ^ 2) =
        ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.N p q * Real.sin (ns.t p - ns.t q) * ‖fB p - fB q‖ ^ 2 := by
      have hsw : ∀ r : Fin 4, (∑ p ∈ Bg r, ∑ q ∈ Bg (r + 3), T.N p q * (-Real.sin (ns.t p - ns.t q)) * ‖fB p - fB q‖ ^ 2) =
          ∑ p ∈ Bg (r + 3), ∑ q ∈ Bg (r + 3 + 1), T.N p q * Real.sin (ns.t p - ns.t q) * ‖fB p - fB q‖ ^ 2 := fun r => by
        have hr : r + 3 + 1 = r := by fin_cases r <;> decide
        rw [hr, Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [T.N_symm q p, norm_sub_rev (fB q) (fB p), ← Real.sin_neg (ns.t q - ns.t p),
            show -(ns.t q - ns.t p) = ns.t p - ns.t q by ring]
      simp_rw [hsw]; rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp only [Fin.reduceAdd]; ring
    linarith
  -- Step 6: Bound Same, Opposite, Adjacent, and Coupled Young!
  -- First, note D < 1 (from 2*Th^2 < 1 => Th < 1/√2 => D = 2*Th < √2 < π) and |t_p - t_q| ≤ D ≤ π!
  have hTh_pos : 0 < Th := by linarith [hSc.hh_pos, hSc.halpha_nn]
  have hD_le_pi : D ≤ Real.pi := by
    have hTh_lt1 : Th < 1 := by nlinarith [hSc.h2Th2]
    linarith [Real.pi_gt_three]
  -- 6a. Same-group bound: ≤ (k/b)^2 (Ssame 0 + Ssame 2) + (k/a)^2 (Ssame 1 + Ssame 3) + 2 M ellMax^2 Th^2 V
  have hSame_le : ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg r, T.N p q * Real.cos (ns.t p - ns.t q) * ‖fB p - fB q‖ ^ 2 ≤
      (k / b) ^ 2 * (Ssame 0 + Ssame 2) + (k / a) ^ 2 * (Ssame 1 + Ssame 3) + 2 * (np.M : ℝ) * ellMax ^ 2 * Th ^ 2 * ns.V := by
    have hgrp : ∀ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg r, T.N p q * Real.cos (ns.t p - ns.t q) * ‖fB p - fB q‖ ^ 2 ≤
        (if r = 0 ∨ r = 2 then (k / b) ^ 2 else (k / a) ^ 2) * Ssame r +
        2 * (np.M : ℝ) * ellMax ^ 2 * Th ^ 2 * Sj r := by
      intro r
      have h1 : ∑ p ∈ Bg r, ∑ q ∈ Bg r, T.N p q * Real.cos (ns.t p - ns.t q) * ‖fB p - fB q‖ ^ 2 ≤
          ∑ p ∈ Bg r, ∑ q ∈ Bg r, T.x p * T.x q *
            ((if r = 0 ∨ r = 2 then (k / b) ^ 2 else (k / a) ^ 2) * (ns.t p - ns.t q) ^ 2 +
             ellMax ^ 2 * ((ns.t p) ^ 2 - (ns.t q) ^ 2) ^ 2) := by
        refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
        have hjp : ns.j p = r := (Finset.mem_filter.mp hp).2
        have hjq : ns.j q = r := (Finset.mem_filter.mp hq).2
        have hnorm : ‖fB p - fB q‖ ^ 2 ≤
            (if r = 0 ∨ r = 2 then (k / b) ^ 2 else (k / a) ^ 2) * (ns.t p - ns.t q) ^ 2 +
            ellMax ^ 2 * ((ns.t p) ^ 2 - (ns.t q) ^ 2) ^ 2 := by
          simp only [fB, hjp, hjq]
          fin_cases r
          · rw [if_pos (by decide)]; simp only [fMain, norm_sq_same_even]
            have hle : ell0 ^ 2 ≤ ellMax ^ 2 := by
              have h1' : -ell0 ≤ ellMax := le_max_left _ _
              nlinarith only [hC.hell0_neg, h1']
            nlinarith only [hle, sq_nonneg ((ns.t p) ^ 2 - (ns.t q) ^ 2)]
          · rw [if_neg (by decide)]; simp only [fMain, norm_sq_same_odd]
            have hle : ell1 ^ 2 ≤ ellMax ^ 2 := by
              have h1' : -ell1 ≤ ellMax := le_max_right _ _
              nlinarith only [hC.hell1_neg, h1']
            nlinarith only [hle, sq_nonneg ((ns.t p) ^ 2 - (ns.t q) ^ 2)]
          · rw [if_pos (by decide)]; simp only [fMain]
            rw [show -(F0 a b k ell0 (ns.t p)) - -(F0 a b k ell0 (ns.t q)) = -(F0 a b k ell0 (ns.t p) - F0 a b k ell0 (ns.t q)) by ring,
                norm_neg, norm_sq_same_even]
            have hle : ell0 ^ 2 ≤ ellMax ^ 2 := by
              have h1' : -ell0 ≤ ellMax := le_max_left _ _
              nlinarith only [hC.hell0_neg, h1']
            nlinarith only [hle, sq_nonneg ((ns.t p) ^ 2 - (ns.t q) ^ 2)]
          · rw [if_neg (by decide)]; simp only [fMain]
            rw [show -(Complex.I * F1 a b k ell1 (ns.t p)) - -(Complex.I * F1 a b k ell1 (ns.t q)) =
                -(Complex.I * F1 a b k ell1 (ns.t p) - Complex.I * F1 a b k ell1 (ns.t q)) by ring,
                norm_neg, norm_sq_same_odd]
            have hle : ell1 ^ 2 ≤ ellMax ^ 2 := by
              have h1' : -ell1 ≤ ellMax := le_max_right _ _
              nlinarith only [hC.hell1_neg, h1']
            nlinarith only [hle, sq_nonneg ((ns.t p) ^ 2 - (ns.t q) ^ 2)]
        have hN1 := T.N_nonneg p q; have hN2 := T.N_le_mul p q
        have hcos := Real.cos_le_one (ns.t p - ns.t q)
        have hnorm_nn : 0 ≤ ‖fB p - fB q‖ ^ 2 := sq_nonneg _
        have h2 : T.N p q * Real.cos (ns.t p - ns.t q) * ‖fB p - fB q‖ ^ 2 ≤ T.x p * T.x q * ‖fB p - fB q‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith only [hN1, hN2, hcos]) hnorm_nn
        have h3 : T.x p * T.x q * ‖fB p - fB q‖ ^ 2 ≤ T.x p * T.x q * _ :=
          mul_le_mul_of_nonneg_left hnorm (mul_nonneg (T.hx_nonneg p) (T.hx_nonneg q))
        exact le_trans h2 h3
      have h2 : ∑ p ∈ Bg r, ∑ q ∈ Bg r, T.x p * T.x q * ((ns.t p) ^ 2 - (ns.t q) ^ 2) ^ 2 ≤
          2 * (np.M : ℝ) * Th ^ 2 * Sj r := by
        have hexp : ∑ p ∈ Bg r, ∑ q ∈ Bg r, T.x p * T.x q * ((ns.t p) ^ 2 - (ns.t q) ^ 2) ^ 2 =
            2 * ns.X r * (∑ p ∈ Bg r, T.x p * (ns.t p) ^ 4) - 2 * (Sj r) ^ 2 := by
          unfold Sj; rw [ns.hX_def r]
          have hpt : ∀ p q : Fin m, T.x p * T.x q * ((ns.t p) ^ 2 - (ns.t q) ^ 2) ^ 2 =
              (T.x p * (ns.t p) ^ 4) * T.x q + T.x p * (T.x q * (ns.t q) ^ 4) -
              2 * (T.x p * (ns.t p) ^ 2) * (T.x q * (ns.t q) ^ 2) := fun p q => by ring
          simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          have s1 : ∑ p ∈ Bg r, ∑ q ∈ Bg r, (T.x p * ns.t p ^ 4) * T.x q = (∑ p ∈ Bg r, T.x p * ns.t p ^ 4) * ∑ q ∈ Bg r, T.x q := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          have s2 : ∑ p ∈ Bg r, ∑ q ∈ Bg r, T.x p * (T.x q * ns.t q ^ 4) = (∑ p ∈ Bg r, T.x p) * ∑ q ∈ Bg r, T.x q * ns.t q ^ 4 := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          have s3 : ∑ p ∈ Bg r, ∑ q ∈ Bg r, 2 * (T.x p * ns.t p ^ 2) * (T.x q * ns.t q ^ 2) = 2 * (∑ p ∈ Bg r, T.x p * ns.t p ^ 2) * ∑ q ∈ Bg r, T.x q * ns.t q ^ 2 := by
            calc ∑ p ∈ Bg r, ∑ q ∈ Bg r, 2 * (T.x p * ns.t p ^ 2) * (T.x q * ns.t q ^ 2)
                = ∑ p ∈ Bg r, (2 * (T.x p * ns.t p ^ 2)) * ∑ q ∈ Bg r, T.x q * ns.t q ^ 2 :=
                  Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum]
              _ = (∑ p ∈ Bg r, 2 * (T.x p * ns.t p ^ 2)) * ∑ q ∈ Bg r, T.x q * ns.t q ^ 2 := by rw [← Finset.sum_mul]
              _ = 2 * (∑ p ∈ Bg r, T.x p * ns.t p ^ 2) * ∑ q ∈ Bg r, T.x q * ns.t q ^ 2 := by rw [← Finset.mul_sum]
          rw [s1, s2, s3]; ring
        have hm4 : ∑ p ∈ Bg r, T.x p * (ns.t p) ^ 4 ≤ Th ^ 2 * Sj r := by
          unfold Sj; rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun p hp => ?_
          have htb := ns.ht_bound p (Finset.mem_filter.mp hp).1
          have hsq : (ns.t p) ^ 2 ≤ Th ^ 2 := by rw [← sq_abs (ns.t p)]; nlinarith only [htb, abs_nonneg (ns.t p)]
          have hx := T.hx_nonneg p
          calc T.x p * (ns.t p) ^ 4 = (T.x p * (ns.t p) ^ 2) * (ns.t p) ^ 2 := by ring
            _ ≤ (T.x p * (ns.t p) ^ 2) * Th ^ 2 := mul_le_mul_of_nonneg_left hsq (mul_nonneg hx (sq_nonneg _))
            _ = Th ^ 2 * (T.x p * (ns.t p) ^ 2) := by ring
        have hXr_nn : 0 ≤ ns.X r := by rw [ns.hX_def r]; exact Finset.sum_nonneg fun p _ => T.hx_nonneg p
        have hXr_M := ns.hX_hi r
        have hSj_nn : 0 ≤ Sj r := Finset.sum_nonneg fun p _ => mul_nonneg (T.hx_nonneg p) (sq_nonneg _)
        have hM4_nn : 0 ≤ ∑ p ∈ Bg r, T.x p * (ns.t p) ^ 4 := Finset.sum_nonneg fun p _ => mul_nonneg (T.hx_nonneg p) (by positivity)
        have hM_nn : 0 ≤ (np.M : ℝ) := le_trans hXr_nn hXr_M
        have hprod : ns.X r * (∑ p ∈ Bg r, T.x p * (ns.t p) ^ 4) ≤ (np.M : ℝ) * (Th ^ 2 * Sj r) :=
          mul_le_mul hXr_M hm4 hM4_nn hM_nn
        rw [hexp]; linarith only [sq_nonneg (Sj r), hprod]
      calc ∑ p ∈ Bg r, ∑ q ∈ Bg r, T.N p q * Real.cos (ns.t p - ns.t q) * ‖fB p - fB q‖ ^ 2
          ≤ (if r = 0 ∨ r = 2 then (k / b) ^ 2 else (k / a) ^ 2) * Ssame r +
            ellMax ^ 2 * ∑ p ∈ Bg r, ∑ q ∈ Bg r, T.x p * T.x q * ((ns.t p) ^ 2 - (ns.t q) ^ 2) ^ 2 := by
              refine le_trans h1 (le_of_eq ?_)
              unfold Ssame; simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1 <;> (refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring)
        _ ≤ _ := by nlinarith only [h2, sq_nonneg ellMax]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) fun r _ => hgrp r
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hV_sum] at hsum
    simp_rw [Fin.sum_univ_four] at hsum ⊢
    simp only [true_or, or_true, Fin.reduceEq, or_self, ↓reduceIte] at hsum
    linarith only [hsum]
  -- 6b. Opposite-group bound: ≤ -[4 a^2 - (2 a^2 - 2 a ell0) D^2] * (2 O0) - [4 b^2 - (2 b^2 - 2 b ell1) D^2] * (2 O1)!
  have hOpp_le : ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 2), T.N p q * (-Real.cos (ns.t p - ns.t q)) * ‖fB p - fB q‖ ^ 2 ≤
      -(4 * a ^ 2 - (2 * a ^ 2 - 2 * a * ell0) * D ^ 2) * (2 * O0) -
      (4 * b ^ 2 - (2 * b ^ 2 - 2 * b * ell1) * D ^ 2) * (2 * O1) := by
    have hpt_even : ∀ r : Fin 4, (r = 0 ∨ r = 2) →
        ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 2), T.N p q * (-Real.cos (ns.t p - ns.t q)) * ‖fB p - fB q‖ ^ 2 ≤
        -(4 * a ^ 2 - (2 * a ^ 2 - 2 * a * ell0) * D ^ 2) * ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 2), T.N p q := by
      intro r hr
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q hq => ?_
      have htp := ns.ht_bound p (Finset.mem_filter.mp hp).1
      have htq := ns.ht_bound q (Finset.mem_filter.mp hq).1
      have hnorm : 4 * a ^ 2 + 2 * a * ell0 * D ^ 2 ≤ ‖fB p - fB q‖ ^ 2 := by
        have hjp : ns.j p = r := (Finset.mem_filter.mp hp).2
        have hjq : ns.j q = r + 2 := (Finset.mem_filter.mp hq).2
        simp only [fB, hjp, hjq]
        rcases hr with rfl | rfl
        · simp only [fMain, Fin.reduceAdd, sub_neg_eq_add]
          exact norm_sq_opp_even_ge hC.ha_pos hC.hell0_neg (by linarith) (by linarith)
        · simp only [fMain, Fin.reduceAdd]
          rw [show -(F0 a b k ell0 (ns.t p)) - F0 a b k ell0 (ns.t q) = -(F0 a b k ell0 (ns.t p) + F0 a b k ell0 (ns.t q)) by ring, norm_neg]
          exact norm_sq_opp_even_ge hC.ha_pos hC.hell0_neg (by linarith) (by linarith)
      have hcos : 1 - D ^ 2 / 2 ≤ Real.cos (ns.t p - ns.t q) := by
        have h1 := TrigBounds.cos_ge_one_sub_half_sq (ns.t p - ns.t q)
        have h2 : (ns.t p - ns.t q) ^ 2 ≤ D ^ 2 := by
          rw [← sq_abs (ns.t p - ns.t q)]
          have : |ns.t p - ns.t q| ≤ D := by linarith [abs_sub (ns.t p) (ns.t q)]
          nlinarith [abs_nonneg (ns.t p - ns.t q)]
        linarith
      have hprod : 4 * a ^ 2 - (2 * a ^ 2 - 2 * a * ell0) * D ^ 2 ≤ Real.cos (ns.t p - ns.t q) * ‖fB p - fB q‖ ^ 2 := by
        have h1 : (1 - D ^ 2 / 2) * (4 * a ^ 2 + 2 * a * ell0 * D ^ 2) ≤ Real.cos (ns.t p - ns.t q) * ‖fB p - fB q‖ ^ 2 :=
          mul_le_mul hcos hnorm (le_of_lt hC.hopp_pos0) (le_trans (le_of_lt hC.h1_D2) hcos)
        have h2 : 0 ≤ -a * ell0 * D ^ 4 := by
          have : 0 ≤ -a * ell0 := by nlinarith [hC.ha_pos, hC.hell0_neg]
          exact mul_nonneg this (by positivity)
        linarith
      have hN := T.N_nonneg p q
      nlinarith
    have hpt_odd : ∀ r : Fin 4, (r = 1 ∨ r = 3) →
        ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 2), T.N p q * (-Real.cos (ns.t p - ns.t q)) * ‖fB p - fB q‖ ^ 2 ≤
        -(4 * b ^ 2 - (2 * b ^ 2 - 2 * b * ell1) * D ^ 2) * ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 2), T.N p q := by
      intro r hr
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q hq => ?_
      have htp := ns.ht_bound p (Finset.mem_filter.mp hp).1
      have htq := ns.ht_bound q (Finset.mem_filter.mp hq).1
      have hnorm : 4 * b ^ 2 + 2 * b * ell1 * D ^ 2 ≤ ‖fB p - fB q‖ ^ 2 := by
        have hjp : ns.j p = r := (Finset.mem_filter.mp hp).2
        have hjq : ns.j q = r + 2 := (Finset.mem_filter.mp hq).2
        simp only [fB, hjp, hjq]
        rcases hr with rfl | rfl
        · simp only [fMain, Fin.reduceAdd, sub_neg_eq_add]
          exact norm_sq_opp_odd_ge hC.hb_pos hC.hell1_neg (by linarith) (by linarith)
        · simp only [fMain, Fin.reduceAdd]
          rw [show -(Complex.I * F1 a b k ell1 (ns.t p)) - Complex.I * F1 a b k ell1 (ns.t q) =
              -(Complex.I * F1 a b k ell1 (ns.t p) + Complex.I * F1 a b k ell1 (ns.t q)) by ring, norm_neg]
          exact norm_sq_opp_odd_ge hC.hb_pos hC.hell1_neg (by linarith) (by linarith)
      have hcos : 1 - D ^ 2 / 2 ≤ Real.cos (ns.t p - ns.t q) := by
        have h1 := TrigBounds.cos_ge_one_sub_half_sq (ns.t p - ns.t q)
        have h2 : (ns.t p - ns.t q) ^ 2 ≤ D ^ 2 := by
          rw [← sq_abs (ns.t p - ns.t q)]
          have : |ns.t p - ns.t q| ≤ D := by linarith [abs_sub (ns.t p) (ns.t q)]
          nlinarith [abs_nonneg (ns.t p - ns.t q)]
        linarith
      have hprod : 4 * b ^ 2 - (2 * b ^ 2 - 2 * b * ell1) * D ^ 2 ≤ Real.cos (ns.t p - ns.t q) * ‖fB p - fB q‖ ^ 2 := by
        have h1 : (1 - D ^ 2 / 2) * (4 * b ^ 2 + 2 * b * ell1 * D ^ 2) ≤ Real.cos (ns.t p - ns.t q) * ‖fB p - fB q‖ ^ 2 :=
          mul_le_mul hcos hnorm (le_of_lt hC.hopp_pos1) (le_trans (le_of_lt hC.h1_D2) hcos)
        have h2 : 0 ≤ -b * ell1 * D ^ 4 := by
          have : 0 ≤ -b * ell1 := by nlinarith [hC.hb_pos, hC.hell1_neg]
          exact mul_nonneg this (by positivity)
        linarith
      have hN := T.N_nonneg p q
      nlinarith
    have h20 : ∑ p ∈ Bg 2, ∑ q ∈ Bg (2 + 2), T.N p q = O0 := by
      rw [show (2 + 2 : Fin 4) = 0 by decide, Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => T.N_symm q p
    have h31 : ∑ p ∈ Bg 3, ∑ q ∈ Bg (3 + 2), T.N p q = O1 := by
      rw [show (3 + 2 : Fin 4) = 1 by decide, Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => T.N_symm q p
    rw [Fin.sum_univ_four]
    have e0 := hpt_even 0 (Or.inl rfl); have e2 := hpt_even 2 (Or.inr rfl)
    have o1 := hpt_odd 1 (Or.inl rfl); have o3 := hpt_odd 3 (Or.inr rfl)
    rw [h20] at e2; rw [h31] at o3
    simp only [Fin.reduceAdd] at e0 o1 e2 o3 ⊢
    dsimp only [O0, O1] at e2 o3 ⊢
    linarith
  -- 6c. Adjacent-group bound using cubic virial cancellation + R_rem!
  have hAdj_le : 2 * ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.N p q * Real.sin (ns.t p - ns.t q) * ‖fB p - fB q‖ ^ 2 ≤
      2 * (Ssame 0 + Ssame 1 + Ssame 2 + Ssame 3) - 4 * k * AP + Bnd +
      (Rrem - 2 * (np.M : ℝ) * ellMax ^ 2 * Th ^ 2) * ns.V := by
    -- Unordered fourth-moment bounds on adjacent pairs: U4 ≤ (Th^2 + 3 Φ) V, etc.
    have hcent_m := centered_fourth_moments T ns.B ns.t ns.ht_center
    have hmassB_le : ∑ p ∈ ns.B, T.x p ≤ 1 := by
      have : (∑ p ∈ ns.B, T.x p) + ns.b = 1 := by
        rw [ns.hb_def, ns.hE_def, Finset.sum_add_sum_compl, T.hx_sum]
      linarith
    have hM4_le : ∑ p ∈ ns.B, T.x p * (ns.t p) ^ 4 ≤ Th ^ 2 * ns.V := by
      rw [ns.hV_def, Finset.mul_sum]; refine Finset.sum_le_sum fun p hp => ?_
      have htb := ns.ht_bound p hp
      have hsq : (ns.t p) ^ 2 ≤ Th ^ 2 := by rw [← sq_abs (ns.t p)]; nlinarith [abs_nonneg (ns.t p)]
      calc T.x p * (ns.t p) ^ 4 = (T.x p * (ns.t p) ^ 2) * (ns.t p) ^ 2 := by ring
        _ ≤ (T.x p * (ns.t p) ^ 2) * Th ^ 2 := mul_le_mul_of_nonneg_left hsq (mul_nonneg (T.hx_nonneg p) (sq_nonneg _))
        _ = Th ^ 2 * (T.x p * (ns.t p) ^ 2) := by ring
    have hV_nn : 0 ≤ ns.V := by rw [ns.hV_def]; exact Finset.sum_nonneg fun p _ => mul_nonneg (T.hx_nonneg p) (sq_nonneg _)
    -- Helper: ∑_{adj} x_p x_q f(t_p, t_q) ≤ (1/2) ∑_{B×B} x_p x_q f(t_p, t_q) for symmetric nonneg f!
    have hadj_half : ∀ g : ℝ → ℝ → ℝ, (∀ x y, 0 ≤ g x y) → (∀ x y, g x y = g y x) →
        ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.N p q * g (ns.t p) (ns.t q) ≤
        (1 / 2 : ℝ) * ∑ p ∈ ns.B, ∑ q ∈ ns.B, T.x p * T.x q * g (ns.t p) (ns.t q) := by
      intro g hg_nn hg_sym
      have h1 : ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.N p q * g (ns.t p) (ns.t q) ≤
          ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.x p * T.x q * g (ns.t p) (ns.t q) :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
          mul_le_mul_of_nonneg_right (T.N_le_mul p q) (hg_nn _ _)
      have hsw : ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.x p * T.x q * g (ns.t p) (ns.t q) =
          ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 3), T.x p * T.x q * g (ns.t p) (ns.t q) := by
        have h2 : ∀ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.x p * T.x q * g (ns.t p) (ns.t q) =
            ∑ p ∈ Bg (r + 1), ∑ q ∈ Bg (r + 1 + 3), T.x p * T.x q * g (ns.t p) (ns.t q) := fun r => by
          have hr : r + 1 + 3 = r := by fin_cases r <;> decide
          rw [hr, Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hg_sym]; ring
        simp_rw [h2]; rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp only [Fin.reduceAdd]; ring
      have h2le : 2 * ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.x p * T.x q * g (ns.t p) (ns.t q) ≤
          ∑ p ∈ ns.B, ∑ q ∈ ns.B, T.x p * T.x q * g (ns.t p) (ns.t q) := by
        have hcomb : 2 * ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.x p * T.x q * g (ns.t p) (ns.t q) =
            ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1) ∪ Bg (r + 3), T.x p * T.x q * g (ns.t p) (ns.t q) := by
          have hd : ∀ r : Fin 4, Disjoint (Bg (r + 1)) (Bg (r + 3)) := fun r => hB_disj _ _ (by fin_cases r <;> decide)
          simp_rw [Finset.sum_union (hd _), Finset.sum_add_distrib]; linarith
        rw [hcomb, hsum_B]
        refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun p _ => ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          fun q _ _ => mul_nonneg (mul_nonneg (T.hx_nonneg p) (T.hx_nonneg q)) (hg_nn _ _)
      linarith
    let U4 : ℝ := ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.N p q * (ns.t p - ns.t q) ^ 4
    have hU4_le : U4 ≤ (Th ^ 2 + 3 * (np.Phi : ℝ)) * ns.V := by
      have h1 := hadj_half (fun x y => (x - y) ^ 4) (fun x y => by positivity) (fun x y => by ring)
      have h2 := hcent_m.1
      rw [← ns.hV_def] at h2
      have hmass_nn : 0 ≤ ∑ p ∈ ns.B, T.x p := Finset.sum_nonneg fun p _ => T.hx_nonneg p
      have hM4_nn : 0 ≤ ∑ p ∈ ns.B, T.x p * (ns.t p) ^ 4 := Finset.sum_nonneg fun p _ => mul_nonneg (T.hx_nonneg p) (by positivity)
      have hp1 : (∑ p ∈ ns.B, T.x p) * (∑ p ∈ ns.B, T.x p * (ns.t p) ^ 4) ≤ 1 * (Th ^ 2 * ns.V) :=
        mul_le_mul hmassB_le hM4_le hM4_nn zero_le_one
      have hp2 : ns.V ^ 2 ≤ (np.Phi : ℝ) * ns.V := by nlinarith only [ns.hV_le, hV_nn]
      dsimp only [U4]
      linarith only [h1, h2, hp1, hp2]
    let UC : ℝ := ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.N p q * ((ns.t p) ^ 2 + ns.t p * ns.t q + (ns.t q) ^ 2) * (ns.t p - ns.t q) ^ 2
    have hUC_le : UC ≤ Th ^ 2 * ns.V := by
      have h1 := hadj_half (fun x y => (x ^ 2 + x * y + y ^ 2) * (x - y) ^ 2)
        (fun x y => mul_nonneg (by nlinarith only [sq_nonneg (x + y / 2), sq_nonneg y]) (sq_nonneg _))
        (fun x y => by ring)
      have h2 := hcent_m.2
      have hM4_nn : 0 ≤ ∑ p ∈ ns.B, T.x p * (ns.t p) ^ 4 := Finset.sum_nonneg fun p _ => mul_nonneg (T.hx_nonneg p) (by positivity)
      have hp1 : (∑ p ∈ ns.B, T.x p) * (∑ p ∈ ns.B, T.x p * (ns.t p) ^ 4) ≤ 1 * (Th ^ 2 * ns.V) :=
        mul_le_mul hmassB_le hM4_le hM4_nn zero_le_one
      have hUC_eq : UC = ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.N p q * (((ns.t p) ^ 2 + ns.t p * ns.t q + (ns.t q) ^ 2) * (ns.t p - ns.t q) ^ 2) := by
        unfold UC; refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      have h2' : ∑ p ∈ ns.B, ∑ q ∈ ns.B, T.x p * T.x q * (((ns.t p) ^ 2 + ns.t p * ns.t q + (ns.t q) ^ 2) * (ns.t p - ns.t q) ^ 2) =
          (2 * ∑ a ∈ ns.B, T.x a) * ∑ a ∈ ns.B, T.x a * ns.t a ^ 4 := by
        rw [← h2]; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [hUC_eq]; linarith only [h1, h2', hp1]
    -- Bound each adjacent pair using standalone `adj_pair_bound`!
    have hpair_le : ∀ r : Fin 4, ∀ p ∈ Bg r, ∀ q ∈ Bg (r + 1),
        2 * T.N p q * Real.sin (ns.t p - ns.t q) * ‖fB p - fB q‖ ^ 2 ≤
        4 * T.N p q * (gVir (ns.t p) - gVir (ns.t q)) * Real.cos (ns.t p - ns.t q) -
        4 * k * T.N p q * (ns.t p - ns.t q) ^ 2 +
        ((2 / 3 : ℝ) * k - Ac) * T.N p q * (ns.t p - ns.t q) ^ 4 +
        D * ((16 / 45 : ℝ) * T.N p q * (ns.t p - ns.t q) ^ 4 +
             (8 / 9 : ℝ) * T.N p q * ((ns.t p) ^ 2 + ns.t p * ns.t q + (ns.t q) ^ 2) * (ns.t p - ns.t q) ^ 2) +
        2 * ellMax ^ 2 * D * T.x p * T.x q * ((ns.t p) ^ 4 + (ns.t q) ^ 4) +
        8 * |Bc| * Th ^ 2 * T.x p * T.x q * ((ns.t p) ^ 2 + (ns.t q) ^ 2) := by
      intro r p hp q hq
      have hjp : ns.j p = r := (Finset.mem_filter.mp hp).2
      have hjq : ns.j q = r + 1 := (Finset.mem_filter.mp hq).2
      have h := adj_pair_bound (a := a) (b := b) (k := k) (ell0 := ell0) (ell1 := ell1)
        (Th := Th) (D := D) (ellMax := ellMax) (Ac := Ac) (Bc := Bc)
        hC.ha_pos hC.hb_pos hSc.hk_pos hC.hpyth hell0_eq hell1_eq
        hC.hell0_neg hC.hell1_neg rfl rfl hC.hAc_neg rfl rfl hTh_pos hD_le_pi r
        (ns.ht_bound p (Finset.mem_filter.mp hp).1) (ns.ht_bound q (Finset.mem_filter.mp hq).1)
        (T.N_nonneg p q) (T.N_le_mul p q)
      have hlhs : fB p - fB q = fMain a b k ell0 ell1 r (ns.t p) - fMain a b k ell0 ell1 (r + 1) (ns.t q) := by
        simp only [fB, hjp, hjq]
      rw [hlhs]
      have hrhs : 2 * ellMax ^ 2 * D * (T.x p * T.x q) * ((ns.t p) ^ 4 + (ns.t q) ^ 4) =
          2 * ellMax ^ 2 * D * T.x p * T.x q * ((ns.t p) ^ 4 + (ns.t q) ^ 4) := by ring
      have hrhs2 : 8 * |Bc| * Th ^ 2 * (T.x p * T.x q) * ((ns.t p) ^ 2 + (ns.t q) ^ 2) =
          8 * |Bc| * Th ^ 2 * T.x p * T.x q * ((ns.t p) ^ 2 + (ns.t q) ^ 2) := by ring
      rw [hrhs, hrhs2] at h
      exact h
    -- Sum hpair_le over all adjacent pairs, substitute hvir, and bound virial + fourth-order sums!
    have hsum_adj := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) fun r _ =>
      Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hpair_le r p hp q hq
    -- Bound 2 * ∑_{same} N (g_p - g_q) sin v ≤ 2 * (Ssame 0 + ... + Ssame 3) and -2 * ∑_{opp} ≤ 0!
    have hg_lip : ∀ x y : ℝ, |x| ≤ Th → |y| ≤ Th → 0 ≤ (gVir x - gVir y) * Real.sin (x - y) ∧
        (gVir x - gVir y) * Real.sin (x - y) ≤ (x - y) ^ 2 := by
      intro x y hx hy
      have hfac : gVir x - gVir y = (x - y) * (1 - (2 / 3 : ℝ) * (x ^ 2 + x * y + y ^ 2)) := by
        unfold gVir; ring
      have hC_lo : 0 ≤ x ^ 2 + x * y + y ^ 2 := by nlinarith only [sq_nonneg (x + y / 2), sq_nonneg y]
      have hC_hi : x ^ 2 + x * y + y ^ 2 ≤ 3 * Th ^ 2 := by
        have h1 : x ^ 2 ≤ Th ^ 2 := by rw [← sq_abs x]; nlinarith only [hx, abs_nonneg x]
        have h2 : y ^ 2 ≤ Th ^ 2 := by rw [← sq_abs y]; nlinarith only [hy, abs_nonneg y]
        have h3 : x * y ≤ Th ^ 2 := by nlinarith only [h1, h2, sq_nonneg (x - y)]
        linarith only [h1, h2, h3]
      have hg'_nn : 0 ≤ 1 - (2 / 3 : ℝ) * (x ^ 2 + x * y + y ^ 2) := by linarith only [hC_hi, hSc.h2Th2]
      have hg'_le1 : 1 - (2 / 3 : ℝ) * (x ^ 2 + x * y + y ^ 2) ≤ 1 := by linarith only [hC_lo]
      have hms := TrigBounds.mul_sin_nonneg_and_le_sq (v := x - y) (by linarith only [hx, hy, abs_sub x y, hD_le_pi])
      rw [show (gVir x - gVir y) * Real.sin (x - y) =
            (1 - (2 / 3 : ℝ) * (x ^ 2 + x * y + y ^ 2)) * ((x - y) * Real.sin (x - y)) by rw [hfac]; ring]
      constructor
      · exact mul_nonneg hg'_nn hms.1
      · nlinarith only [hg'_nn, hg'_le1, hms.1, hms.2]
    have hvir_same_le : 2 * ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg r, T.N p q * (gVir (ns.t p) - gVir (ns.t q)) * Real.sin (ns.t p - ns.t q) ≤
        2 * (Ssame 0 + Ssame 1 + Ssame 2 + Ssame 3) := by
      rw [← Fin.sum_univ_four]
      have hle : ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg r, T.N p q * (gVir (ns.t p) - gVir (ns.t q)) * Real.sin (ns.t p - ns.t q) ≤
          ∑ r : Fin 4, Ssame r := by
        unfold Ssame
        refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
        have hg := hg_lip (ns.t p) (ns.t q) (ns.ht_bound p (Finset.mem_filter.mp hp).1) (ns.ht_bound q (Finset.mem_filter.mp hq).1)
        have hN1 := T.N_nonneg p q; have hN2 := T.N_le_mul p q
        calc T.N p q * (gVir (ns.t p) - gVir (ns.t q)) * Real.sin (ns.t p - ns.t q)
            = T.N p q * ((gVir (ns.t p) - gVir (ns.t q)) * Real.sin (ns.t p - ns.t q)) := by ring
          _ ≤ (T.x p * T.x q) * (ns.t p - ns.t q) ^ 2 := mul_le_mul hN2 hg.2 hg.1 (mul_nonneg (T.hx_nonneg p) (T.hx_nonneg q))
          _ = T.x p * T.x q * (ns.t p - ns.t q) ^ 2 := by ring
      linarith only [hle]
    have hvir_opp_nn : 0 ≤ ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 2), T.N p q * (gVir (ns.t p) - gVir (ns.t q)) * Real.sin (ns.t p - ns.t q) := by
      refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun q hq => ?_
      have hg := (hg_lip (ns.t p) (ns.t q) (ns.ht_bound p (Finset.mem_filter.mp hp).1) (ns.ht_bound q (Finset.mem_filter.mp hq).1)).1
      have hN := T.N_nonneg p q
      rw [mul_assoc]; exact mul_nonneg hN hg
    -- Adjacent x_p x_q (t_p^4 + t_q^4) ≤ 2 M M4 ≤ 2 M Th^2 V, and (t_p^2 + t_q^2) ≤ 2 M V!
    have hadj_deg : ∀ g : ℝ → ℝ, (∀ x, 0 ≤ g x) →
        ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.x p * T.x q * (g (ns.t p) + g (ns.t q)) ≤
        2 * (np.M : ℝ) * ∑ p ∈ ns.B, T.x p * g (ns.t p) := by
      intro g hg
      have hsp : ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.x p * T.x q * (g (ns.t p) + g (ns.t q)) =
          ∑ r : Fin 4, (ns.X (r + 1) + ns.X (r + 3)) * ∑ p ∈ Bg r, T.x p * g (ns.t p) := by
        have h1 : (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.x p * T.x q * g (ns.t p)) =
            ∑ r : Fin 4, ns.X (r + 1) * ∑ p ∈ Bg r, T.x p * g (ns.t p) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [ns.hX_def (r + 1), Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => by ring
        have h2 : (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.x p * T.x q * g (ns.t q)) =
            ∑ r : Fin 4, ns.X (r + 3) * ∑ p ∈ Bg r, T.x p * g (ns.t p) := by
          have hsw : ∀ r : Fin 4, (∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.x p * T.x q * g (ns.t q)) =
              ns.X r * ∑ q ∈ Bg (r + 1), T.x q * g (ns.t q) := fun r => by
            rw [ns.hX_def r, Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
          simp_rw [hsw]; rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp only [Fin.reduceAdd]; ring
        have hadd : (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.x p * T.x q * (g (ns.t p) + g (ns.t q))) =
            (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.x p * T.x q * g (ns.t p)) +
            (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.x p * T.x q * g (ns.t q)) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun q _ => by ring
        rw [hadd, h1, h2, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [hsp, hsum_B, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      have hnn : 0 ≤ ∑ p ∈ Bg r, T.x p * g (ns.t p) := Finset.sum_nonneg fun p _ => mul_nonneg (T.hx_nonneg p) (hg _)
      have hle : ns.X (r + 1) + ns.X (r + 3) ≤ 2 * (np.M : ℝ) := by linarith [ns.hX_hi (r + 1), ns.hX_hi (r + 3)]
      exact mul_le_mul_of_nonneg_right hle hnn
    have h4th_le : 2 * ellMax ^ 2 * D * ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.x p * T.x q * ((ns.t p) ^ 4 + (ns.t q) ^ 4) ≤
        (np.M : ℝ) * ellMax ^ 2 * D ^ 3 * ns.V := by
      have h1 := hadj_deg (fun x => x ^ 4) (fun x => by positivity)
      have hD_nn : 0 ≤ D := by linarith only [hTh_pos]
      have hM_nn : 0 ≤ (np.M : ℝ) := by linarith only [ns.hX_hi 0, ns.hX_lo 0, hSc.hm3_pos]
      have h2 : ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.x p * T.x q * ((ns.t p) ^ 4 + (ns.t q) ^ 4) ≤
          2 * (np.M : ℝ) * Th ^ 2 * ns.V := by
        have h2a := mul_le_mul_of_nonneg_left hM4_le (by linarith only [hM_nn] : 0 ≤ 2 * (np.M : ℝ))
        linarith only [h1, h2a]
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg ellMax)) hD_nn)
      have hD3 : 2 * ellMax ^ 2 * D * (2 * (np.M : ℝ) * Th ^ 2 * ns.V) = (np.M : ℝ) * ellMax ^ 2 * D ^ 3 * ns.V := by
        simp only [D]; ring
      linarith only [h3, hD3]
    have hBc_le : 8 * |Bc| * Th ^ 2 * ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.x p * T.x q * ((ns.t p) ^ 2 + (ns.t q) ^ 2) ≤
        16 * (np.M : ℝ) * |Bc| * Th ^ 2 * ns.V := by
      have h1 := hadj_deg (fun x => x ^ 2) sq_nonneg
      rw [← ns.hV_def] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (abs_nonneg Bc)) (sq_nonneg Th))
      linarith only [h2]
    -- Final assembly of hAdj_le!
    have hAc_coeff : 0 ≤ (2 / 3 : ℝ) * k - Ac := by
      have hk_pos' : 0 < k := hSc.hk_pos
      have hAc_neg' : Ac < 0 := hC.hAc_neg
      linarith only [hk_pos', hAc_neg']
    have hD_nn : 0 ≤ D := by linarith only [hTh_pos]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum_adj
    have hlhs_eq : (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), 2 * T.N p q * Real.sin (ns.t p - ns.t q) * ‖fB p - fB q‖ ^ 2) =
        2 * ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.N p q * Real.sin (ns.t p - ns.t q) * ‖fB p - fB q‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
    have h1_eq : (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), 4 * T.N p q * (gVir (ns.t p) - gVir (ns.t q)) * Real.cos (ns.t p - ns.t q)) =
        4 * ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.N p q * (gVir (ns.t p) - gVir (ns.t q)) * Real.cos (ns.t p - ns.t q) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
    have h2_eq : (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), 4 * k * T.N p q * (ns.t p - ns.t q) ^ 2) = 4 * k * AP := by
      unfold AP; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
    have h3_eq : (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), ((2 / 3 : ℝ) * k - Ac) * T.N p q * (ns.t p - ns.t q) ^ 4) =
        ((2 / 3 : ℝ) * k - Ac) * U4 := by
      unfold U4; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
    have h4_eq : (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1),
        D * ((16 / 45 : ℝ) * T.N p q * (ns.t p - ns.t q) ^ 4 +
             (8 / 9 : ℝ) * T.N p q * ((ns.t p) ^ 2 + ns.t p * ns.t q + (ns.t q) ^ 2) * (ns.t p - ns.t q) ^ 2)) =
        D * ((16 / 45 : ℝ) * U4 + (8 / 9 : ℝ) * UC) := by
      unfold U4 UC
      rw [mul_add, ← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    have h5_eq : (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), 2 * ellMax ^ 2 * D * T.x p * T.x q * ((ns.t p) ^ 4 + (ns.t q) ^ 4)) =
        2 * ellMax ^ 2 * D * ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.x p * T.x q * ((ns.t p) ^ 4 + (ns.t q) ^ 4) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
    have h6_eq : (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), 8 * |Bc| * Th ^ 2 * T.x p * T.x q * ((ns.t p) ^ 2 + (ns.t q) ^ 2)) =
        8 * |Bc| * Th ^ 2 * ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.x p * T.x q * ((ns.t p) ^ 2 + (ns.t q) ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
    rw [hlhs_eq, h1_eq, h2_eq, h3_eq, h4_eq, h5_eq, h6_eq] at hsum_adj
    rw [hRrem_eq]
    have hb1 : ((2 / 3 : ℝ) * k - Ac) * U4 ≤ ((2 / 3 : ℝ) * k - Ac) * ((Th ^ 2 + 3 * (np.Phi : ℝ)) * ns.V) :=
      mul_le_mul_of_nonneg_left hU4_le hAc_coeff
    have hb2 : D * ((16 / 45 : ℝ) * U4 + (8 / 9 : ℝ) * UC) ≤
        D * ((16 / 45 : ℝ) * ((Th ^ 2 + 3 * (np.Phi : ℝ)) * ns.V) + (8 / 9 : ℝ) * (Th ^ 2 * ns.V)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hU4_le, hUC_le]) hD_nn
    linarith only [hsum_adj, hvir, hvir_same_le, hvir_opp_nn, hb1, hb2, h4th_le, hBc_le]
  -- Step 7: Coupled Young Weights on -4 k AP + ((k/b)^2+2)(S0+S2) + ((k/a)^2+2)(S1+S3) ≤ -gB V + k(1+Rw) D^2 (2 O0 + 2 O1)!
  have hCY_bound :
      ((k / b) ^ 2 + 2) * (Ssame 0 + Ssame 2) + ((k / a) ^ 2 + 2) * (Ssame 1 + Ssame 3) - 4 * k * AP ≤
      -(cp.gB : ℝ) * ns.V + k * (1 + (cp.Rw : ℝ)) * D ^ 2 * (2 * O0 + 2 * O1) := by
    let Aeven : ℝ := 2 * (k ^ 2 / b ^ 2 + 2) + 4 * k
    let Aodd  : ℝ := 2 * (k ^ 2 / a ^ 2 + 2) + 4 * k
    let Ccoef : ℝ := 4 * k * ((np.M : ℝ) - 1 + (np.beta : ℝ))
    let Lval  : ℝ := -(cp.gB : ℝ) - Ccoef
    let Dj : Fin 4 → ℝ := fun r => (np.M : ℝ) - ns.X (r + 2)
    let wj : Fin 4 → ℝ := fun r =>
      Real.sqrt ((Dj r + (cp.tau : ℝ)) / (Lval - (if r = 0 ∨ r = 2 then Aeven else Aodd) * ns.X r))
    have hL_pos : ∀ r : Fin 4, 0 < Lval - (if r = 0 ∨ r = 2 then Aeven else Aodd) * ns.X r := by
      intro r
      have hr4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) r
      rcases hr4 with rfl | rfl | rfl | rfl
      · simpa only [Lval, Ccoef, Aeven, k, a, b, true_or, ↓reduceIte] using hCY.2.2.2.2.2.2.2.2.1
      · simpa only [Lval, Ccoef, Aodd, k, a, b, Fin.reduceEq, or_self, ↓reduceIte] using hCY.2.2.2.2.2.2.2.2.2.2.1
      · simpa only [Lval, Ccoef, Aeven, k, a, b, or_true, ↓reduceIte] using hCY.2.2.2.2.2.2.2.2.2.1
      · simpa only [Lval, Ccoef, Aodd, k, a, b, Fin.reduceEq, or_self, ↓reduceIte] using hCY.2.2.2.2.2.2.2.2.2.2.2.1
    have hDj_nn : ∀ r : Fin 4, 0 ≤ Dj r := fun r => sub_nonneg.mpr (ns.hX_hi (r + 2))
    have hw_pos : ∀ r : Fin 4, 0 < wj r := fun r =>
      Real.sqrt_pos.mpr (div_pos (by linarith [hDj_nn r, hC.htau_pos]) (hL_pos r))
    -- Bound ratio w_i / w_r ≤ Rw AND D_r * (w_i / w_r) ≤ (Lval - A_r X_r) / (4 k) for adjacent r, i!
    have hratio_Rw : ∀ r i : Fin 4, (i = r + 1 ∨ i = r + 3) → wj i / wj r ≤ (cp.Rw : ℝ) := by
      intro r i hri
      have h1 : (wj i / wj r) ^ 2 ≤ (cp.Rw : ℝ) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (le_of_lt (div_pos (by linarith [hDj_nn i, hC.htau_pos]) (hL_pos i))),
            Real.sq_sqrt (le_of_lt (div_pos (by linarith [hDj_nn r, hC.htau_pos]) (hL_pos r)))]
        have hnum : Dj i + (cp.tau : ℝ) ≤ (np.M : ℝ) - (np.m3 : ℝ) + (cp.tau : ℝ) := by
          simp only [Dj]; linarith [ns.hX_lo (i + 2)]
        have hden : (cp.tau : ℝ) ≤ Dj r + (cp.tau : ℝ) := by linarith [hDj_nn r]
        have hrat1 : (Dj i + (cp.tau : ℝ)) / (Dj r + (cp.tau : ℝ)) ≤ ((np.M : ℝ) - (np.m3 : ℝ) + (cp.tau : ℝ)) / (cp.tau : ℝ) := by
          rw [div_le_div_iff₀ (by linarith only [hDj_nn r, hC.htau_pos]) hC.htau_pos]
          nlinarith only [hnum, hden, hDj_nn r, hDj_nn i, hC.htau_pos]
        have hdiv_eq : ((Dj i + (cp.tau : ℝ)) / (Lval - (if i = 0 ∨ i = 2 then Aeven else Aodd) * ns.X i)) /
            ((Dj r + (cp.tau : ℝ)) / (Lval - (if r = 0 ∨ r = 2 then Aeven else Aodd) * ns.X r)) =
            ((Dj i + (cp.tau : ℝ)) / (Dj r + (cp.tau : ℝ))) *
            ((Lval - (if r = 0 ∨ r = 2 then Aeven else Aodd) * ns.X r) /
             (Lval - (if i = 0 ∨ i = 2 then Aeven else Aodd) * ns.X i)) := by field_simp
        rw [hdiv_eq]
        have hAe_nn : 0 ≤ Aeven := by dsimp only [Aeven, k, b]; have := hSc.hk_pos; positivity
        have hAo_nn : 0 ≤ Aodd := by dsimp only [Aodd, k, a]; have := hSc.hk_pos; positivity
        have hr_div_le : ∀ {x1 x2 y1 y2 : ℝ}, 0 < x1 → 0 < y1 → 0 < y2 → x1 ≤ x2 → y2 ≤ y1 → x1 / y1 ≤ x2 / y2 := fun {x1 x2 y1 y2} hx1 hy1 hy2 hx hy => by
          rw [div_le_div_iff₀ hy1 hy2]; nlinarith only [hx1, hy1, hy2, hx, hy]
        have h_eo : ∀ {re ro : Fin 4}, (re = 0 ∨ re = 2) → (ro = 1 ∨ ro = 3) →
            ((Dj ro + (cp.tau : ℝ)) / (Dj re + (cp.tau : ℝ))) *
            ((Lval - Aeven * ns.X re) / (Lval - Aodd * ns.X ro)) ≤ (cp.Rw : ℝ) ^ 2 := by
          intro re ro hre hro
          have hnum2 : Lval - Aeven * ns.X re ≤ Lval - Aeven * (np.m3 : ℝ) := by nlinarith only [hAe_nn, ns.hX_lo re]
          have hXro_le : ns.X ro ≤ (cp.Modd : ℝ) := by rcases hro with rfl | rfl; exact hCY.2.2.1; exact hCY.2.2.2.1
          have hden2 : Lval - Aodd * (cp.Modd : ℝ) ≤ Lval - Aodd * ns.X ro := by nlinarith only [hAo_nn, hXro_le]
          have hLre : 0 < Lval - Aeven * ns.X re := by have := hL_pos re; rwa [if_pos hre] at this
          have hLro : 0 < Lval - Aodd * ns.X ro := by
            have := hL_pos ro; rwa [if_neg (by rcases hro with rfl | rfl <;> decide)] at this
          have hrat2 := hr_div_le hLre hLro hC.hL_odd hnum2 hden2
          have hrat1' : (Dj ro + (cp.tau : ℝ)) / (Dj re + (cp.tau : ℝ)) ≤ ((np.M : ℝ) - (np.m3 : ℝ) + (cp.tau : ℝ)) / (cp.tau : ℝ) := by
            rw [div_le_div_iff₀ (by linarith only [hDj_nn re, hC.htau_pos]) hC.htau_pos]
            have h1' : Dj ro + (cp.tau : ℝ) ≤ (np.M : ℝ) - (np.m3 : ℝ) + (cp.tau : ℝ) := by simp only [Dj]; linarith only [ns.hX_lo (ro + 2)]
            nlinarith only [h1', hDj_nn re, hDj_nn ro, hC.htau_pos]
          have hprod := mul_le_mul hrat1' hrat2 (div_nonneg (le_of_lt hLre) (le_of_lt hLro))
            (div_nonneg (by linarith only [ns.hX_lo 0, ns.hX_hi 0, hC.htau_pos]) (le_of_lt hC.htau_pos))
          exact le_trans hprod hC.hRw1
        have h_oe : ∀ {ro re : Fin 4}, (ro = 1 ∨ ro = 3) → (re = 0 ∨ re = 2) →
            ((Dj re + (cp.tau : ℝ)) / (Dj ro + (cp.tau : ℝ))) *
            ((Lval - Aodd * ns.X ro) / (Lval - Aeven * ns.X re)) ≤ (cp.Rw : ℝ) ^ 2 := by
          intro ro re hro hre
          have hnum2 : Lval - Aodd * ns.X ro ≤ Lval - Aodd * (np.m3 : ℝ) := by nlinarith only [hAo_nn, ns.hX_lo ro]
          have hXre_le : ns.X re ≤ (cp.Meven : ℝ) := by rcases hre with rfl | rfl; exact hCY.1; exact hCY.2.1
          have hden2 : Lval - Aeven * (cp.Meven : ℝ) ≤ Lval - Aeven * ns.X re := by nlinarith only [hAe_nn, hXre_le]
          have hLro : 0 < Lval - Aodd * ns.X ro := by
            have := hL_pos ro; rwa [if_neg (by rcases hro with rfl | rfl <;> decide)] at this
          have hLre : 0 < Lval - Aeven * ns.X re := by have := hL_pos re; rwa [if_pos hre] at this
          have hrat2 := hr_div_le hLro hLre hC.hL_even hnum2 hden2
          have hrat1' : (Dj re + (cp.tau : ℝ)) / (Dj ro + (cp.tau : ℝ)) ≤ ((np.M : ℝ) - (np.m3 : ℝ) + (cp.tau : ℝ)) / (cp.tau : ℝ) := by
            rw [div_le_div_iff₀ (by linarith only [hDj_nn ro, hC.htau_pos]) hC.htau_pos]
            have h1' : Dj re + (cp.tau : ℝ) ≤ (np.M : ℝ) - (np.m3 : ℝ) + (cp.tau : ℝ) := by simp only [Dj]; linarith only [ns.hX_lo (re + 2)]
            nlinarith only [h1', hDj_nn ro, hDj_nn re, hC.htau_pos]
          have hprod := mul_le_mul hrat1' hrat2 (div_nonneg (le_of_lt hLro) (le_of_lt hLre))
            (div_nonneg (by linarith only [ns.hX_lo 0, ns.hX_hi 0, hC.htau_pos]) (le_of_lt hC.htau_pos))
          exact le_trans hprod hC.hRw2
        have hr4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) r
        rcases hr4 with rfl | rfl | rfl | rfl <;> (rcases hri with rfl | rfl) <;>
          simp only [Fin.reduceAdd, Fin.reduceEq, true_or, or_true, or_self, ↓reduceIte]
        · exact h_eo (Or.inl rfl) (Or.inl rfl)
        · exact h_eo (Or.inl rfl) (Or.inr rfl)
        · exact h_oe (Or.inl rfl) (Or.inr rfl)
        · exact h_oe (Or.inl rfl) (Or.inl rfl)
        · exact h_eo (Or.inr rfl) (Or.inr rfl)
        · exact h_eo (Or.inr rfl) (Or.inl rfl)
        · exact h_oe (Or.inr rfl) (Or.inl rfl)
        · exact h_oe (Or.inr rfl) (Or.inr rfl)
      exact le_of_sq_le_sq h1 (le_of_lt hC.hRw_pos)
    have hDj_ratio : ∀ r i : Fin 4, (i = r + 1 ∨ i = r + 3) →
        4 * k * Dj r * (wj i / wj r) ≤ Lval - (if r = 0 ∨ r = 2 then Aeven else Aodd) * ns.X r := by
      intro r i hri
      have hsq : (4 * k * Dj r * (wj i / wj r)) ^ 2 ≤ (Lval - (if r = 0 ∨ r = 2 then Aeven else Aodd) * ns.X r) ^ 2 := by
        rw [mul_pow, div_pow,
            Real.sq_sqrt (le_of_lt (div_pos (by linarith [hDj_nn i, hC.htau_pos]) (hL_pos i))),
            Real.sq_sqrt (le_of_lt (div_pos (by linarith [hDj_nn r, hC.htau_pos]) (hL_pos r)))]
        have hDr_le : Dj r ^ 2 / (Dj r + (cp.tau : ℝ)) ≤ Dj r + (cp.tau : ℝ) := by
          rw [div_le_iff₀ (by linarith only [hDj_nn r, hC.htau_pos])]; nlinarith only [hDj_nn r, hC.htau_pos]
        have hcy_pair : 16 * k ^ 2 * (Dj r + (cp.tau : ℝ)) * (Dj i + (cp.tau : ℝ)) ≤
            (Lval - (if r = 0 ∨ r = 2 then Aeven else Aodd) * ns.X r) *
            (Lval - (if i = 0 ∨ i = 2 then Aeven else Aodd) * ns.X i) := by
          have hr4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) r
          rcases hr4 with rfl | rfl | rfl | rfl <;> (rcases hri with rfl | rfl) <;>
            simp only [Dj, Lval, Ccoef, Aeven, Aodd, k, a, b, Fin.reduceAdd, Fin.reduceEq, true_or, or_true, or_self, ↓reduceIte]
          · exact hCY.2.2.2.2.2.2.2.2.2.2.2.2.1
          · exact hCY.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          · linarith only [hCY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          · linarith only [hCY.2.2.2.2.2.2.2.2.2.2.2.2.1]
          · exact hCY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          · exact hCY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          · linarith only [hCY.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          · linarith only [hCY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
        have hLr := hL_pos r; have hLi := hL_pos i
        have hDr_pos : 0 < Dj r + (cp.tau : ℝ) := by linarith only [hDj_nn r, hC.htau_pos]
        have hDi_pos : 0 < Dj i + (cp.tau : ℝ) := by linarith only [hDj_nn i, hC.htau_pos]
        have hrew : (4 * k * Dj r) ^ 2 * ((Dj i + (cp.tau : ℝ)) / (Lval - (if i = 0 ∨ i = 2 then Aeven else Aodd) * ns.X i) /
            ((Dj r + (cp.tau : ℝ)) / (Lval - (if r = 0 ∨ r = 2 then Aeven else Aodd) * ns.X r))) =
            (16 * k ^ 2 * (Dj r ^ 2 / (Dj r + (cp.tau : ℝ))) * (Dj i + (cp.tau : ℝ))) *
            ((Lval - (if r = 0 ∨ r = 2 then Aeven else Aodd) * ns.X r) /
             (Lval - (if i = 0 ∨ i = 2 then Aeven else Aodd) * ns.X i)) := by field_simp; ring
        rw [hrew]
        have h1 : 16 * k ^ 2 * (Dj r ^ 2 / (Dj r + (cp.tau : ℝ))) * (Dj i + (cp.tau : ℝ)) ≤
            16 * k ^ 2 * (Dj r + (cp.tau : ℝ)) * (Dj i + (cp.tau : ℝ)) := by
          have ha : 0 ≤ 16 * k ^ 2 := by positivity
          have hb := mul_le_mul_of_nonneg_left hDr_le ha
          exact mul_le_mul_of_nonneg_right hb (le_of_lt hDi_pos)
        have h2 : 16 * k ^ 2 * (Dj r ^ 2 / (Dj r + (cp.tau : ℝ))) * (Dj i + (cp.tau : ℝ)) ≤
            (Lval - (if r = 0 ∨ r = 2 then Aeven else Aodd) * ns.X r) *
            (Lval - (if i = 0 ∨ i = 2 then Aeven else Aodd) * ns.X i) := le_trans h1 hcy_pair
        have h3 := mul_le_mul_of_nonneg_right h2 (div_nonneg (le_of_lt hLr) (le_of_lt hLi))
        have h4 : (Lval - (if r = 0 ∨ r = 2 then Aeven else Aodd) * ns.X r) *
            (Lval - (if i = 0 ∨ i = 2 then Aeven else Aodd) * ns.X i) *
            ((Lval - (if r = 0 ∨ r = 2 then Aeven else Aodd) * ns.X r) /
             (Lval - (if i = 0 ∨ i = 2 then Aeven else Aodd) * ns.X i)) =
            (Lval - (if r = 0 ∨ r = 2 then Aeven else Aodd) * ns.X r) ^ 2 := by field_simp [ne_of_gt hLi]
        linarith only [h3, h4]
      exact le_of_sq_le_sq hsq (le_of_lt (hL_pos r))
    -- Complete adjacent sum A1 = ∑_{adj} x_p x_q (t_p - t_q)^2 ≥ ∑_r (1 - b - X r - X (r+2)) Sj r!
    let A1 : ℝ := ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.x p * T.x q * (ns.t p - ns.t q) ^ 2
    have hA1_ge : ∑ r : Fin 4, (1 - ns.b - ns.X r - ns.X (r + 2)) * Sj r ≤ A1 := by
      have hexp : A1 = (∑ r : Fin 4, (ns.X (r + 1) + ns.X (r + 3)) * Sj r) - 2 * ∑ r : Fin 4, Tj r * Tj (r + 1) := by
        unfold A1 Sj Tj
        have h1 : ∀ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.x p * T.x q * (ns.t p - ns.t q) ^ 2 =
            ns.X (r + 1) * (∑ p ∈ Bg r, T.x p * (ns.t p) ^ 2) +
            ns.X r * (∑ q ∈ Bg (r + 1), T.x q * (ns.t q) ^ 2) -
            2 * (∑ p ∈ Bg r, T.x p * ns.t p) * (∑ q ∈ Bg (r + 1), T.x q * ns.t q) := fun r => by
          rw [ns.hX_def r, ns.hX_def (r + 1)]
          have hpt : ∀ p q : Fin m, T.x p * T.x q * (ns.t p - ns.t q) ^ 2 =
              (T.x p * (ns.t p) ^ 2) * T.x q + T.x p * (T.x q * (ns.t q) ^ 2) -
              (2 * (T.x p * ns.t p)) * (T.x q * ns.t q) := fun p q => by ring
          simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          have ha : (∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), (T.x p * (ns.t p) ^ 2) * T.x q) =
              (∑ q ∈ Bg (r + 1), T.x q) * (∑ p ∈ Bg r, T.x p * (ns.t p) ^ 2) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
          have hb : (∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.x p * (T.x q * (ns.t q) ^ 2)) =
              (∑ p ∈ Bg r, T.x p) * (∑ q ∈ Bg (r + 1), T.x q * (ns.t q) ^ 2) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          have hc : (∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), (2 * (T.x p * ns.t p)) * (T.x q * ns.t q)) =
              2 * (∑ p ∈ Bg r, T.x p * ns.t p) * (∑ q ∈ Bg (r + 1), T.x q * ns.t q) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
          rw [ha, hb, hc]
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hcyc : ∑ r : Fin 4, ns.X r * (∑ q ∈ Bg (r + 1), T.x q * (ns.t q) ^ 2) =
            ∑ r : Fin 4, ns.X (r + 3) * (∑ p ∈ Bg r, T.x p * (ns.t p) ^ 2) := by
          rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp only [Fin.reduceAdd]; ring
        rw [hcyc, ← Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun r _ => by ring
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      have hcross : 2 * ∑ r : Fin 4, Tj r * Tj (r + 1) = -2 * (Tj 0 + Tj 2) ^ 2 := by
        rw [Fin.sum_univ_four] at hT_sum ⊢; simp only [Fin.reduceAdd]
        linear_combination 2 * (Tj 0 + Tj 2) * hT_sum
      have hX_sum4 : ns.X 0 + ns.X 1 + ns.X 2 + ns.X 3 = 1 - ns.b := by
        linarith only [ns.hX_sum]
      have hsum_adj : ∀ r : Fin 4, ns.X (r + 1) + ns.X (r + 3) = 1 - ns.b - ns.X r - ns.X (r + 2) := fun r => by
        have hr4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) r
        rcases hr4 with rfl | rfl | rfl | rfl <;> simp only [Fin.reduceAdd] <;> linarith only [hX_sum4]
      simp_rw [hsum_adj] at hexp
      linarith only [hexp, hcross, sq_nonneg (Tj 0 + Tj 2)]
    -- Young bound on missing adjacent edges A1 - AP!
    have hmiss_le : A1 - AP ≤
        ∑ r : Fin 4, ((1 + max (wj (r + 1) / wj r) (wj (r + 3) / wj r)) * Dj r) * Sj r +
        (1 + (cp.Rw : ℝ)) * Th ^ 2 * (2 * O0 + 2 * O1) := by
      -- For each adjacent pair (p, q), (t_p - t_q)^2 ≤ (1 + w_{r+1}/w_r) t_p^2 + (1 + w_r/w_{r+1}) t_q^2!
      have hyoung : ∀ (w1 w2 x y : ℝ), 0 < w1 → 0 < w2 → (x - y) ^ 2 ≤ (1 + w2 / w1) * x ^ 2 + (1 + w1 / w2) * y ^ 2 := by
        intro w1 w2 x y hw1 hw2
        have h0 : 0 ≤ (Real.sqrt (w2 / w1) * x + Real.sqrt (w1 / w2) * y) ^ 2 := sq_nonneg _
        have hsq1 : Real.sqrt (w2 / w1) ^ 2 = w2 / w1 := Real.sq_sqrt (le_of_lt (div_pos hw2 hw1))
        have hsq2 : Real.sqrt (w1 / w2) ^ 2 = w1 / w2 := Real.sq_sqrt (le_of_lt (div_pos hw1 hw2))
        have hmul : Real.sqrt (w2 / w1) * Real.sqrt (w1 / w2) = 1 := by
          rw [← Real.sqrt_mul (le_of_lt (div_pos hw2 hw1)), div_mul_div_cancel₀ (ne_of_gt hw1), div_self (ne_of_gt hw2), Real.sqrt_one]
        nlinarith only [h0, hsq1, hsq2, hmul]
      -- For each p ∈ Bg r, missing adjacent mass δ_p ≤ D_r + o_p (where o_p = ∑_{q ∈ Bg (r+2)} x_q P_{pq})!
      let oMass : Fin m → ℝ := fun p => ∑ q ∈ Bg (ns.j p + 2), T.x q * T.P p q
      have hdelta_le : ∀ r : Fin 4, ∀ p ∈ Bg r,
          (∑ q ∈ Bg (r + 1), T.x q * (1 - T.P p q)) + (∑ q ∈ Bg (r + 3), T.x q * (1 - T.P p q)) ≤ Dj r + oMass p := by
        intro r p hp
        have hjp : ns.j p = r := (Finset.mem_filter.mp hp).2
        have htot_miss : (∑ q : Fin m, T.x q * (1 - T.P p q)) = 1 - T.deg p := by
          unfold Macrostate.deg; simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, T.hx_sum]
        have hsub : (∑ q ∈ Bg (r + 1), T.x q * (1 - T.P p q)) + (∑ q ∈ Bg (r + 3), T.x q * (1 - T.P p q)) +
            (∑ q ∈ Bg (r + 2), T.x q * (1 - T.P p q)) ≤ 1 - T.deg p := by
          rw [← htot_miss]
          have hd13 : Disjoint (Bg (r + 1)) (Bg (r + 3)) := hB_disj _ _ (by fin_cases r <;> decide)
          have hd132 : Disjoint (Bg (r + 1) ∪ Bg (r + 3)) (Bg (r + 2)) :=
            Finset.disjoint_union_left.mpr ⟨hB_disj _ _ (by fin_cases r <;> decide), hB_disj _ _ (by fin_cases r <;> decide)⟩
          rw [← Finset.sum_union hd13, ← Finset.sum_union hd132]
          exact Finset.sum_le_univ_sum_of_nonneg fun q => mul_nonneg (T.hx_nonneg q) (sub_nonneg.mpr (T.hP_le_one p q))
        have hopp_eq : ∑ q ∈ Bg (r + 2), T.x q * (1 - T.P p q) = ns.X (r + 2) - oMass p := by
          simp only [oMass, hjp]; rw [ns.hX_def (r + 2)]
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]; rfl
        have hdeg_ge : (np.mu : ℝ) ≤ T.deg p := ns.hLS.hdeg p
        have h1mu_M : 1 - (np.mu : ℝ) ≤ (np.M : ℝ) := by
          have : 0 ≤ (np.Ostar : ℝ) / (np.m3 : ℝ) := div_nonneg hSc.hOstar_nn (le_of_lt hSc.hm3_pos)
          linarith [hSc.hM_bnd]
        simp only [Dj]; linarith
      have hA1mAP : A1 - AP = ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.x p * T.x q * (1 - T.P p q) * (ns.t p - ns.t q) ^ 2 := by
        unfold A1 AP Macrostate.N
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun q _ => by ring
      rw [hA1mAP]
      have hstep1 : ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.x p * T.x q * (1 - T.P p q) * (ns.t p - ns.t q) ^ 2 ≤
          ∑ r : Fin 4, (1 + max (wj (r + 1) / wj r) (wj (r + 3) / wj r)) *
            ∑ p ∈ Bg r, T.x p * (ns.t p) ^ 2 * ((∑ q ∈ Bg (r + 1), T.x q * (1 - T.P p q)) + (∑ q ∈ Bg (r + 3), T.x q * (1 - T.P p q))) := by
        have h1 : ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.x p * T.x q * (1 - T.P p q) * (ns.t p - ns.t q) ^ 2 ≤
            ∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.x p * T.x q * (1 - T.P p q) *
              ((1 + wj (r + 1) / wj r) * (ns.t p) ^ 2 + (1 + wj r / wj (r + 1)) * (ns.t q) ^ 2) :=
          Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
            mul_le_mul_of_nonneg_left (hyoung _ _ _ _ (hw_pos r) (hw_pos (r + 1)))
              (mul_nonneg (mul_nonneg (T.hx_nonneg p) (T.hx_nonneg q)) (sub_nonneg.mpr (T.hP_le_one p q)))
        refine le_trans h1 ?_
        have hsplit : (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.x p * T.x q * (1 - T.P p q) *
            ((1 + wj (r + 1) / wj r) * (ns.t p) ^ 2 + (1 + wj r / wj (r + 1)) * (ns.t q) ^ 2)) =
            (∑ r : Fin 4, (1 + wj (r + 1) / wj r) * ∑ p ∈ Bg r, T.x p * (ns.t p) ^ 2 * ∑ q ∈ Bg (r + 1), T.x q * (1 - T.P p q)) +
            (∑ r : Fin 4, (1 + wj (r + 3) / wj r) * ∑ p ∈ Bg r, T.x p * (ns.t p) ^ 2 * ∑ q ∈ Bg (r + 3), T.x q * (1 - T.P p q)) := by
          have ha : (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.x p * T.x q * (1 - T.P p q) * ((1 + wj (r + 1) / wj r) * (ns.t p) ^ 2)) =
              ∑ r : Fin 4, (1 + wj (r + 1) / wj r) * ∑ p ∈ Bg r, T.x p * (ns.t p) ^ 2 * ∑ q ∈ Bg (r + 1), T.x q * (1 - T.P p q) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
          have hb : (∑ r : Fin 4, ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.x p * T.x q * (1 - T.P p q) * ((1 + wj r / wj (r + 1)) * (ns.t q) ^ 2)) =
              ∑ r : Fin 4, (1 + wj (r + 3) / wj r) * ∑ p ∈ Bg r, T.x p * (ns.t p) ^ 2 * ∑ q ∈ Bg (r + 3), T.x q * (1 - T.P p q) := by
            have hsw : ∀ r : Fin 4, (∑ p ∈ Bg r, ∑ q ∈ Bg (r + 1), T.x p * T.x q * (1 - T.P p q) * ((1 + wj r / wj (r + 1)) * (ns.t q) ^ 2)) =
                (1 + wj r / wj (r + 1)) * ∑ q ∈ Bg (r + 1), T.x q * (ns.t q) ^ 2 * ∑ p ∈ Bg r, T.x p * (1 - T.P q p) := fun r => by
              rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by rw [T.hP_symm q p]; ring
            simp_rw [hsw]; rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp only [Fin.reduceAdd]; ring
          simp_rw [mul_add, Finset.sum_add_distrib]; rw [ha, hb]
        rw [hsplit, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun r _ => ?_
        have hnn1 : 0 ≤ ∑ p ∈ Bg r, T.x p * (ns.t p) ^ 2 * ∑ q ∈ Bg (r + 1), T.x q * (1 - T.P p q) :=
          Finset.sum_nonneg fun p _ => mul_nonneg (mul_nonneg (T.hx_nonneg p) (sq_nonneg _))
            (Finset.sum_nonneg fun q _ => mul_nonneg (T.hx_nonneg q) (sub_nonneg.mpr (T.hP_le_one p q)))
        have hnn3 : 0 ≤ ∑ p ∈ Bg r, T.x p * (ns.t p) ^ 2 * ∑ q ∈ Bg (r + 3), T.x q * (1 - T.P p q) :=
          Finset.sum_nonneg fun p _ => mul_nonneg (mul_nonneg (T.hx_nonneg p) (sq_nonneg _))
            (Finset.sum_nonneg fun q _ => mul_nonneg (T.hx_nonneg q) (sub_nonneg.mpr (T.hP_le_one p q)))
        have hle1 : 1 + wj (r + 1) / wj r ≤ 1 + max (wj (r + 1) / wj r) (wj (r + 3) / wj r) := by linarith [le_max_left (wj (r + 1) / wj r) (wj (r + 3) / wj r)]
        have hle3 : 1 + wj (r + 3) / wj r ≤ 1 + max (wj (r + 1) / wj r) (wj (r + 3) / wj r) := by linarith [le_max_right (wj (r + 1) / wj r) (wj (r + 3) / wj r)]
        have hcomb : (∑ p ∈ Bg r, T.x p * (ns.t p) ^ 2 * ((∑ q ∈ Bg (r + 1), T.x q * (1 - T.P p q)) + (∑ q ∈ Bg (r + 3), T.x q * (1 - T.P p q)))) =
            (∑ p ∈ Bg r, T.x p * (ns.t p) ^ 2 * ∑ q ∈ Bg (r + 1), T.x q * (1 - T.P p q)) +
            (∑ p ∈ Bg r, T.x p * (ns.t p) ^ 2 * ∑ q ∈ Bg (r + 3), T.x q * (1 - T.P p q)) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
        rw [hcomb]; nlinarith only [hle1, hle3, hnn1, hnn3]
      refine le_trans hstep1 ?_
      have hstep2 : ∑ r : Fin 4, (1 + max (wj (r + 1) / wj r) (wj (r + 3) / wj r)) *
          ∑ p ∈ Bg r, T.x p * (ns.t p) ^ 2 * ((∑ q ∈ Bg (r + 1), T.x q * (1 - T.P p q)) + (∑ q ∈ Bg (r + 3), T.x q * (1 - T.P p q))) ≤
          ∑ r : Fin 4, (1 + max (wj (r + 1) / wj r) (wj (r + 3) / wj r)) * (Dj r * Sj r + Th ^ 2 * ∑ p ∈ Bg r, T.x p * oMass p) := by
        refine Finset.sum_le_sum fun r _ => ?_
        have hmax_nn : 0 ≤ 1 + max (wj (r + 1) / wj r) (wj (r + 3) / wj r) := by
          have : 0 ≤ wj (r + 1) / wj r := div_nonneg (le_of_lt (hw_pos _)) (le_of_lt (hw_pos _))
          linarith [le_max_left (wj (r + 1) / wj r) (wj (r + 3) / wj r)]
        apply mul_le_mul_of_nonneg_left _ hmax_nn
        have h1 : ∑ p ∈ Bg r, T.x p * (ns.t p) ^ 2 * ((∑ q ∈ Bg (r + 1), T.x q * (1 - T.P p q)) + (∑ q ∈ Bg (r + 3), T.x q * (1 - T.P p q))) ≤
            ∑ p ∈ Bg r, T.x p * (ns.t p) ^ 2 * (Dj r + oMass p) :=
          Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hdelta_le r p hp) (mul_nonneg (T.hx_nonneg p) (sq_nonneg _))
        refine le_trans h1 ?_
        simp_rw [mul_add, Finset.sum_add_distrib]
        have hpart1 : ∑ p ∈ Bg r, T.x p * (ns.t p) ^ 2 * Dj r = Dj r * Sj r := by
          unfold Sj; rw [← Finset.sum_mul]; ring
        have hpart2 : ∑ p ∈ Bg r, T.x p * (ns.t p) ^ 2 * oMass p ≤ Th ^ 2 * ∑ p ∈ Bg r, T.x p * oMass p := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp => ?_
          have htb := ns.ht_bound p (Finset.mem_filter.mp hp).1
          have hsq : (ns.t p) ^ 2 ≤ Th ^ 2 := by rw [← sq_abs (ns.t p)]; nlinarith only [htb, abs_nonneg (ns.t p)]
          have ho_nn : 0 ≤ oMass p := Finset.sum_nonneg fun q _ => mul_nonneg (T.hx_nonneg q) (T.hP_nonneg p q)
          have hx := T.hx_nonneg p
          calc T.x p * (ns.t p) ^ 2 * oMass p = (T.x p * oMass p) * (ns.t p) ^ 2 := by ring
            _ ≤ (T.x p * oMass p) * Th ^ 2 := mul_le_mul_of_nonneg_left hsq (mul_nonneg hx ho_nn)
            _ = Th ^ 2 * (T.x p * oMass p) := by ring
        linarith
      refine le_trans hstep2 ?_
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hleft : ∑ r : Fin 4, (1 + max (wj (r + 1) / wj r) (wj (r + 3) / wj r)) * (Dj r * Sj r) =
          ∑ r : Fin 4, ((1 + max (wj (r + 1) / wj r) (wj (r + 3) / wj r)) * Dj r) * Sj r := by
        refine Finset.sum_congr rfl fun r _ => by ring
      have hright : ∑ r : Fin 4, (1 + max (wj (r + 1) / wj r) (wj (r + 3) / wj r)) * (Th ^ 2 * ∑ p ∈ Bg r, T.x p * oMass p) ≤
          (1 + (cp.Rw : ℝ)) * Th ^ 2 * (2 * O0 + 2 * O1) := by
        have hsum_o : ∑ r : Fin 4, ∑ p ∈ Bg r, T.x p * oMass p = 2 * O0 + 2 * O1 := by
          have hgrp_o : ∀ r : Fin 4, ∑ p ∈ Bg r, T.x p * oMass p = ∑ p ∈ Bg r, ∑ q ∈ Bg (r + 2), T.N p q := fun r => by
            refine Finset.sum_congr rfl fun p hp => ?_
            simp only [oMass, (Finset.mem_filter.mp hp).2, Finset.mul_sum, Macrostate.N]
            refine Finset.sum_congr rfl fun q _ => by ring
          simp_rw [hgrp_o, Fin.sum_univ_four]
          have h20 : ∑ p ∈ Bg 2, ∑ q ∈ Bg (2 + 2), T.N p q = O0 := by
            rw [show (2 + 2 : Fin 4) = 0 by decide, Finset.sum_comm]
            exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => T.N_symm q p
          have h31 : ∑ p ∈ Bg 3, ∑ q ∈ Bg (3 + 2), T.N p q = O1 := by
            rw [show (3 + 2 : Fin 4) = 1 by decide, Finset.sum_comm]
            exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => T.N_symm q p
          rw [h20, h31]; simp only [Fin.reduceAdd]; unfold O0 O1; ring
        calc ∑ r : Fin 4, (1 + max (wj (r + 1) / wj r) (wj (r + 3) / wj r)) * (Th ^ 2 * ∑ p ∈ Bg r, T.x p * oMass p)
            ≤ ∑ r : Fin 4, (1 + (cp.Rw : ℝ)) * (Th ^ 2 * ∑ p ∈ Bg r, T.x p * oMass p) := by
              refine Finset.sum_le_sum fun r _ => ?_
              have hle : max (wj (r + 1) / wj r) (wj (r + 3) / wj r) ≤ (cp.Rw : ℝ) :=
                max_le (hratio_Rw r (r + 1) (Or.inl rfl)) (hratio_Rw r (r + 3) (Or.inr rfl))
              have hnn : 0 ≤ Th ^ 2 * ∑ p ∈ Bg r, T.x p * oMass p :=
                mul_nonneg (sq_nonneg Th) (Finset.sum_nonneg fun p _ => mul_nonneg (T.hx_nonneg p)
                  (Finset.sum_nonneg fun q _ => mul_nonneg (T.hx_nonneg q) (T.hP_nonneg p q)))
              nlinarith only [hle, hnn]
          _ = (1 + (cp.Rw : ℝ)) * Th ^ 2 * ∑ r : Fin 4, ∑ p ∈ Bg r, T.x p * oMass p := by
              simp_rw [← mul_assoc, ← Finset.mul_sum]
          _ = (1 + (cp.Rw : ℝ)) * Th ^ 2 * (2 * O0 + 2 * O1) := by rw [hsum_o]
      linarith
    -- Now combine Ssame, -4 k A1, and +4 k (A1 - AP) on each Sj r!
    have hcoeff : ∀ r : Fin 4,
        (2 * (if r = 0 ∨ r = 2 then (k / b) ^ 2 + 2 else (k / a) ^ 2 + 2) * ns.X r -
         4 * k * (1 - ns.b - ns.X r - ns.X (r + 2)) +
         4 * k * ((1 + max (wj (r + 1) / wj r) (wj (r + 3) / wj r)) * Dj r)) ≤ -(cp.gB : ℝ) := by
      intro r
      have hmax_le : 4 * k * Dj r * max (wj (r + 1) / wj r) (wj (r + 3) / wj r) ≤
          Lval - (if r = 0 ∨ r = 2 then Aeven else Aodd) * ns.X r := by
        have hnn : 0 ≤ 4 * k * Dj r := mul_nonneg (by linarith [hSc.hk_pos]) (hDj_nn r)
        rw [mul_max_of_nonneg _ _ hnn]
        exact max_le (hDj_ratio r (r + 1) (Or.inl rfl)) (hDj_ratio r (r + 3) (Or.inr rfl))
      have hb_le : ns.b ≤ (np.beta : ℝ) := ns.hb_le
      have h1 : (2 * (if r = 0 ∨ r = 2 then (k / b) ^ 2 + 2 else (k / a) ^ 2 + 2) * ns.X r -
          4 * k * (1 - ns.b - ns.X r - ns.X (r + 2)) +
          4 * k * ((1 + max (wj (r + 1) / wj r) (wj (r + 3) / wj r)) * Dj r)) =
          (if r = 0 ∨ r = 2 then Aeven else Aodd) * ns.X r + Ccoef +
          4 * k * (ns.b - (np.beta : ℝ)) +
          4 * k * Dj r * max (wj (r + 1) / wj r) (wj (r + 3) / wj r) := by
        simp only [Aeven, Aodd, Ccoef, Dj]; split_ifs <;> ring
      rw [h1]
      have hkb : 4 * k * (ns.b - (np.beta : ℝ)) ≤ 0 := by nlinarith only [hSc.hk_pos, hb_le]
      simp only [Lval] at hmax_le
      linarith only [hmax_le, hkb]
    have hSj_nn : ∀ r : Fin 4, 0 ≤ Sj r := fun r => Finset.sum_nonneg fun p _ => mul_nonneg (T.hx_nonneg p) (sq_nonneg _)
    have hSsame_tot : ((k / b) ^ 2 + 2) * (Ssame 0 + Ssame 2) + ((k / a) ^ 2 + 2) * (Ssame 1 + Ssame 3) ≤
        ∑ r : Fin 4, 2 * (if r = 0 ∨ r = 2 then (k / b) ^ 2 + 2 else (k / a) ^ 2 + 2) * ns.X r * Sj r := by
      rw [Fin.sum_univ_four]
      simp only [true_or, or_true, Fin.reduceEq, or_self, ↓reduceIte]
      have h0 := hSsame_le 0; have h1 := hSsame_le 1; have h2 := hSsame_le 2; have h3 := hSsame_le 3
      have c0 : 0 ≤ (k / b) ^ 2 + 2 := by positivity
      have c1 : 0 ≤ (k / a) ^ 2 + 2 := by positivity
      nlinarith only [h0, h1, h2, h3, c0, c1]
    have hD2_eq : 4 * k * ((1 + (cp.Rw : ℝ)) * Th ^ 2 * (2 * O0 + 2 * O1)) = k * (1 + (cp.Rw : ℝ)) * D ^ 2 * (2 * O0 + 2 * O1) := by
      simp only [D]; ring
    have hsum_Sj : ∑ r : Fin 4,
        (2 * (if r = 0 ∨ r = 2 then (k / b) ^ 2 + 2 else (k / a) ^ 2 + 2) * ns.X r -
         4 * k * (1 - ns.b - ns.X r - ns.X (r + 2)) +
         4 * k * ((1 + max (wj (r + 1) / wj r) (wj (r + 3) / wj r)) * Dj r)) * Sj r ≤ -(cp.gB : ℝ) * ns.V := by
      rw [hV_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hcoeff r) (hSj_nn r)
    have hcomb_sum : (∑ r : Fin 4, 2 * (if r = 0 ∨ r = 2 then (k / b) ^ 2 + 2 else (k / a) ^ 2 + 2) * ns.X r * Sj r) -
        4 * k * (∑ r : Fin 4, (1 - ns.b - ns.X r - ns.X (r + 2)) * Sj r) +
        4 * k * (∑ r : Fin 4, ((1 + max (wj (r + 1) / wj r) (wj (r + 3) / wj r)) * Dj r) * Sj r) =
        ∑ r : Fin 4,
          (2 * (if r = 0 ∨ r = 2 then (k / b) ^ 2 + 2 else (k / a) ^ 2 + 2) * ns.X r -
           4 * k * (1 - ns.b - ns.X r - ns.X (r + 2)) +
           4 * k * ((1 + max (wj (r + 1) / wj r) (wj (r + 3) / wj r)) * Dj r)) * Sj r := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    have h4k_nn : 0 ≤ 4 * k := by linarith only [hSc.hk_pos]
    have hA1_m := mul_le_mul_of_nonneg_left hA1_ge h4k_nn
    have hmiss_m := mul_le_mul_of_nonneg_left hmiss_le h4k_nn
    linarith only [hSsame_tot, hA1_m, hmiss_m, hD2_eq, hsum_Sj, hcomb_sum]
  -- Step 8: Drop nonpositive opposite terms using hC.hopp_even and hC.hopp_odd!
  have hO0_nn : 0 ≤ O0 := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => T.N_nonneg p q
  have hO1_nn : 0 ≤ O1 := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => T.N_nonneg p q
  have hopp_drop : -(4 * a ^ 2 - (2 * a ^ 2 - 2 * a * ell0) * D ^ 2) * (2 * O0) -
      (4 * b ^ 2 - (2 * b ^ 2 - 2 * b * ell1) * D ^ 2) * (2 * O1) +
      k * (1 + (cp.Rw : ℝ)) * D ^ 2 * (2 * O0 + 2 * O1) ≤ 0 := by
    have he : 0 ≤ 4 * a ^ 2 - (2 * a ^ 2 - 2 * a * ell0) * D ^ 2 - k * (1 + (cp.Rw : ℝ)) * D ^ 2 := hC.hopp_even
    have ho : 0 ≤ 4 * b ^ 2 - (2 * b ^ 2 - 2 * b * ell1) * D ^ 2 - k * (1 + (cp.Rw : ℝ)) * D ^ 2 := hC.hopp_odd
    nlinarith only [he, ho, hO0_nn, hO1_nn]
  rw [hQBB_eq]
  simp only [cB]
  linarith only [hSame_le, hOpp_le, hAdj_le, hCY_bound, hopp_drop]

end KuramotoSync.NearMain
