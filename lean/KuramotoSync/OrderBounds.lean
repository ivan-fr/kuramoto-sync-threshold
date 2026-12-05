import KuramotoSync.Macrostate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Order Parameter Bounds (Lemma 3)

For every linearly stable macrostate `T` with `μ(T) ≥ u > 1/2` and `D4(T) > 0`:
1. `norm_rho1_le`: `‖ρ_1‖ ≤ 1 - u`.
2. `quartic_order_bound`: `(1 - 2 ‖ρ_1‖^2 + ‖ρ_2‖^2)^2 + 8 ‖ρ_1‖^2 (1 - ‖ρ_2‖) ≤ 16 (1 - u)^2`.
3. `linear_order_bound`: `2 ‖ρ_1‖^2 + (2 - 12 (1 - u)^2) ‖ρ_2‖^2 ≤ 16 (1 - u)^2 - 1`.
-/

open scoped BigOperators
open Complex

namespace KuramotoSync.OrderBounds

variable {m : ℕ}

/-- Every macrostate can be rotated so that `ρ_1` is real and nonnegative, equal to `‖ρ_1‖`. -/
lemma exists_rotate_rho1_nonneg (T : Macrostate m) :
    ∃ α : ℝ, (T.rotate α).rho 1 = (‖T.rho 1‖ : ℂ) := by
  by_cases h0 : T.rho 1 = 0
  · refine ⟨0, ?_⟩
    rw [Macrostate.rotate_rho, h0, mul_zero, norm_zero, Complex.ofReal_zero]
  · set α0 : ℝ := Complex.arg (T.rho 1)
    refine ⟨-α0, ?_⟩
    rw [Macrostate.rotate_rho]
    have hpol : (‖T.rho 1‖ : ℂ) * Complex.exp ((α0 : ℂ) * Complex.I) = T.rho 1 :=
      Complex.norm_mul_exp_arg_mul_I (T.rho 1)
    have hexp : Complex.exp (Complex.I * (((1 : ℤ) : ℝ) * (-α0 : ℝ))) *
        Complex.exp ((α0 : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      convert Complex.exp_zero using 2
      push_cast; ring
    conv_lhs => rw [← hpol]
    rw [mul_left_comm, hexp, mul_one]

/-- Identity `ρ_1 - c_a e^{i θ_a} = ∑_b x_b (1 - P_{ab}) e^{i θ_b}` at equilibrium (`F_a = 0`). -/
lemma rho1_sub_diagC_mul_exp (T : Macrostate m) {a : Fin m} (hFa : T.torque a = 0) :
    T.rho 1 - (T.diagC a : ℂ) * Complex.exp (Complex.I * (T.θ a : ℂ)) =
    ∑ b : Fin m, ((T.x b * (1 - T.P a b) : ℝ) : ℂ) * Complex.exp (Complex.I * (T.θ b : ℂ)) := by
  have h1 : (T.diagC a : ℂ) * Complex.exp (Complex.I * (T.θ a : ℂ)) =
      ∑ b : Fin m, ((T.x b * T.P a b : ℝ) : ℂ) * Complex.exp (Complex.I * (T.θ b : ℂ)) := by
    have hcf : ((T.diagC a : ℂ) - Complex.I * (T.torque a : ℂ)) =
        ∑ b : Fin m, ((T.x b * T.P a b : ℝ) : ℂ) * Complex.exp (Complex.I * ((T.θ b - T.θ a : ℝ) : ℂ)) := by
      unfold Macrostate.diagC Macrostate.torque
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hexp : Complex.exp (Complex.I * ((T.θ b : ℂ) - (T.θ a : ℂ))) =
          Complex.cos ((T.θ a : ℂ) - (T.θ b : ℂ)) - Complex.I * Complex.sin ((T.θ a : ℂ) - (T.θ b : ℂ)) := by
        have hba : Complex.I * ((T.θ b : ℂ) - (T.θ a : ℂ)) = ((T.θ b - T.θ a : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [hba, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        have hc : Real.cos (T.θ b - T.θ a) = Real.cos (T.θ a - T.θ b) := by
          rw [← Real.cos_neg]; congr 1; ring
        have hs : Real.sin (T.θ b - T.θ a) = -Real.sin (T.θ a - T.θ b) := by
          rw [← Real.sin_neg]; congr 1; ring
        rw [hc, hs, Complex.ofReal_cos, Complex.ofReal_neg, Complex.ofReal_sin]
        push_cast; ring
      rw [hexp]; ring
    rw [hFa, Complex.ofReal_zero, mul_zero, sub_zero] at hcf
    rw [hcf, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [h1]
  unfold Macrostate.rho
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Int.cast_one, one_mul]
  push_cast; ring

/-- Semicircle bound: if `T` is linearly stable with `u > 1/2` and `D4 T > 0`, then `‖ρ_1‖ ≤ 1 - u`. -/
theorem norm_rho1_le {u : ℝ} (hu : (1 / 2 : ℝ) < u) (T : Macrostate m)
    (hS : Macrostate.LinearlyStable u T) (hD4 : 0 < T.D4) :
    ‖T.rho 1‖ ≤ 1 - u := by
  obtain ⟨α, hα⟩ := exists_rotate_rho1_nonneg T
  let T' := T.rotate α
  have hS' : Macrostate.LinearlyStable u T' := T.rotate_linearlyStable hS α
  have hD4' : 0 < T'.D4 := by rw [T.rotate_D4]; exact hD4
  have hnorm_eq : ‖T'.rho 1‖ = ‖T.rho 1‖ := T.rotate_norm_rho α 1
  rw [← hnorm_eq]
  by_contra hgt
  push_neg at hgt
  -- Since T'.rho 1 = ‖T.rho 1‖ = ‖T'.rho 1‖ > 1 - u, every cluster has c_a cos θ'_a > 0, hence cos θ'_a > 0!
  have hcos_pos : ∀ a : Fin m, 0 < Real.cos (T'.θ a) := by
    intro a
    have hsub := rho1_sub_diagC_mul_exp T' (hS'.heq a)
    have hnorm_le : ‖T'.rho 1 - (T'.diagC a : ℂ) * Complex.exp (Complex.I * (T'.θ a : ℂ))‖ ≤ 1 - u := by
      rw [hsub]
      calc ‖∑ b : Fin m, ((T'.x b * (1 - T'.P a b) : ℝ) : ℂ) * Complex.exp (Complex.I * (T'.θ b : ℂ))‖
          ≤ ∑ b : Fin m, ‖((T'.x b * (1 - T'.P a b) : ℝ) : ℂ) * Complex.exp (Complex.I * (T'.θ b : ℂ))‖ :=
            norm_sum_le _ _
        _ = ∑ b : Fin m, T'.x b * (1 - T'.P a b) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
              (mul_nonneg (T'.hx_nonneg b) (sub_nonneg.mpr (T'.hP_le_one a b)))]
            rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        _ = 1 - T'.deg a := by
            unfold Macrostate.deg
            simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, T'.hx_sum]
        _ ≤ 1 - u := by linarith [hS'.hdeg a]
    have hre_le : (T'.rho 1 - (T'.diagC a : ℂ) * Complex.exp (Complex.I * (T'.θ a : ℂ))).re ≤ 1 - u :=
      le_trans (Complex.re_le_norm _) hnorm_le
    have hre_eq : (T'.rho 1 - (T'.diagC a : ℂ) * Complex.exp (Complex.I * (T'.θ a : ℂ))).re =
        ‖T'.rho 1‖ - T'.diagC a * Real.cos (T'.θ a) := by
      have hr : (T'.rho 1).re = ‖T'.rho 1‖ := by
        have h1 : T'.rho 1 = (‖T.rho 1‖ : ℂ) := hα
        rw [hnorm_eq, h1, Complex.ofReal_re]
      have hc : ((T'.diagC a : ℂ) * Complex.exp (Complex.I * (T'.θ a : ℂ))).re =
          T'.diagC a * Real.cos (T'.θ a) := by
        rw [mul_comm Complex.I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.exp_ofReal_mul_I_re]
      rw [Complex.sub_re, hr, hc]
    rw [hre_eq] at hre_le
    have hprod_pos : 0 < T'.diagC a * Real.cos (T'.θ a) := by linarith
    have hc_nonneg : 0 ≤ T'.diagC a := hS'.hdiag a
    nlinarith
  -- Fold every phase into (-π/2, π/2) via φ_a = arcsin (sin θ'_a)!
  let φ : Fin m → ℝ := fun a => Real.arcsin (Real.sin (T'.θ a))
  have hφ_sin : ∀ a, Real.sin (φ a) = Real.sin (T'.θ a) := fun a =>
    Real.sin_arcsin (Real.neg_one_le_sin _) (Real.sin_le_one _)
  have hφ_cos : ∀ a, Real.cos (φ a) = Real.cos (T'.θ a) := fun a => by
    rw [Real.cos_arcsin]
    have h1 : 1 - Real.sin (T'.θ a) ^ 2 = Real.cos (T'.θ a) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (T'.θ a)]
    rw [h1, Real.sqrt_sq (le_of_lt (hcos_pos a))]
  have hφ_lt : ∀ a, -(Real.pi / 2) < φ a ∧ φ a < Real.pi / 2 := fun a => by
    have hsin_lt : |Real.sin (T'.θ a)| < 1 := by
      have hsq : Real.sin (T'.θ a) ^ 2 < 1 := by
        nlinarith [Real.sin_sq_add_cos_sq (T'.θ a), hcos_pos a]
      rw [abs_lt]; constructor <;> nlinarith
    have h1 := (abs_lt.mp hsin_lt).1
    have h2 := (abs_lt.mp hsin_lt).2
    constructor
    · rw [← Real.arcsin_neg_one]
      exact Real.strictMonoOn_arcsin ⟨by norm_num, by norm_num⟩ ⟨le_of_lt h1, le_of_lt h2⟩ h1
    · rw [← Real.arcsin_one]
      exact Real.strictMonoOn_arcsin ⟨le_of_lt h1, le_of_lt h2⟩ ⟨by norm_num, by norm_num⟩ h2
  have hsin_diff : ∀ a b, Real.sin (T'.θ a - T'.θ b) = Real.sin (φ a - φ b) := fun a b => by
    rw [Real.sin_sub, Real.sin_sub, hφ_sin, hφ_cos, hφ_sin, hφ_cos]
  -- Nonempty Fin m since ∑ x_a = 1
  have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := T'.hx_sum
    rw [hemp, Finset.sum_empty] at this
    norm_num at this
  -- Let M = max_a φ a and S = {a | φ a = M}
  let M : ℝ := Finset.univ.sup' hm_ne φ
  have hle_M : ∀ a, φ a ≤ M := fun a => Finset.le_sup' φ (Finset.mem_univ a)
  obtain ⟨aM, _, haM⟩ := Finset.exists_mem_eq_sup' hm_ne φ
  -- Every a with φ a = M has P'_{ab} = 0 for all b with φ b < M
  have hzero_out : ∀ a b : Fin m, φ a = M → φ b < M → T'.P a b = 0 := by
    intro a b ha hb
    have hF := hS'.heq a
    unfold Macrostate.torque at hF
    have hnn : ∀ c ∈ (Finset.univ : Finset (Fin m)),
        0 ≤ T'.x c * T'.P a c * Real.sin (T'.θ a - T'.θ c) := by
      intro c _
      rw [hsin_diff]
      have hge0 : 0 ≤ φ a - φ c := by linarith [hle_M c]
      have hltpi : φ a - φ c < Real.pi := by linarith [(hφ_lt a).2, (hφ_lt c).1]
      exact mul_nonneg (mul_nonneg (T'.hx_nonneg c) (T'.hP_nonneg a c))
        (Real.sin_nonneg_of_nonneg_of_le_pi hge0 (le_of_lt hltpi))
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hF b (Finset.mem_univ b)
    rw [hsin_diff] at hterm0
    have hsin_pos : 0 < Real.sin (φ a - φ b) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [(hφ_lt a).2, (hφ_lt b).1])
    rcases mul_eq_zero.mp hterm0 with hxp | hs
    · rcases mul_eq_zero.mp hxp with hx0 | hp0
      · exact absurd hx0 (ne_of_gt (T'.hx_pos b))
      · exact hp0
    · exact absurd hs (ne_of_gt hsin_pos)
  -- Hence EVERY b has φ b = M! (Otherwise both {φ = M} and {φ < M} have mass ≥ u > 1/2!)
  have hall_eq : ∀ b : Fin m, φ b = M := by
    intro b
    by_contra hne
    have hlt : φ b < M := lt_of_le_of_ne (hle_M b) hne
    classical
    let S : Finset (Fin m) := Finset.univ.filter fun c => φ c = M
    have hmass_S : u ≤ ∑ c ∈ S, T'.x c := by
      calc u ≤ T'.deg aM := hS'.hdeg aM
        _ = ∑ c : Fin m, T'.x c * T'.P aM c := rfl
        _ = ∑ c ∈ S, T'.x c * T'.P aM c := by
            symm; refine Finset.sum_subset (Finset.subset_univ S) fun c _ hc => ?_
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc
            rw [hzero_out aM c haM.symm (lt_of_le_of_ne (hle_M c) hc), mul_zero]
        _ ≤ ∑ c ∈ S, T'.x c := Finset.sum_le_sum fun c _ => by
            nlinarith [T'.hx_nonneg c, T'.hP_le_one aM c]
    have hmass_Sc : u ≤ ∑ c ∈ Sᶜ, T'.x c := by
      calc u ≤ T'.deg b := hS'.hdeg b
        _ = ∑ c : Fin m, T'.x c * T'.P b c := rfl
        _ = ∑ c ∈ Sᶜ, T'.x c * T'.P b c := by
            symm; refine Finset.sum_subset (Finset.subset_univ Sᶜ) fun c _ hc => ?_
            rw [Finset.mem_compl, not_not] at hc
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc
            rw [T'.hP_symm b c, hzero_out c b hc hlt, mul_zero]
        _ ≤ ∑ c ∈ Sᶜ, T'.x c := Finset.sum_le_sum fun c _ => by
            nlinarith [T'.hx_nonneg c, T'.hP_le_one b c]
    have htot : (∑ c ∈ S, T'.x c) + (∑ c ∈ Sᶜ, T'.x c) = 1 := by
      rw [Finset.sum_add_sum_compl, T'.hx_sum]
    linarith
  -- All φ b = M => all e^{i θ'_b} = e^{i M} => ‖ρ_4(T')‖ = 1 => D4(T') = 0, contradiction!
  have hexp_eq : ∀ b : Fin m, Complex.exp (Complex.I * ((4 : ℝ) * T'.θ b)) =
      Complex.exp (Complex.I * ((4 : ℝ) * M)) := by
    intro b
    have h1 : Complex.exp (Complex.I * (T'.θ b : ℂ)) = Complex.exp (Complex.I * (M : ℂ)) := by
      rw [mul_comm Complex.I, mul_comm Complex.I, Complex.exp_mul_I, Complex.exp_mul_I]
      have hc : Real.cos (T'.θ b) = Real.cos M := by rw [← hφ_cos b, hall_eq b]
      have hs : Real.sin (T'.θ b) = Real.sin M := by rw [← hφ_sin b, hall_eq b]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
    have h4 : Complex.exp (Complex.I * ((4 : ℝ) * T'.θ b)) =
        (Complex.exp (Complex.I * (T'.θ b : ℂ))) ^ 4 := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have h4M : Complex.exp (Complex.I * ((4 : ℝ) * M)) =
        (Complex.exp (Complex.I * (M : ℂ))) ^ 4 := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [h4, h1, ← h4M]
  have hrho4 : ‖T'.rho 4‖ = 1 := by
    unfold Macrostate.rho
    have hsum : (∑ a : Fin m, (T'.x a : ℂ) * Complex.exp (Complex.I * (((4 : ℤ) : ℝ) * T'.θ a))) =
        Complex.exp (Complex.I * ((4 : ℝ) * M)) := by
      have hrew : ∀ a : Fin m, (T'.x a : ℂ) * Complex.exp (Complex.I * (((4 : ℤ) : ℝ) * T'.θ a)) =
          (T'.x a : ℂ) * Complex.exp (Complex.I * ((4 : ℝ) * M)) := fun a => by
        simp only [Int.cast_ofNat]; rw [hexp_eq a]
      simp_rw [hrew, ← Finset.sum_mul]
      have hx1 : (∑ a : Fin m, (T'.x a : ℂ)) = 1 := by
        exact_mod_cast T'.hx_sum
      rw [hx1, one_mul]
    rw [hsum]
    have h1 : Complex.I * ((4 : ℝ) * (M : ℂ)) = ((4 * M : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, Complex.norm_exp_ofReal_mul_I]
  unfold Macrostate.D4 at hD4'
  rw [hrho4, one_pow, sub_self] at hD4'
  linarith

/-- Helper: `∑_{a,b} x_a x_b cos(k(θ_a - θ_b)) = ‖ρ_k‖^2`. -/
lemma sum_cos_eq_norm_rho_sq (T : Macrostate m) (k : ℤ) :
    ∑ a : Fin m, ∑ b : Fin m, T.x a * T.x b * Real.cos ((k : ℝ) * (T.θ a - T.θ b)) = ‖T.rho k‖ ^ 2 := by
  have hns : (‖T.rho k‖ ^ 2 : ℝ) = (T.rho k * starRingEnd ℂ (T.rho k)).re := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hns]
  unfold Macrostate.rho
  rw [map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ (Complex.I * ((k : ℝ) * (T.θ b : ℂ))) =
      -(Complex.I * ((k : ℝ) * (T.θ b : ℂ))) := by
    simp [map_mul, Complex.conj_I]
  rw [hconj]
  have hprod : ((T.x a : ℂ) * Complex.exp (Complex.I * ((k : ℝ) * T.θ a))) *
      ((T.x b : ℂ) * Complex.exp (-(Complex.I * ((k : ℝ) * T.θ b)))) =
      ((T.x a * T.x b : ℝ) : ℂ) * Complex.exp ((((k : ℝ) * (T.θ a - T.θ b) : ℝ) : ℂ) * Complex.I) := by
    have hmul : Complex.exp (Complex.I * ((k : ℝ) * T.θ a)) *
        Complex.exp (-(Complex.I * ((k : ℝ) * T.θ b))) =
        Complex.exp ((((k : ℝ) * (T.θ a - T.θ b) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc ((T.x a : ℂ) * Complex.exp (Complex.I * ((k : ℝ) * T.θ a))) *
          ((T.x b : ℂ) * Complex.exp (-(Complex.I * ((k : ℝ) * T.θ b))))
        = ((T.x a * T.x b : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((k : ℝ) * T.θ a)) *
           Complex.exp (-(Complex.I * ((k : ℝ) * T.θ b)))) := by push_cast; ring
      _ = _ := by rw [hmul]
  rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]

/-- Quartic order bound (O'Keeffe Appendix C, Eq. (C3)):
`(1 - 2 p + q)^2 + 8 p (1 - y) ≤ 16 (1 - u)^2` where `p = ‖ρ_1‖^2`, `y = ‖ρ_2‖`, `q = y^2`. -/
theorem quartic_order_bound {u : ℝ} (hu : (1 / 2 : ℝ) < u) (T : Macrostate m)
    (hS : Macrostate.LinearlyStable u T) (hD4 : 0 < T.D4) :
    (1 - 2 * ‖T.rho 1‖ ^ 2 + ‖T.rho 2‖ ^ 2) ^ 2 +
      8 * ‖T.rho 1‖ ^ 2 * (1 - ‖T.rho 2‖) ≤ 16 * (1 - u) ^ 2 := by
  obtain ⟨α, hα⟩ := exists_rotate_rho1_nonneg T
  let T' := T.rotate α
  have hS' : Macrostate.LinearlyStable u T' := T.rotate_linearlyStable hS α
  have hD4' : 0 < T'.D4 := by rw [T.rotate_D4]; exact hD4
  have hr1 : ‖T'.rho 1‖ = ‖T.rho 1‖ := T.rotate_norm_rho α 1
  have hr2 : ‖T'.rho 2‖ = ‖T.rho 2‖ := T.rotate_norm_rho α 2
  rw [← hr1, ← hr2]
  let a0 : ℝ := 1 - u
  let r : ℝ := ‖T'.rho 1‖
  let p : ℝ := r ^ 2
  let y : ℝ := ‖T'.rho 2‖
  let q : ℝ := y ^ 2
  have ha0_lt : a0 < 1 / 2 := by linarith
  have hr_le : r ≤ a0 := norm_rho1_le hu T' hS' hD4'
  have hr_nn : 0 ≤ r := norm_nonneg _
  have hp_le : p ≤ a0 ^ 2 := by nlinarith
  -- Step 1: Testing Q on f a = exp(I * θ'_a) gives 0 ≤ ∑ N_{ab} (t_{ab} - t_{ab}^2)
  have hQ_pos : 0 ≤ ∑ a : Fin m, ∑ b : Fin m,
      T'.N a b * (Real.cos (T'.θ a - T'.θ b) - Real.cos (T'.θ a - T'.θ b) ^ 2) := by
    let f : Fin m → ℂ := fun a => Complex.exp (Complex.I * (T'.θ a : ℂ))
    have hQ := hS'.hhess f
    have hrew : T'.hessQ f = 2 * ∑ a : Fin m, ∑ b : Fin m,
        T'.N a b * (Real.cos (T'.θ a - T'.θ b) - Real.cos (T'.θ a - T'.θ b) ^ 2) := by
      unfold Macrostate.hessQ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hnorm : ‖f a - f b‖ ^ 2 = 2 * (1 - Real.cos (T'.θ a - T'.θ b)) := by
        simp only [f]
        have hns := Complex.normSq_sub (Complex.exp (Complex.I * (T'.θ a : ℂ)))
          (Complex.exp (Complex.I * (T'.θ b : ℂ)))
        rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hns
        have ha1 : ‖Complex.exp (Complex.I * (T'.θ a : ℂ))‖ = 1 := by
          rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
        have hb1 : ‖Complex.exp (Complex.I * (T'.θ b : ℂ))‖ = 1 := by
          rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
        have hre : (Complex.exp (Complex.I * (T'.θ a : ℂ)) *
            starRingEnd ℂ (Complex.exp (Complex.I * (T'.θ b : ℂ)))).re = Real.cos (T'.θ a - T'.θ b) := by
          rw [← Complex.exp_conj]
          have hc : starRingEnd ℂ (Complex.I * (T'.θ b : ℂ)) = -(Complex.I * (T'.θ b : ℂ)) := by
            simp [map_mul, Complex.conj_I]
          rw [hc, ← Complex.exp_add]
          have harg : Complex.I * (T'.θ a : ℂ) + -(Complex.I * (T'.θ b : ℂ)) =
              ((T'.θ a - T'.θ b : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [harg, Complex.exp_ofReal_mul_I_re]
        rw [ha1, hb1, hre] at hns
        linarith
      rw [hnorm]; ring
    linarith
  -- Step 2: Complete-pair identity ∑ x_a x_b (t_{ab} - t_{ab}^2) = p - (1 + q)/2
  have hcomp : ∑ a : Fin m, ∑ b : Fin m,
      T'.x a * T'.x b * (Real.cos (T'.θ a - T'.θ b) - Real.cos (T'.θ a - T'.θ b) ^ 2) =
      p - (1 + q) / 2 := by
    have h1 : ∑ a : Fin m, ∑ b : Fin m, T'.x a * T'.x b * Real.cos (T'.θ a - T'.θ b) = p := by
      simpa [p, r] using sum_cos_eq_norm_rho_sq T' 1
    have h2 : ∑ a : Fin m, ∑ b : Fin m, T'.x a * T'.x b * Real.cos (T'.θ a - T'.θ b) ^ 2 = (1 + q) / 2 := by
      have hsq : ∀ a b : Fin m, Real.cos (T'.θ a - T'.θ b) ^ 2 =
          (1 + Real.cos ((2 : ℤ) * (T'.θ a - T'.θ b))) / 2 := fun a b => by
        simp only [Int.cast_ofNat]
        have := Real.cos_two_mul (T'.θ a - T'.θ b)
        linarith
      simp_rw [hsq]
      have hsplit : ∑ a : Fin m, ∑ b : Fin m, T'.x a * T'.x b * ((1 + Real.cos ((2 : ℤ) * (T'.θ a - T'.θ b))) / 2) =
          (1 / 2 : ℝ) * (∑ a : Fin m, ∑ b : Fin m, T'.x a * T'.x b) +
          (1 / 2 : ℝ) * (∑ a : Fin m, ∑ b : Fin m, T'.x a * T'.x b * Real.cos ((2 : ℤ) * (T'.θ a - T'.θ b))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hsplit, sum_cos_eq_norm_rho_sq T' 2]
      have hxx : ∑ a : Fin m, ∑ b : Fin m, T'.x a * T'.x b = 1 := by
        simp_rw [← Finset.mul_sum, T'.hx_sum, mul_one, T'.hx_sum]
      rw [hxx]; simp only [q, y]; ring
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith
  -- Step 3: Missing-edge bound (C1): ∑ x_a x_b (1 - P_{ab}) (t - t^2) ≤ p - (1+q)/2
  have hC1 : ∑ a : Fin m, ∑ b : Fin m,
      T'.x a * T'.x b * (1 - T'.P a b) * (Real.cos (T'.θ a - T'.θ b) - Real.cos (T'.θ a - T'.θ b) ^ 2) ≤
      p - (1 + q) / 2 := by
    have hdiff : (∑ a : Fin m, ∑ b : Fin m,
        T'.x a * T'.x b * (1 - T'.P a b) * (Real.cos (T'.θ a - T'.θ b) - Real.cos (T'.θ a - T'.θ b) ^ 2)) =
        (∑ a : Fin m, ∑ b : Fin m, T'.x a * T'.x b * (Real.cos (T'.θ a - T'.θ b) - Real.cos (T'.θ a - T'.θ b) ^ 2)) -
        (∑ a : Fin m, ∑ b : Fin m, T'.N a b * (Real.cos (T'.θ a - T'.θ b) - Real.cos (T'.θ a - T'.θ b) ^ 2)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => by unfold Macrostate.N; ring
    linarith
  -- Step 4: Bound S_a = ∑_b x_b (1 - P_{ab}) |cos(θ'_a - θ'_b)| via Cauchy-Schwarz (C2)!
  let S : Fin m → ℝ := fun a => ∑ b : Fin m, T'.x b * (1 - T'.P a b) * |Real.cos (T'.θ a - T'.θ b)|
  have hSa_sq : ∀ a : Fin m, S a ^ 2 ≤ a0 ^ 2 - p * Real.sin (T'.θ a) ^ 2 := by
    intro a
    let w : Fin m → ℝ := fun b => T'.x b * (1 - T'.P a b)
    have hw_nn : ∀ b, 0 ≤ w b := fun b => mul_nonneg (T'.hx_nonneg b) (sub_nonneg.mpr (T'.hP_le_one a b))
    let qa : ℝ := ∑ b : Fin m, w b
    have hqa_le : qa ≤ a0 := by
      have h1 : qa = 1 - T'.deg a := by
        unfold qa w Macrostate.deg
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, T'.hx_sum]
      linarith [hS'.hdeg a]
    have hqa_nn : 0 ≤ qa := Finset.sum_nonneg fun b _ => hw_nn b
    -- Equilibrium identity in rotated frame: ∑ w_b sin(θ'_a - θ'_b) = r * sin(θ'_a)
    have hsin_eq : ∑ b : Fin m, w b * Real.sin (T'.θ a - T'.θ b) = r * Real.sin (T'.θ a) := by
      have hsum_sin0 : ∑ b : Fin m, T'.x b * Real.sin (T'.θ b) = 0 := by
        have him : (T'.rho 1).im = 0 := by
          rw [show T'.rho 1 = (‖T.rho 1‖ : ℂ) from hα, Complex.ofReal_im]
        unfold Macrostate.rho at him
        rw [Complex.im_sum] at him
        convert him using 1
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Int.cast_one, one_mul, Complex.ofReal_one, mul_comm Complex.I]
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
      have hsum_cos : ∑ b : Fin m, T'.x b * Real.cos (T'.θ b) = r := by
        have hre : (T'.rho 1).re = r := by
          rw [show T'.rho 1 = (‖T.rho 1‖ : ℂ) from hα, Complex.ofReal_re, ← hr1]
        unfold Macrostate.rho at hre
        rw [Complex.re_sum] at hre
        convert hre using 1
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Int.cast_one, one_mul, Complex.ofReal_one, mul_comm Complex.I]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
      have hfull : ∑ b : Fin m, T'.x b * Real.sin (T'.θ a - T'.θ b) = r * Real.sin (T'.θ a) := by
        have hexp : ∀ b : Fin m, T'.x b * Real.sin (T'.θ a - T'.θ b) =
            Real.sin (T'.θ a) * (T'.x b * Real.cos (T'.θ b)) -
            Real.cos (T'.θ a) * (T'.x b * Real.sin (T'.θ b)) := fun b => by
          rw [Real.sin_sub]; ring
        simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_cos, hsum_sin0]
        ring
      have hdiff : ∑ b : Fin m, w b * Real.sin (T'.θ a - T'.θ b) =
          (∑ b : Fin m, T'.x b * Real.sin (T'.θ a - T'.θ b)) - T'.torque a := by
        unfold w Macrostate.torque
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hdiff, hfull, hS'.heq a, sub_zero]
    -- CS #1: (r sin θ'_a)^2 ≤ qa * ∑ w_b sin^2(θ'_a - θ'_b)
    have hcs1 : p * Real.sin (T'.θ a) ^ 2 ≤ qa * ∑ b : Fin m, w b * Real.sin (T'.θ a - T'.θ b) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
        (fun b => Real.sqrt (w b)) (fun b => Real.sqrt (w b) * Real.sin (T'.θ a - T'.θ b))
      have hlhs : (∑ b : Fin m, Real.sqrt (w b) * (Real.sqrt (w b) * Real.sin (T'.θ a - T'.θ b))) =
          r * Real.sin (T'.θ a) := by
        rw [← hsin_eq]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (hw_nn b)]
      have hr1' : (∑ b : Fin m, Real.sqrt (w b) ^ 2) = qa := by
        refine Finset.sum_congr rfl fun b _ => Real.sq_sqrt (hw_nn b)
      have hr2' : (∑ b : Fin m, (Real.sqrt (w b) * Real.sin (T'.θ a - T'.θ b)) ^ 2) =
          ∑ b : Fin m, w b * Real.sin (T'.θ a - T'.θ b) ^ 2 := by
        refine Finset.sum_congr rfl fun b _ => by rw [mul_pow, Real.sq_sqrt (hw_nn b)]
      rw [hlhs, hr1', hr2'] at h
      calc p * Real.sin (T'.θ a) ^ 2 = (r * Real.sin (T'.θ a)) ^ 2 := by simp only [p]; ring
        _ ≤ _ := h
    -- CS #2: S a ^ 2 ≤ qa * ∑ w_b cos^2(θ'_a - θ'_b)
    have hcs2 : S a ^ 2 ≤ qa * ∑ b : Fin m, w b * Real.cos (T'.θ a - T'.θ b) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
        (fun b => Real.sqrt (w b)) (fun b => Real.sqrt (w b) * |Real.cos (T'.θ a - T'.θ b)|)
      have hlhs : (∑ b : Fin m, Real.sqrt (w b) * (Real.sqrt (w b) * |Real.cos (T'.θ a - T'.θ b)|)) = S a := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (hw_nn b)]
      have hr1' : (∑ b : Fin m, Real.sqrt (w b) ^ 2) = qa :=
        Finset.sum_congr rfl fun b _ => Real.sq_sqrt (hw_nn b)
      have hr2' : (∑ b : Fin m, (Real.sqrt (w b) * |Real.cos (T'.θ a - T'.θ b)|) ^ 2) =
          ∑ b : Fin m, w b * Real.cos (T'.θ a - T'.θ b) ^ 2 := by
        refine Finset.sum_congr rfl fun b _ => by rw [mul_pow, Real.sq_sqrt (hw_nn b), sq_abs]
      rw [hlhs, hr1', hr2'] at h; exact h
    have hpyth : (∑ b : Fin m, w b * Real.cos (T'.θ a - T'.θ b) ^ 2) +
        (∑ b : Fin m, w b * Real.sin (T'.θ a - T'.θ b) ^ 2) = qa := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by
        rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    nlinarith
  -- Step 5: CS #3 on (∑ x_a S_a)^2 ≤ ∑ x_a S_a^2 ≤ a0^2 - p*(1 - y)/2
  have hsumS_sq : (∑ a : Fin m, T'.x a * S a) ^ 2 ≤ a0 ^ 2 - p * (1 - y) / 2 := by
    have hcs3 : (∑ a : Fin m, T'.x a * S a) ^ 2 ≤ ∑ a : Fin m, T'.x a * S a ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
        (fun a => Real.sqrt (T'.x a)) (fun a => Real.sqrt (T'.x a) * S a)
      have hlhs : (∑ a : Fin m, Real.sqrt (T'.x a) * (Real.sqrt (T'.x a) * S a)) =
          ∑ a : Fin m, T'.x a * S a := by
        refine Finset.sum_congr rfl fun a _ => by rw [← mul_assoc, Real.mul_self_sqrt (T'.hx_nonneg a)]
      have hr1' : (∑ a : Fin m, Real.sqrt (T'.x a) ^ 2) = 1 := by
        calc (∑ a : Fin m, Real.sqrt (T'.x a) ^ 2) = ∑ a : Fin m, T'.x a :=
              Finset.sum_congr rfl fun a _ => Real.sq_sqrt (T'.hx_nonneg a)
          _ = 1 := T'.hx_sum
      have hr2' : (∑ a : Fin m, (Real.sqrt (T'.x a) * S a) ^ 2) = ∑ a : Fin m, T'.x a * S a ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => by rw [mul_pow, Real.sq_sqrt (T'.hx_nonneg a)]
      rw [hlhs, hr1', hr2', one_mul] at h; exact h
    have hsin2 : ∑ a : Fin m, T'.x a * Real.sin (T'.θ a) ^ 2 = (1 - (T'.rho 2).re) / 2 := by
      have hre2 : (T'.rho 2).re = ∑ a : Fin m, T'.x a * Real.cos (2 * T'.θ a) := by
        unfold Macrostate.rho
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Int.cast_ofNat]
        have h1 : Complex.I * ((2 : ℝ) * (T'.θ a : ℂ)) = ((2 * T'.θ a : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
      rw [hre2]
      have hident : ∀ a : Fin m, T'.x a * Real.sin (T'.θ a) ^ 2 =
          (T'.x a - T'.x a * Real.cos (2 * T'.θ a)) / 2 := fun a => by
        have := Real.cos_two_mul (T'.θ a)
        have hsc := Real.sin_sq_add_cos_sq (T'.θ a)
        have h1 : Real.sin (T'.θ a) ^ 2 = (1 - Real.cos (2 * T'.θ a)) / 2 := by linarith
        rw [h1]; ring
      simp_rw [hident, ← Finset.sum_div, Finset.sum_sub_distrib, T'.hx_sum]
    have hre_le_y : (T'.rho 2).re ≤ y := Complex.re_le_norm (T'.rho 2)
    have hsum_le : ∑ a : Fin m, T'.x a * S a ^ 2 ≤ ∑ a : Fin m, T'.x a * (a0 ^ 2 - p * Real.sin (T'.θ a) ^ 2) :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hSa_sq a) (T'.hx_nonneg a)
    have hrhs_eq : ∑ a : Fin m, T'.x a * (a0 ^ 2 - p * Real.sin (T'.θ a) ^ 2) =
        a0 ^ 2 - p * ((1 - (T'.rho 2).re) / 2) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, T'.hx_sum, one_mul]
      have hfac : ∑ a : Fin m, T'.x a * (p * Real.sin (T'.θ a) ^ 2) =
          p * ∑ a : Fin m, T'.x a * Real.sin (T'.θ a) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [hfac, hsin2]
    have hp_nn : 0 ≤ p := sq_nonneg r
    nlinarith
  -- Step 6: Since t - t^2 ≥ -2|t| on [-1, 1], 1 - 2p + q ≤ 4 ∑ x_a S_a!
  have hlin : 1 - 2 * p + q ≤ 4 * ∑ a : Fin m, T'.x a * S a := by
    have hpt : ∀ t : ℝ, -1 ≤ t → t ≤ 1 → -2 * |t| ≤ t - t ^ 2 := by
      intro t ht1 ht2
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]; nlinarith
      · rw [abs_of_nonpos ht]; nlinarith
    have hlow : -2 * ∑ a : Fin m, T'.x a * S a ≤
        ∑ a : Fin m, ∑ b : Fin m,
          T'.x a * T'.x b * (1 - T'.P a b) * (Real.cos (T'.θ a - T'.θ b) - Real.cos (T'.θ a - T'.θ b) ^ 2) := by
      have hrew : -2 * ∑ a : Fin m, T'.x a * S a =
          ∑ a : Fin m, ∑ b : Fin m,
            T'.x a * T'.x b * (1 - T'.P a b) * (-2 * |Real.cos (T'.θ a - T'.θ b)|) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [S, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hrew]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      exact mul_le_mul_of_nonneg_left
        (hpt _ (Real.neg_one_le_cos _) (Real.cos_le_one _))
        (mul_nonneg (mul_nonneg (T'.hx_nonneg a) (T'.hx_nonneg b)) (sub_nonneg.mpr (T'.hP_le_one a b)))
    linarith
  -- Step 7: 0 ≤ 1 - 2p + q (since p ≤ a0^2 < 1/4), so squaring gives (1 - 2p + q)^2 ≤ 16 (a0^2 - p(1-y)/2)!
  have hpos_lhs : 0 ≤ 1 - 2 * p + q := by nlinarith [sq_nonneg y]
  nlinarith

/-- Weakened polynomial quartic `C3_sq` using any upper cap `h2` on `‖ρ_2‖`. -/
theorem quartic_C3_sq {u h2 : ℝ} (hu : (1 / 2 : ℝ) < u) (T : Macrostate m)
    (hS : Macrostate.LinearlyStable u T) (hD4 : 0 < T.D4) (hh2 : ‖T.rho 2‖ ≤ h2) :
    0 ≤ (16 * (1 - u) ^ 2 - 1) + (4 - 8 * (1 - h2)) * ‖T.rho 1‖ ^ 2 - 2 * ‖T.rho 2‖ ^ 2
      - 4 * (‖T.rho 1‖ ^ 2) ^ 2 + 4 * ‖T.rho 1‖ ^ 2 * ‖T.rho 2‖ ^ 2 - (‖T.rho 2‖ ^ 2) ^ 2 := by
  have hq := quartic_order_bound hu T hS hD4
  have hp_nn : 0 ≤ ‖T.rho 1‖ ^ 2 := sq_nonneg _
  nlinarith

/-- Linear order bound (O'Keeffe Lemma 3, Eq. (A3)):
`2 ‖ρ_1‖^2 + (2 - 12 (1 - u)^2) ‖ρ_2‖^2 ≤ 16 (1 - u)^2 - 1`. -/
theorem linear_order_bound {u : ℝ} (hu : (1 / 2 : ℝ) < u) (T : Macrostate m)
    (hS : Macrostate.LinearlyStable u T) (hD4 : 0 < T.D4) :
    2 * ‖T.rho 1‖ ^ 2 + (2 - 12 * (1 - u) ^ 2) * ‖T.rho 2‖ ^ 2 ≤ 16 * (1 - u) ^ 2 - 1 := by
  have hq := quartic_order_bound hu T hS hD4
  have hr1 := norm_rho1_le hu T hS hD4
  have hp_le : ‖T.rho 1‖ ^ 2 ≤ (1 - u) ^ 2 := by nlinarith [norm_nonneg (T.rho 1)]
  have hp_nn : 0 ≤ ‖T.rho 1‖ ^ 2 := sq_nonneg _
  have hq_nn : 0 ≤ ‖T.rho 2‖ ^ 2 := sq_nonneg _
  -- 8*y ≤ 2 + 8*y^2 since 8*(y - 1/2)^2 ≥ 0
  have hy8 : 8 * ‖T.rho 2‖ ≤ 2 + 8 * ‖T.rho 2‖ ^ 2 := by nlinarith [sq_nonneg (‖T.rho 2‖ - 1 / 2)]
  nlinarith [sq_nonneg (‖T.rho 1‖ ^ 2), sq_nonneg (‖T.rho 2‖ ^ 2)]

end KuramotoSync.OrderBounds
