import KuramotoSync.OrderBounds
import KuramotoSync.NearChecker
import Mathlib.Tactic

/-!
# Near-Region Part 1: Gauge Centering, Opposite Mass, Universal Coarse Floor, Bootstrap & Opposite-Cut

Given a `LinearlyStable μ T` macrostate with `0 < D4 T ≤ Δ` and `checkNearScalars np = true`,
this module constructs the rotated & centered near-square decomposition:
- Four main corner clusters `B_0, B_1, B_2, B_3` (`|u_a| ≤ h`) and stray set `E = Bᶜ`,
- Centered offsets `t_a = u_a - ū` (`∑_B x_a t_a = 0`, `|t_a| ≤ Θ = h + α`, `V = ∑_B x_a t_a^2 ≤ Φ`),
- Stray mass `b ≤ β`, opposite mass `O ≤ O*`,
- Our **Universal 4-Line Coarse Floor** `m_0 ≤ X_j`,
- 4-step bootstrap `m_3 ≤ X_j ≤ M`,
- Our **Exact Monotone Opposite-Cut Inequality** `X_j (μ - X_j) ≤ X_{j+2}(1 - X_j - X_{j+2}) + ε_opp`.
-/

open scoped BigOperators
open Complex

namespace KuramotoSync.NearBase

/-- Unpacked real scalar inequalities proved automatically from `checkNearScalars np = true`. -/
structure ValidNearScalars (np : NearChecker.NearParams) : Prop where
  hmu_gt : (1 / 2 : ℝ) < (np.mu : ℝ)
  hmu_lt : (np.mu : ℝ) < 1
  hDelta_pos : (0 : ℝ) < (np.Delta : ℝ)
  hDelta_lt : (np.Delta : ℝ) < 1
  hh_pos : (0 : ℝ) < (np.h : ℝ)
  h2h_lt : 2 * (np.h : ℝ) < (NearChecker.pi4UpQ : ℝ)
  hk_pos : (0 : ℝ) < (np.k : ℝ)
  hSstar_pos : (0 : ℝ) < (np.Sstar : ℝ)
  h2Sstar_lt : 2 * (np.Sstar : ℝ) < 1
  hSstar_sq : (1 - 2 * (np.Sstar : ℝ)) ^ 2 ≤ 1 - (np.Delta : ℝ)
  hs2h_pos : (0 : ℝ) < TrigBounds.s7 (2 * (np.h : ℝ))
  hbeta_nn : (0 : ℝ) ≤ (np.beta : ℝ)
  hbeta_lt : (np.beta : ℝ) < 1
  hbeta_bnd : (np.Sstar : ℝ) ≤ (np.beta : ℝ) * TrigBounds.s7 (2 * (np.h : ℝ)) ^ 2
  hPhi_nn : (0 : ℝ) ≤ (np.Phi : ℝ)
  hPhi_bnd : (np.h : ℝ) ^ 2 * (np.Sstar : ℝ) ≤ (np.Phi : ℝ) * TrigBounds.s7 (2 * (np.h : ℝ)) ^ 2
  halpha_nn : (0 : ℝ) ≤ (np.alpha : ℝ)
  halpha_bnd : (np.Phi : ℝ) ≤ (np.alpha : ℝ) ^ 2 * (1 - (np.beta : ℝ))
  h2a_lt_h : 2 * (np.alpha : ℝ) < (np.h : ℝ)
  h2Th2 : 2 * ((np.h : ℝ) + (np.alpha : ℝ)) ^ 2 < 1
  h1_2h2 : 0 < 1 - 2 * (np.h : ℝ) ^ 2
  hOstar_bnd : (1 + (2 / 3 : ℝ) * (np.h : ℝ)) * (np.Phi : ℝ) + ((np.h : ℝ) + 1 / 2) * (np.beta : ℝ) ≤
      (np.Ostar : ℝ) * (1 - 2 * (np.h : ℝ) ^ 2)
  hOstar_nn : (0 : ℝ) ≤ (np.Ostar : ℝ)
  hA0_pos : (0 : ℝ) < 2 - 12 * (1 - (np.mu : ℝ)) ^ 2
  hB0_pos : (0 : ℝ) < 16 * (1 - (np.mu : ℝ)) ^ 2 - 1
  hh2_pos : (0 : ℝ) < (np.h2Cap : ℝ)
  hh2_bnd : 16 * (1 - (np.mu : ℝ)) ^ 2 - 1 ≤ (2 - 12 * (1 - (np.mu : ℝ)) ^ 2) * (np.h2Cap : ℝ) ^ 2
  hRcoarse_pos : (0 : ℝ) < (np.mu : ℝ) * (1 - (np.beta : ℝ)) -
      (1 / 4 + (1 - (np.mu : ℝ)) / 2 + (np.h2Cap : ℝ) / 4 + (np.alpha : ℝ) + (np.beta : ℝ)) -
      16 * ((np.Phi : ℝ) / 2 + 2 * (np.h : ℝ) * (np.Ostar : ℝ) + (np.beta : ℝ)) -
      4 * (np.Ostar : ℝ) - (np.beta : ℝ)
  hm0_pos : (0 : ℝ) < (np.m0 : ℝ)
  hm0_lt : (np.m0 : ℝ) < 1 / 2
  hm0_bnd : 4 * (np.m0 : ℝ) * (1 - (np.m0 : ℝ)) ≤ (np.mu : ℝ) * (1 - (np.beta : ℝ)) -
      (1 / 4 + (1 - (np.mu : ℝ)) / 2 + (np.h2Cap : ℝ) / 4 + (np.alpha : ℝ) + (np.beta : ℝ)) -
      16 * ((np.Phi : ℝ) / 2 + 2 * (np.h : ℝ) * (np.Ostar : ℝ) + (np.beta : ℝ)) -
      4 * (np.Ostar : ℝ) - (np.beta : ℝ)
  hm3_pos : (0 : ℝ) < (np.m3 : ℝ)
  hm3_boot :
    let stepB := fun (mr : ℝ) =>
      let Mr := 1 - (np.mu : ℝ) + (np.Ostar : ℝ) / mr
      let er := (2 * (np.beta : ℝ) + (1 + 2 * (np.h : ℝ)) * (np.Ostar : ℝ) + (np.Phi : ℝ) / 2) / mr
      max mr (((np.mu : ℝ) - er - Mr) / 2)
    (np.m3 : ℝ) ≤ stepB (stepB (stepB (stepB (np.m0 : ℝ))))
  hM_bnd : 1 - (np.mu : ℝ) + (np.Ostar : ℝ) / (np.m3 : ℝ) ≤ (np.M : ℝ)
  hepsOpp_bnd : 2 * ((np.Phi : ℝ) / 2 + 2 * (np.h : ℝ) * (np.Ostar : ℝ) + (np.M : ℝ) * (np.beta : ℝ)) +
      (np.Ostar : ℝ) + (np.M : ℝ) * (np.beta : ℝ) ≤ (np.epsOpp : ℝ)
  hetaTorq_bnd : (NearChecker.rt2UpQ : ℝ) * ((np.alpha : ℝ) + (np.beta : ℝ)) ≤ (np.etaTorq : ℝ)
  hq_bnd : (np.q : ℝ) ≤ (np.mu : ℝ) - (np.beta : ℝ) - (np.etaTorq : ℝ)
  h2M_lt_q : 2 * (np.M : ℝ) < (np.q : ℝ)
  hmu_2M : (0 : ℝ) < (np.mu : ℝ) - 2 * (np.M : ℝ) + (np.m3 : ℝ)
  h1_3M : (0 : ℝ) < 1 - 3 * (np.M : ℝ)
  h2M_mono : 2 * (np.M : ℝ) - (np.m3 : ℝ) - (np.mu : ℝ) ≤ 0

lemma validNearScalars_of_check {np : NearChecker.NearParams}
    (hchk : NearChecker.checkNearScalars np = true) : ValidNearScalars np := by
  unfold NearChecker.checkNearScalars at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩, h27⟩, h28⟩, h29⟩, h30⟩, h31⟩, h32⟩, h33⟩, h34⟩, h35⟩, h36⟩, h37⟩, h38⟩, h39⟩, h40⟩, h41⟩
  have hs2h_eq : (NearChecker.s7Q (2 * np.h) : ℝ) = TrigBounds.s7 (2 * (np.h : ℝ)) := by
    rw [NearChecker.s7Q_cast]; push_cast; rfl
  refine ⟨by have := (Rat.cast_lt (K := ℝ)).mpr h1; simpa using this,
    by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4,
    by exact_mod_cast h5, by exact_mod_cast h6, by exact_mod_cast h7, by exact_mod_cast h8,
    by exact_mod_cast h9, by exact_mod_cast h10, ?_, by exact_mod_cast h12, by exact_mod_cast h13,
    ?_, by exact_mod_cast h15, ?_, by exact_mod_cast h17, ?_, by exact_mod_cast h19,
    ?_, ?_, ?_, by exact_mod_cast h23, ?_, ?_, by exact_mod_cast h26, ?_, ?_,
    by exact_mod_cast h29, by have := (Rat.cast_lt (K := ℝ)).mpr h30; simpa using this, ?_,
    by exact_mod_cast h32, ?_, ?_, ?_, by exact_mod_cast h36, by exact_mod_cast h37,
    by exact_mod_cast h38, by exact_mod_cast h39, by exact_mod_cast h40, by exact_mod_cast h41⟩
  · rw [← hs2h_eq]; exact_mod_cast h11
  · have h := (Rat.cast_le (K := ℝ)).mpr h14; push_cast at h; rw [hs2h_eq] at h; simpa only [sq, mul_assoc] using h
  · have h := (Rat.cast_le (K := ℝ)).mpr h16; push_cast at h; rw [hs2h_eq] at h; simpa only [sq, mul_assoc] using h
  · have h := (Rat.cast_le (K := ℝ)).mpr h18; push_cast at h; simpa only [sq, mul_assoc] using h
  · have h := (Rat.cast_lt (K := ℝ)).mpr h20; push_cast at h; simpa only [sq, mul_assoc] using h
  · have h := (Rat.cast_lt (K := ℝ)).mpr h21; push_cast at h; simpa only [sq, mul_assoc] using h
  · have h := (Rat.cast_le (K := ℝ)).mpr h22; push_cast at h; simpa only [sq, mul_assoc] using h
  · have h := (Rat.cast_lt (K := ℝ)).mpr h24; push_cast at h; simpa only [sq, mul_assoc] using h
  · have h := (Rat.cast_lt (K := ℝ)).mpr h25; push_cast at h; simpa only [sq, mul_assoc] using h
  · have h := (Rat.cast_le (K := ℝ)).mpr h27; push_cast at h; simpa only [sq, mul_assoc] using h
  · have h := (Rat.cast_lt (K := ℝ)).mpr h28; push_cast at h; exact h
  · have h := (Rat.cast_le (K := ℝ)).mpr h31; push_cast at h; exact h
  · have h := (Rat.cast_le (K := ℝ)).mpr h33
    simp only [Rat.cast_max, Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_mul,
      Rat.cast_ofNat, Rat.cast_one] at h
    exact h
  · have h := (Rat.cast_le (K := ℝ)).mpr h34; push_cast at h; exact h
  · have h := (Rat.cast_le (K := ℝ)).mpr h35; push_cast at h; exact h

/-- Every macrostate can be rotated so that `ρ_4` is real and nonnegative, equal to `‖ρ_4‖`. -/
lemma exists_rotate_rho4_nonneg {m : ℕ} (T : Macrostate m) :
    ∃ α : ℝ, (T.rotate α).rho 4 = (‖T.rho 4‖ : ℂ) := by
  by_cases h0 : T.rho 4 = 0
  · refine ⟨0, ?_⟩
    rw [Macrostate.rotate_rho, h0, mul_zero, norm_zero, Complex.ofReal_zero]
  · refine ⟨-(Complex.arg (T.rho 4)) / 4, ?_⟩
    rw [Macrostate.rotate_rho]
    set e1 : ℂ := Complex.exp (Complex.I * (((4 : ℤ) : ℝ) * (-(Complex.arg (T.rho 4)) / 4 : ℝ)))
    set e2 : ℂ := Complex.exp ((Complex.arg (T.rho 4) : ℂ) * Complex.I)
    have hpol : (‖T.rho 4‖ : ℂ) * e2 = T.rho 4 := Complex.norm_mul_exp_arg_mul_I (T.rho 4)
    have hexp : e1 * e2 = 1 := by
      simp only [e1, e2, ← Complex.exp_add]
      convert Complex.exp_zero using 2
      push_cast; ring
    conv_lhs => rw [← hpol]
    calc e1 * ((‖T.rho 4‖ : ℂ) * e2) = (‖T.rho 4‖ : ℂ) * (e1 * e2) := by ring
      _ = (‖T.rho 4‖ : ℂ) := by rw [hexp, mul_one]

/-- Nearest quarter-turn decomposition for any real phase `θ`:
`∃ j : ZMod 4, ∃ u ∈ [-π/4, π/4], θ = j.val * (π/2) + u + 2π k` (expressed cleanly via `sin`/`cos`!). -/
lemma nearest_corner_decomp (θ : ℝ) :
    ∃ (j : Fin 4) (u : ℝ), -(Real.pi / 4) ≤ u ∧ u ≤ Real.pi / 4 ∧
      ∃ (k : ℤ), θ = (j.val : ℝ) * (Real.pi / 2) + u + (k : ℝ) * (2 * Real.pi) := by
  let q : ℤ := Int.floor (2 * θ / Real.pi + 1 / 2)
  have hq1 : (q : ℝ) ≤ 2 * θ / Real.pi + 1 / 2 := Int.floor_le _
  have hq2 : 2 * θ / Real.pi + 1 / 2 < (q : ℝ) + 1 := Int.lt_floor_add_one _
  let u : ℝ := θ - (q : ℝ) * (Real.pi / 2)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hu1 : -(Real.pi / 4) ≤ u := by
    have : ((q : ℝ) - 1 / 2) * (Real.pi / 2) ≤ θ := by
      have h := mul_le_mul_of_nonneg_right hq1 (le_of_lt (half_pos hpi))
      have : (2 * θ / Real.pi + 1 / 2) * (Real.pi / 2) = θ + Real.pi / 4 := by field_simp [ne_of_gt hpi]; ring
      linarith
    simp only [u]; linarith
  have hu2 : u ≤ Real.pi / 4 := by
    have : θ < ((q : ℝ) + 1 / 2) * (Real.pi / 2) := by
      have h := mul_lt_mul_of_pos_right hq2 (half_pos hpi)
      have : (2 * θ / Real.pi + 1 / 2) * (Real.pi / 2) = θ + Real.pi / 4 := by field_simp [ne_of_gt hpi]; ring
      linarith
    simp only [u]; linarith
  let rem : ℤ := q % 4
  let quo : ℤ := q / 4
  have hrem0 : 0 ≤ rem := Int.emod_nonneg q (by norm_num)
  have hrem4 : rem < 4 := Int.emod_lt_of_pos q (by norm_num)
  have hq_eq : q = 4 * quo + rem := (Int.mul_ediv_add_emod q 4).symm
  let j : Fin 4 := ⟨rem.toNat, by omega⟩
  have hj_val : (j.val : ℤ) = rem := Int.toNat_of_nonneg hrem0
  refine ⟨j, u, hu1, hu2, quo, ?_⟩
  have hq_r : (q : ℝ) = 4 * (quo : ℝ) + (j.val : ℝ) := by
    have : (q : ℤ) = 4 * quo + (j.val : ℤ) := by rw [hj_val]; exact hq_eq
    exact_mod_cast this
  simp only [u]; rw [hq_r]; ring

/-- Complete packaged Near-Region geometric & group-mass state after gauge centering and
WLOG quarter-turn orientation (`X 0 + X 2 ≥ X 1 + X 3`). -/
structure NearState {m : ℕ} (np : NearChecker.NearParams) (T : Macrostate m) where
  hLS : Macrostate.LinearlyStable (np.mu : ℝ) T
  hD4_pos : 0 < T.D4
  hD4_le : T.D4 ≤ (np.Delta : ℝ)
  -- Corner label and signed offset in [-π/4, π/4] for every cluster:
  j : Fin m → Fin 4
  u : Fin m → ℝ
  hu_lo : ∀ a, -(Real.pi / 4) ≤ u a
  hu_hi : ∀ a, u a ≤ Real.pi / 4
  hphase : ∀ a, ∃ k : ℤ, T.θ a = ((j a).val : ℝ) * (Real.pi / 2) + u a + (k : ℝ) * (2 * Real.pi)
  -- Main cluster set B = {|u a| ≤ h}, stray set E = Bᶜ:
  B : Finset (Fin m)
  E : Finset (Fin m)
  hB_def : ∀ a, a ∈ B ↔ |u a| ≤ (np.h : ℝ)
  hE_def : E = Bᶜ
  -- Centered mean ū, centered offsets t a = u a - ū, variance V, stray mass b, group masses X:
  ubar : ℝ
  t : Fin m → ℝ
  ht_def : ∀ a, t a = u a - ubar
  b : ℝ
  hb_def : b = ∑ e ∈ E, T.x e
  V : ℝ
  hV_def : V = ∑ a ∈ B, T.x a * (t a) ^ 2
  X : Fin 4 → ℝ
  hX_def : ∀ r : Fin 4, X r = ∑ a ∈ B.filter (fun a => j a = r), T.x a
  -- Key quantitative bounds:
  hsin2_sum : ∑ a : Fin m, T.x a * Real.sin (2 * u a) ^ 2 ≤ (np.Sstar : ℝ)
  hb_le : b ≤ (np.beta : ℝ)
  hV_le : V ≤ (np.Phi : ℝ)
  hubar_le : |ubar| ≤ (np.alpha : ℝ)
  ht_center : ∑ a ∈ B, T.x a * t a = 0
  ht_bound : ∀ a ∈ B, |t a| ≤ (np.h : ℝ) + (np.alpha : ℝ)
  hD4_le_16V_4b : T.D4 ≤ 16 * V + 4 * b
  -- Group mass bounds (bootstrap + opposite-cut + WLOG orientation):
  hX_sum : X 0 + X 1 + X 2 + X 3 + b = 1
  hX_lo : ∀ r : Fin 4, (np.m3 : ℝ) ≤ X r
  hX_hi : ∀ r : Fin 4, X r ≤ (np.M : ℝ)
  hX_opp : ∀ r : Fin 4,
    X r * ((np.mu : ℝ) - X r) ≤ X (r + 2) * (1 - X r - X (r + 2)) + (np.epsOpp : ℝ)
  hWLOG : X 1 + X 3 ≤ X 0 + X 2

/-- Unordered second-moment identity:
`∑_{a ∈ B} ∑_{b ∈ B} x_a x_b (u_a - u_b)^2 = 2 * ((1 - b) * ∑_B x_a u_a^2 - (∑_B x_a u_a)^2) ≤ 2 * ∑_B x_a u_a^2`. -/
lemma double_sum_sq_diff_le {m : ℕ} (T : Macrostate m) (B : Finset (Fin m)) (u : Fin m → ℝ) :
    ∑ a ∈ B, ∑ b ∈ B, T.x a * T.x b * (u a - u b) ^ 2 ≤ 2 * ∑ a ∈ B, T.x a * (u a) ^ 2 := by
  have hexp : (∑ a ∈ B, ∑ b ∈ B, T.x a * T.x b * (u a - u b) ^ 2) =
      2 * (∑ a ∈ B, T.x a) * (∑ a ∈ B, T.x a * (u a) ^ 2) - 2 * (∑ a ∈ B, T.x a * u a) ^ 2 := by
    have h1 : ∀ a b : Fin m, T.x a * T.x b * (u a - u b) ^ 2 =
        (T.x a * (u a) ^ 2) * T.x b + T.x a * (T.x b * (u b) ^ 2) - 2 * (T.x a * u a) * (T.x b * u b) := fun a b => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have s1 : ∑ a ∈ B, ∑ b ∈ B, (T.x a * u a ^ 2) * T.x b = (∑ a ∈ B, T.x a * u a ^ 2) * (∑ b ∈ B, T.x b) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have s2 : ∑ a ∈ B, ∑ b ∈ B, T.x a * (T.x b * u b ^ 2) = (∑ a ∈ B, T.x a) * (∑ b ∈ B, T.x b * u b ^ 2) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have s3 : ∑ a ∈ B, ∑ b ∈ B, 2 * (T.x a * u a) * (T.x b * u b) = 2 * (∑ a ∈ B, T.x a * u a) * (∑ b ∈ B, T.x b * u b) := by
      calc ∑ a ∈ B, ∑ b ∈ B, 2 * (T.x a * u a) * (T.x b * u b)
          = ∑ a ∈ B, (2 * (T.x a * u a)) * ∑ b ∈ B, T.x b * u b :=
            Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
        _ = (∑ a ∈ B, 2 * (T.x a * u a)) * ∑ b ∈ B, T.x b * u b := by rw [← Finset.sum_mul]
        _ = 2 * (∑ a ∈ B, T.x a * u a) * ∑ b ∈ B, T.x b * u b := by rw [← Finset.mul_sum]
    rw [s1, s2, s3]; ring
  rw [hexp]
  have hsumB_le : ∑ a ∈ B, T.x a ≤ 1 := by
    calc ∑ a ∈ B, T.x a ≤ ∑ a : Fin m, T.x a := Finset.sum_le_univ_sum_of_nonneg T.hx_nonneg
      _ = 1 := T.hx_sum
  have hsq_nn : 0 ≤ ∑ a ∈ B, T.x a * (u a) ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (T.hx_nonneg a) (sq_nonneg _)
  nlinarith [sq_nonneg (∑ a ∈ B, T.x a * u a)]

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

set_option maxHeartbeats 2000000 in
/-- Core Theorem of Part 1: Every linearly stable macrostate `T` with `0 < D4 T ≤ Δ` can be
rotated to a `NearState np T'` satisfying ALL gauge, opposite-mass, universal coarse floor,
bootstrap, opposite-cut, and WLOG orientation bounds! -/
theorem exists_nearState {m : ℕ} {np : NearChecker.NearParams}
    (hSc : ValidNearScalars np) (T0 : Macrostate m)
    (hLS0 : Macrostate.LinearlyStable (np.mu : ℝ) T0)
    (hD4_pos0 : 0 < T0.D4) (hD4_le0 : T0.D4 ≤ (np.Delta : ℝ)) :
    ∃ (T : Macrostate m), Nonempty (NearState np T) := by
  -- 1. Rotate T0 so ρ_4(T1) = ‖ρ_4(T0)‖ ≥ 0
  obtain ⟨α0, hα0⟩ := exists_rotate_rho4_nonneg T0
  let T1 := T0.rotate α0
  have hLS1 : Macrostate.LinearlyStable (np.mu : ℝ) T1 := T0.rotate_linearlyStable hLS0 α0
  have hD4_pos1 : 0 < T1.D4 := by rw [T0.rotate_D4]; exact hD4_pos0
  have hD4_le1 : T1.D4 ≤ (np.Delta : ℝ) := by rw [T0.rotate_D4]; exact hD4_le0
  -- 2. Decompose each phase T1.θ a into corner j1 a and offset u1 a ∈ [-π/4, π/4]
  classical
  have hdec := fun a => nearest_corner_decomp (T1.θ a)
  let j1 : Fin m → Fin 4 := fun a => (hdec a).choose
  let u1 : Fin m → ℝ := fun a => (hdec a).choose_spec.choose
  have hu1_lo : ∀ a, -(Real.pi / 4) ≤ u1 a := fun a => (hdec a).choose_spec.choose_spec.1
  have hu1_hi : ∀ a, u1 a ≤ Real.pi / 4 := fun a => (hdec a).choose_spec.choose_spec.2.1
  have hph1 : ∀ a, ∃ k : ℤ, T1.θ a = ((j1 a).val : ℝ) * (Real.pi / 2) + u1 a + (k : ℝ) * (2 * Real.pi) :=
    fun a => (hdec a).choose_spec.choose_spec.2.2
  -- Key identity: cos(4 * T1.θ a) = cos(4 * u1 a), so ∑ x_a sin^2(2 u1 a) = (1 - ‖ρ_4‖)/2 ≤ S*!
  have hcos4 : ∀ a, Real.cos (4 * T1.θ a) = Real.cos (4 * u1 a) := by
    intro a
    obtain ⟨k, hk⟩ := hph1 a
    rw [hk]
    have harg : 4 * (((j1 a).val : ℝ) * (Real.pi / 2) + u1 a + (k : ℝ) * (2 * Real.pi)) =
        4 * u1 a + ((((j1 a).val : ℤ) + 4 * k : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  have hsin2_sum : ∑ a : Fin m, T1.x a * Real.sin (2 * u1 a) ^ 2 ≤ (np.Sstar : ℝ) := by
    have hre4 : (T1.rho 4).re = ∑ a : Fin m, T1.x a * Real.cos (4 * u1 a) := by
      unfold Macrostate.rho
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 : Complex.I * (((4 : ℤ) : ℝ) * (T1.θ a : ℂ)) = ((4 * T1.θ a : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, hcos4 a]
    have hre4_eq : (T1.rho 4).re = ‖T1.rho 4‖ := by
      have hn : ‖T1.rho 4‖ = ‖T0.rho 4‖ := T0.rotate_norm_rho α0 4
      rw [hn]
      have hre := congr_arg Complex.re hα0
      simpa [T1] using hre
    have hsum_eq : ∑ a : Fin m, T1.x a * Real.sin (2 * u1 a) ^ 2 = (1 - ‖T1.rho 4‖) / 2 := by
      rw [← hre4_eq, hre4]
      have hpt : ∀ a : Fin m, T1.x a * Real.sin (2 * u1 a) ^ 2 = (T1.x a - T1.x a * Real.cos (4 * u1 a)) / 2 := fun a => by
        have hsin2 : Real.sin (2 * u1 a) ^ 2 = (1 - Real.cos (4 * u1 a)) / 2 := by
          have hc := Real.cos_two_mul' (2 * u1 a)
          have h4 : 2 * (2 * u1 a) = 4 * u1 a := by ring
          rw [h4] at hc; linarith [Real.sin_sq_add_cos_sq (2 * u1 a)]
        rw [hsin2]; ring
      simp_rw [hpt, ← Finset.sum_div, Finset.sum_sub_distrib, T1.hx_sum]
    rw [hsum_eq]
    -- From (1 - 2 S*)^2 ≤ 1 - Delta ≤ 1 - D4 = ‖ρ_4‖^2 and 1 - 2 S* > 0 => 1 - 2 S* ≤ ‖ρ_4‖!
    have hnorm_sq : 1 - (np.Delta : ℝ) ≤ ‖T1.rho 4‖ ^ 2 := by
      unfold Macrostate.D4 at hD4_le1; linarith
    have h12s : 0 ≤ 1 - 2 * (np.Sstar : ℝ) := by linarith [hSc.h2Sstar_lt]
    have hle_norm : 1 - 2 * (np.Sstar : ℝ) ≤ ‖T1.rho 4‖ := by
      nlinarith [hSc.hSstar_sq, norm_nonneg (T1.rho 4)]
    linarith
  -- 3. Partition into B = {|u1 a| ≤ h} and E = Bᶜ
  let B : Finset (Fin m) := Finset.univ.filter fun a => |u1 a| ≤ (np.h : ℝ)
  let E : Finset (Fin m) := Bᶜ
  let b : ℝ := ∑ e ∈ E, T1.x e
  have h2h_le_pi2 : 2 * (np.h : ℝ) ≤ Real.pi / 2 := by
    have h1 := hSc.h2h_lt
    have h2 : (NearChecker.pi4UpQ : ℝ) < Real.pi / 2 := by
      have : (NearChecker.pi4UpQ : ℝ) < 1 := by norm_num [NearChecker.pi4UpQ]
      linarith [Real.pi_gt_three]
    linarith
  have hs7_le_sin2h : TrigBounds.s7 (2 * (np.h : ℝ)) ≤ Real.sin (2 * (np.h : ℝ)) :=
    TrigBounds.s7_le_sin (by linarith [hSc.hh_pos])
  -- Stray mass b ≤ β:
  have hb_le : b ≤ (np.beta : ℝ) := by
    have h1 : b * TrigBounds.s7 (2 * (np.h : ℝ)) ^ 2 ≤ ∑ e ∈ E, T1.x e * Real.sin (2 * u1 e) ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun e he => ?_
      have hgt : (np.h : ℝ) < |u1 e| := by
        simp only [E, B, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at he
        exact he
      have hle_pi2 : 2 * |u1 e| ≤ Real.pi / 2 := by
        have habs : |u1 e| ≤ Real.pi / 4 := abs_le.mpr ⟨hu1_lo e, hu1_hi e⟩
        linarith
      have hsin_le : Real.sin (2 * (np.h : ℝ)) ≤ Real.sin (2 * |u1 e|) :=
        Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos, hSc.hh_pos], h2h_le_pi2⟩
          ⟨by linarith [Real.pi_pos, hSc.hh_pos], hle_pi2⟩ (by linarith)
      have hsq : TrigBounds.s7 (2 * (np.h : ℝ)) ^ 2 ≤ Real.sin (2 * u1 e) ^ 2 := by
        have habs_sin : Real.sin (2 * |u1 e|) ^ 2 = Real.sin (2 * u1 e) ^ 2 := by
          rcases le_total 0 (u1 e) with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_nonpos h, show 2 * -u1 e = -(2 * u1 e) by ring, Real.sin_neg, neg_sq]
        rw [← habs_sin]
        have hpos := hSc.hs2h_pos
        nlinarith
      exact mul_le_mul_of_nonneg_left hsq (T1.hx_nonneg e)
    have h2 : ∑ e ∈ E, T1.x e * Real.sin (2 * u1 e) ^ 2 ≤ ∑ a : Fin m, T1.x a * Real.sin (2 * u1 a) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun a => mul_nonneg (T1.hx_nonneg a) (sq_nonneg _)
    have h3 : b * TrigBounds.s7 (2 * (np.h : ℝ)) ^ 2 ≤ (np.beta : ℝ) * TrigBounds.s7 (2 * (np.h : ℝ)) ^ 2 :=
      le_trans (le_trans h1 h2) (le_trans hsin2_sum hSc.hbeta_bnd)
    have hpos : 0 < TrigBounds.s7 (2 * (np.h : ℝ)) ^ 2 := sq_pos_of_pos hSc.hs2h_pos
    nlinarith
  -- Main-cluster second moment ∑_B x_a u1_a^2 ≤ Φ:
  have hU2_le : ∑ a ∈ B, T1.x a * (u1 a) ^ 2 ≤ (np.Phi : ℝ) := by
    have h1 : (∑ a ∈ B, T1.x a * (u1 a) ^ 2) * TrigBounds.s7 (2 * (np.h : ℝ)) ^ 2 ≤
        (np.h : ℝ) ^ 2 * ∑ a ∈ B, T1.x a * Real.sin (2 * u1 a) ^ 2 := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      have hle : |u1 a| ≤ (np.h : ℝ) := (Finset.mem_filter.mp ha).2
      have hconc := TrigBounds.mul_sin_ge_of_concave (u := 2 * |u1 a|) (h := 2 * (np.h : ℝ))
        (by positivity) (by linarith) h2h_le_pi2
      have hsq : (u1 a) ^ 2 * TrigBounds.s7 (2 * (np.h : ℝ)) ^ 2 ≤ (np.h : ℝ) ^ 2 * Real.sin (2 * u1 a) ^ 2 := by
        have habs_sin : Real.sin (2 * |u1 a|) ^ 2 = Real.sin (2 * u1 a) ^ 2 := by
          rcases le_total 0 (u1 a) with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_nonpos h, show 2 * -u1 a = -(2 * u1 a) by ring, Real.sin_neg, neg_sq]
        rw [← habs_sin, ← sq_abs (u1 a)]
        have hs1 : 0 ≤ |u1 a| * TrigBounds.s7 (2 * (np.h : ℝ)) := mul_nonneg (abs_nonneg _) (le_of_lt hSc.hs2h_pos)
        have hs2 : |u1 a| * TrigBounds.s7 (2 * (np.h : ℝ)) ≤ (np.h : ℝ) * Real.sin (2 * |u1 a|) := by
          have : 2 * |u1 a| * TrigBounds.s7 (2 * (np.h : ℝ)) ≤ 2 * |u1 a| * Real.sin (2 * (np.h : ℝ)) :=
            mul_le_mul_of_nonneg_left hs7_le_sin2h (by positivity)
          linarith
        nlinarith
      have hx := T1.hx_nonneg a
      nlinarith
    have h2 : ∑ a ∈ B, T1.x a * Real.sin (2 * u1 a) ^ 2 ≤ (np.Sstar : ℝ) :=
      le_trans (Finset.sum_le_univ_sum_of_nonneg fun a => mul_nonneg (T1.hx_nonneg a) (sq_nonneg _)) hsin2_sum
    have hpos : 0 < TrigBounds.s7 (2 * (np.h : ℝ)) ^ 2 := sq_pos_of_pos hSc.hs2h_pos
    nlinarith [hSc.hPhi_bnd, sq_nonneg (np.h : ℝ)]
  -- 4. Centering: ū = (∑_B x_a u1_a) / (1 - b), t1 a = u1 a - ū, V = ∑_B x_a t1_a^2 ≤ Φ!
  have h1mb_eq : ∑ a ∈ B, T1.x a = 1 - b := by
    have htot : (∑ a ∈ B, T1.x a) + b = 1 := by
      simp only [b, E]; rw [Finset.sum_add_sum_compl, T1.hx_sum]
    linarith
  have h1mb_pos : 0 < 1 - b := by linarith [hSc.hbeta_lt]
  let ubar : ℝ := (∑ a ∈ B, T1.x a * u1 a) / (1 - b)
  let t1 : Fin m → ℝ := fun a => u1 a - ubar
  let V : ℝ := ∑ a ∈ B, T1.x a * (t1 a) ^ 2
  have ht1_center : ∑ a ∈ B, T1.x a * t1 a = 0 := by
    simp only [t1, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1mb_eq, ubar]
    field_simp [ne_of_gt h1mb_pos]; ring
  have hV_eq : V = (∑ a ∈ B, T1.x a * (u1 a) ^ 2) - (1 - b) * ubar ^ 2 := by
    simp only [V, t1]
    have h1 : ∀ a : Fin m, T1.x a * (u1 a - ubar) ^ 2 =
        T1.x a * (u1 a) ^ 2 - 2 * ubar * (T1.x a * u1 a) + ubar ^ 2 * T1.x a := fun a => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1mb_eq]
    have hu : ∑ a ∈ B, T1.x a * u1 a = (1 - b) * ubar := by
      simp only [ubar]; field_simp [ne_of_gt h1mb_pos]
    rw [hu]; ring
  have hV_le : V ≤ (np.Phi : ℝ) := by
    have : 0 ≤ (1 - b) * ubar ^ 2 := mul_nonneg (le_of_lt h1mb_pos) (sq_nonneg _)
    linarith
  have hubar_le : |ubar| ≤ (np.alpha : ℝ) := by
    have hV_nn : 0 ≤ V := Finset.sum_nonneg fun a _ => mul_nonneg (T1.hx_nonneg a) (sq_nonneg _)
    have h1 : (1 - b) * ubar ^ 2 ≤ (np.Phi : ℝ) := by linarith
    have h2 : (1 - (np.beta : ℝ)) * ubar ^ 2 ≤ (1 - b) * ubar ^ 2 := by nlinarith [sq_nonneg ubar]
    have h3 : (1 - (np.beta : ℝ)) * ubar ^ 2 ≤ (1 - (np.beta : ℝ)) * (np.alpha : ℝ) ^ 2 := by
      linarith [hSc.halpha_bnd]
    have hpos : 0 < 1 - (np.beta : ℝ) := by linarith [hSc.hbeta_lt]
    have hsq : ubar ^ 2 ≤ (np.alpha : ℝ) ^ 2 := by nlinarith
    exact abs_le_of_sq_le_sq hsq hSc.halpha_nn
  have ht1_bound : ∀ a ∈ B, |t1 a| ≤ (np.h : ℝ) + (np.alpha : ℝ) := fun a ha => by
    simp only [t1]
    calc |u1 a - ubar| ≤ |u1 a| + |ubar| := abs_sub _ _
      _ ≤ (np.h : ℝ) + (np.alpha : ℝ) := add_le_add (Finset.mem_filter.mp ha).2 hubar_le
  -- Bound D4 ≤ 16 V + 4 b (O'Keeffe Appendix D6, Eq. (8)):
  have hD4_le_16V_4b : T1.D4 ≤ 16 * V + 4 * b := by
    -- D4 = 1 - ‖ρ_4‖^2 ≤ 2(1 - Re(e^{-4i ubar} ρ_4)) = 2 ∑ x_a (1 - cos(4(u1 a - ubar))) ≤ 16 V + 4 b!
    let w : ℂ := Complex.exp (Complex.I * ((-4 * ubar : ℝ) : ℂ)) * T1.rho 4
    have hw_norm : ‖w‖ = ‖T1.rho 4‖ := by
      simp only [w, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hD4_re : T1.D4 ≤ 2 * (1 - w.re) := by
      unfold Macrostate.D4
      have h1 : 1 - ‖T1.rho 4‖ ^ 2 ≤ 2 * (1 - ‖T1.rho 4‖) := by nlinarith [sq_nonneg (1 - ‖T1.rho 4‖)]
      have h2 : w.re ≤ ‖T1.rho 4‖ := by rw [← hw_norm]; exact Complex.re_le_norm w
      linarith
    have hw_re : 1 - w.re = ∑ a : Fin m, T1.x a * (1 - Real.cos (4 * (u1 a - ubar))) := by
      have hre : w.re = ∑ a : Fin m, T1.x a * Real.cos (4 * (u1 a - ubar)) := by
        simp only [w, Macrostate.rho, Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        obtain ⟨k, hk⟩ := hph1 a
        have h1 : Complex.exp (Complex.I * ((-4 * ubar : ℝ) : ℂ)) *
            ((T1.x a : ℂ) * Complex.exp (Complex.I * (((4 : ℤ) : ℝ) * T1.θ a))) =
            (T1.x a : ℂ) * Complex.exp (((4 * (u1 a - ubar) + ((((j1 a).val : ℤ) + 4 * k : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
          rw [mul_left_comm, ← Complex.exp_add]; congr 2; rw [hk]; push_cast; ring
        rw [h1, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_add_int_mul_two_pi]
      rw [hre]; simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, T1.hx_sum]
    rw [hw_re] at hD4_re
    have hsplit : (∑ a : Fin m, T1.x a * (1 - Real.cos (4 * (u1 a - ubar)))) =
        (∑ a ∈ B, T1.x a * (1 - Real.cos (4 * (u1 a - ubar)))) +
        (∑ e ∈ E, T1.x e * (1 - Real.cos (4 * (u1 e - ubar)))) := by
      simp only [E]; rw [Finset.sum_add_sum_compl]
    have hB_le : ∑ a ∈ B, T1.x a * (1 - Real.cos (4 * (u1 a - ubar))) ≤ 8 * V := by
      simp only [V, t1, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have hcos := TrigBounds.one_sub_cos_le_half_sq (4 * (u1 a - ubar))
      have hx := T1.hx_nonneg a
      nlinarith
    have hE_le : ∑ e ∈ E, T1.x e * (1 - Real.cos (4 * (u1 e - ubar))) ≤ 2 * b := by
      simp only [b, Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      have hx := T1.hx_nonneg e
      nlinarith [Real.neg_one_le_cos (4 * (u1 e - ubar))]
    linarith
  -- 5. Group sets, masses X1, cuts K_j, opposite masses O_j, and exact bounds!
  let Bg : Fin 4 → Finset (Fin m) := fun r => B.filter fun a => j1 a = r
  let X1 : Fin 4 → ℝ := fun r => ∑ a ∈ Bg r, T1.x a
  have hB_disj : ∀ r1 r2 : Fin 4, r1 ≠ r2 → Disjoint (Bg r1) (Bg r2) := by
    intro r1 r2 hne; rw [Finset.disjoint_left]; intro a h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hB_biUnion : B = Finset.univ.biUnion Bg := by
    ext a; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Bg, Finset.mem_filter]
    exact ⟨fun ha => ⟨j1 a, ha, rfl⟩, fun ⟨_, ha, _⟩ => ha⟩
  have hsum_B_groups : ∀ (g : Fin m → ℝ), ∑ a ∈ B, g a = ∑ r : Fin 4, ∑ a ∈ Bg r, g a := by
    intro g; conv_lhs => rw [hB_biUnion]
    exact Finset.sum_biUnion fun r1 _ r2 _ hne => hB_disj r1 r2 hne
  have hsum_B_groups_C : ∀ (g : Fin m → ℂ), ∑ a ∈ B, g a = ∑ r : Fin 4, ∑ a ∈ Bg r, g a := by
    intro g; conv_lhs => rw [hB_biUnion]
    exact Finset.sum_biUnion fun r1 _ r2 _ hne => hB_disj r1 r2 hne
  have hfin4_sum_shift : ∀ (r : Fin 4) (f : Fin 4 → ℝ), ∑ s : Fin 4, f s = f r + f (r + 1) + f (r + 2) + f (r + 3) := by
    intro r f
    have h4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by rcases r with ⟨v, hv⟩; interval_cases v <;> simp
    rcases h4 with rfl | rfl | rfl | rfl <;> rw [Fin.sum_univ_four] <;> simp only [Fin.reduceAdd] <;> ring
  have hb_nn : 0 ≤ b := Finset.sum_nonneg fun e _ => T1.hx_nonneg e
  have hX1_sum : X1 0 + X1 1 + X1 2 + X1 3 + b = 1 := by
    have h1 : ∑ r : Fin 4, X1 r = 1 - b := by
      simp only [X1, ← hsum_B_groups T1.x, h1mb_eq]
    rw [Fin.sum_univ_four] at h1; linarith
  have hX1_nn : ∀ r : Fin 4, 0 ≤ X1 r := fun r => Finset.sum_nonneg fun a _ => T1.hx_nonneg a
  -- Phase differences between clusters in groups r1, r2:
  have hdiff_trig : ∀ (a b' : Fin m),
      (j1 a = j1 b' → Real.sin (T1.θ a - T1.θ b') = Real.sin (u1 a - u1 b') ∧
                      Real.cos (T1.θ a - T1.θ b') = Real.cos (u1 a - u1 b')) ∧
      (j1 b' = j1 a + 1 → Real.sin (T1.θ a - T1.θ b') = -Real.cos (u1 a - u1 b') ∧
                          Real.cos (T1.θ a - T1.θ b') = Real.sin (u1 a - u1 b')) ∧
      (j1 b' = j1 a + 2 → Real.sin (T1.θ a - T1.θ b') = -Real.sin (u1 a - u1 b') ∧
                          Real.cos (T1.θ a - T1.θ b') = -Real.cos (u1 a - u1 b')) ∧
      (j1 b' = j1 a + 3 → Real.sin (T1.θ a - T1.θ b') = Real.cos (u1 a - u1 b') ∧
                          Real.cos (T1.θ a - T1.θ b') = -Real.sin (u1 a - u1 b')) := by
    intro a b'
    obtain ⟨ka, hka⟩ := hph1 a; obtain ⟨kb, hkb⟩ := hph1 b'
    have hsub : T1.θ a - T1.θ b' = ((j1 a).val - (j1 b').val : ℝ) * (Real.pi / 2) + (u1 a - u1 b') +
        ((ka - kb : ℤ) : ℝ) * (2 * Real.pi) := by rw [hka, hkb]; push_cast; ring
    rw [hsub, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
    refine ⟨fun h => by rw [h]; simp,
      fun h => by rw [h]; exact (quarter_trig_aux (j1 a) (u1 a - u1 b')).1,
      fun h => by rw [h]; exact (quarter_trig_aux (j1 a) (u1 a - u1 b')).2.1,
      fun h => by rw [h]; exact (quarter_trig_aux (j1 a) (u1 a - u1 b')).2.2⟩
  -- 6. Opposite mass O = O_0 + O_1 ≤ O* (O'Keeffe Appendix D2):
  let K : Fin 4 → ℝ := fun r => ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1), T1.N a b'
  let Yj : Fin 4 → ℝ := fun r => ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1), T1.N a b' * Real.sin (u1 a - u1 b')
  let Oj : Fin 4 → ℝ := fun r => ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 2), T1.N a b'
  let Ocj : Fin 4 → ℝ := fun r => ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 2), T1.N a b' * Real.cos (u1 a - u1 b')
  have hOj_symm : ∀ r : Fin 4, Oj (r + 2) = Oj r := fun r => by
    unfold Oj; rw [Finset.sum_comm]
    have hr : r + 2 + 2 = r := by fin_cases r <;> decide
    rw [hr]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b' _ => T1.N_symm b' a
  have hOcj_symm : ∀ r : Fin 4, Ocj (r + 2) = Ocj r := fun r => by
    unfold Ocj; rw [Finset.sum_comm]
    have hr : r + 2 + 2 = r := by fin_cases r <;> decide
    rw [hr]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [T1.N_symm b' a, ← Real.cos_neg]; congr 2; ring
  have hO_le_Ostar : Oj 0 + Oj 1 ≤ (np.Ostar : ℝ) := by
    -- Part A: 0 ≤ (1/2) Q(1_{Bg r}) => Ocj r ≤ Yj r + Yj (r + 3) + ∑_{Bg r × E} N cos
    have hQ_ind : ∀ r : Fin 4, Ocj r ≤ Yj r + Yj (r + 3) + ∑ a ∈ Bg r, ∑ e ∈ E, T1.N a e := by
      intro r
      let f : Fin m → ℂ := fun a => if a ∈ Bg r then 1 else 0
      have hQ := hLS1.hhess f
      -- Q(f) = 2 * ∑_{a ∈ Bg r} ∑_{b' ∉ Bg r} N_{ab'} cos(θ_a - θ_b')
      have hQ_eq : T1.hessQ f = 2 * ∑ a ∈ Bg r, ∑ b' ∈ (Bg r)ᶜ, T1.N a b' * Real.cos (T1.θ a - T1.θ b') := by
        unfold Macrostate.hessQ
        have hterm : ∀ a b' : Fin m, T1.N a b' * Real.cos (T1.θ a - T1.θ b') * ‖f a - f b'‖ ^ 2 =
            (if a ∈ Bg r ∧ b' ∉ Bg r then T1.N a b' * Real.cos (T1.θ a - T1.θ b') else 0) +
            (if b' ∈ Bg r ∧ a ∉ Bg r then T1.N a b' * Real.cos (T1.θ a - T1.θ b') else 0) := by
          intro a b'; simp only [f]; by_cases ha : a ∈ Bg r <;> by_cases hb : b' ∈ Bg r <;> simp [ha, hb]
        simp_rw [hterm, Finset.sum_add_distrib]
        have s1 : (∑ a : Fin m, ∑ b' : Fin m, if a ∈ Bg r ∧ b' ∉ Bg r then T1.N a b' * Real.cos (T1.θ a - T1.θ b') else 0) =
            ∑ a ∈ Bg r, ∑ b' ∈ (Bg r)ᶜ, T1.N a b' * Real.cos (T1.θ a - T1.θ b') := by
          have h1 : ∀ a : Fin m, (∑ b' : Fin m, if a ∈ Bg r ∧ b' ∉ Bg r then T1.N a b' * Real.cos (T1.θ a - T1.θ b') else 0) =
              if a ∈ Bg r then ∑ b' ∈ (Bg r)ᶜ, T1.N a b' * Real.cos (T1.θ a - T1.θ b') else 0 := fun a => by
            by_cases ha : a ∈ Bg r
            · simp only [ha, true_and, ↓reduceIte, ← Finset.sum_filter]
              congr 1; ext b'; simp
            · simp [ha]
          simp_rw [h1, ← Finset.sum_filter]; congr 1; ext a; simp
        have s2 : (∑ a : Fin m, ∑ b' : Fin m, if b' ∈ Bg r ∧ a ∉ Bg r then T1.N a b' * Real.cos (T1.θ a - T1.θ b') else 0) =
            ∑ a ∈ Bg r, ∑ b' ∈ (Bg r)ᶜ, T1.N a b' * Real.cos (T1.θ a - T1.θ b') := by
          rw [Finset.sum_comm]
          rw [← s1]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b' _ => ?_
          rw [T1.N_symm b' a, ← Real.cos_neg (T1.θ a - T1.θ b'), show -(T1.θ a - T1.θ b') = T1.θ b' - T1.θ a by ring]
        linarith
      -- Split (Bg r)ᶜ = Bg (r+1) ∪ Bg (r+2) ∪ Bg (r+3) ∪ E!
      have hsplit_c : ∀ a ∈ Bg r, ∑ b' ∈ (Bg r)ᶜ, T1.N a b' * Real.cos (T1.θ a - T1.θ b') =
          (∑ b' ∈ Bg (r + 1), T1.N a b' * Real.sin (u1 a - u1 b')) +
          (-∑ b' ∈ Bg (r + 2), T1.N a b' * Real.cos (u1 a - u1 b')) +
          (∑ b' ∈ Bg (r + 3), T1.N a b' * Real.sin (u1 b' - u1 a)) +
          (∑ e ∈ E, T1.N a e * Real.cos (T1.θ a - T1.θ e)) := by
        intro a ha
        have hja : j1 a = r := (Finset.mem_filter.mp ha).2
        have hpart : (Bg r)ᶜ = Bg (r + 1) ∪ Bg (r + 2) ∪ Bg (r + 3) ∪ E := by
          ext b'; simp only [Finset.mem_compl, Finset.mem_union, Bg, E, B, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hB : |u1 b'| ≤ (np.h : ℝ)
          · simp only [hB, true_and, not_true_eq_false, or_false]
            constructor
            · intro hne; generalize hjb : j1 b' = s; fin_cases r <;> fin_cases s <;> simp_all
            · rintro ((h | h) | h) <;> (rw [h]; fin_cases r <;> decide)
          · simp [hB]
        have hd12 : Disjoint (Bg (r + 1)) (Bg (r + 2)) := hB_disj _ _ (by fin_cases r <;> decide)
        have hd123 : Disjoint (Bg (r + 1) ∪ Bg (r + 2)) (Bg (r + 3)) :=
          Finset.disjoint_union_left.mpr ⟨hB_disj _ _ (by fin_cases r <;> decide), hB_disj _ _ (by fin_cases r <;> decide)⟩
        have hdE : Disjoint (Bg (r + 1) ∪ Bg (r + 2) ∪ Bg (r + 3)) E := by
          rw [Finset.disjoint_left]; intro b' hb' he'
          simp only [E, Finset.mem_compl] at he'
          simp only [Finset.mem_union, Bg, Finset.mem_filter] at hb'
          rcases hb' with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact he' h
        rw [hpart, Finset.sum_union hdE, Finset.sum_union hd123, Finset.sum_union hd12]
        congr 1; congr 1; congr 1
        · refine Finset.sum_congr rfl fun b' hb' => ?_
          rw [((hdiff_trig a b').2.1 (by rw [hja, (Finset.mem_filter.mp hb').2])).2]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun b' hb' => ?_
          rw [((hdiff_trig a b').2.2.1 (by rw [hja, (Finset.mem_filter.mp hb').2])).2]; ring
        · refine Finset.sum_congr rfl fun b' hb' => ?_
          rw [((hdiff_trig a b').2.2.2 (by rw [hja, (Finset.mem_filter.mp hb').2])).2, ← Real.sin_neg]; congr 2; ring
      rw [hQ_eq] at hQ
      have hsum_split : ∑ a ∈ Bg r, ∑ b' ∈ (Bg r)ᶜ, T1.N a b' * Real.cos (T1.θ a - T1.θ b') =
          Yj r - Ocj r + Yj (r + 3) + ∑ a ∈ Bg r, ∑ e ∈ E, T1.N a e * Real.cos (T1.θ a - T1.θ e) := by
        calc ∑ a ∈ Bg r, ∑ b' ∈ (Bg r)ᶜ, T1.N a b' * Real.cos (T1.θ a - T1.θ b')
            = ∑ a ∈ Bg r, ((∑ b' ∈ Bg (r + 1), T1.N a b' * Real.sin (u1 a - u1 b')) +
                (-∑ b' ∈ Bg (r + 2), T1.N a b' * Real.cos (u1 a - u1 b')) +
                (∑ b' ∈ Bg (r + 3), T1.N a b' * Real.sin (u1 b' - u1 a)) +
                (∑ e ∈ E, T1.N a e * Real.cos (T1.θ a - T1.θ e))) := Finset.sum_congr rfl hsplit_c
          _ = Yj r - Ocj r + (∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 3), T1.N a b' * Real.sin (u1 b' - u1 a)) +
              (∑ a ∈ Bg r, ∑ e ∈ E, T1.N a e * Real.cos (T1.θ a - T1.θ e)) := by
                simp_rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]; unfold Yj Ocj; ring
          _ = Yj r - Ocj r + Yj (r + 3) +
              (∑ a ∈ Bg r, ∑ e ∈ E, T1.N a e * Real.cos (T1.θ a - T1.θ e)) := by
                have hY3 : ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 3), T1.N a b' * Real.sin (u1 b' - u1 a) = Yj (r + 3) := by
                  rw [Finset.sum_comm]
                  have hr3 : r + 3 + 1 = r := by fin_cases r <;> decide
                  dsimp only [Yj]; rw [hr3]
                  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun a _ => by rw [T1.N_symm a b']
                rw [hY3]
      have hE_bnd : ∑ a ∈ Bg r, ∑ e ∈ E, T1.N a e * Real.cos (T1.θ a - T1.θ e) ≤ ∑ a ∈ Bg r, ∑ e ∈ E, T1.N a e :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun e _ => by nlinarith [T1.N_nonneg a e, Real.cos_le_one (T1.θ a - T1.θ e)]
      linarith
    -- Sum hQ_ind over all 4 groups: 2*(Ocj 0 + Ocj 1) ≤ 2*(∑ Yj) + b!
    have h2Oc : 2 * (Ocj 0 + Ocj 1) ≤ 2 * (∑ r : Fin 4, Yj r) + b := by
      have hsum4 : ∑ r : Fin 4, Ocj r ≤ ∑ r : Fin 4, (Yj r + Yj (r + 3) + ∑ a ∈ Bg r, ∑ e ∈ E, T1.N a e) :=
        Finset.sum_le_sum fun r _ => hQ_ind r
      have hL : ∑ r : Fin 4, Ocj r = 2 * (Ocj 0 + Ocj 1) := by
        rw [Fin.sum_univ_four, show (2 : Fin 4) = 0 + 2 by decide, show (3 : Fin 4) = 1 + 2 by decide, hOcj_symm 0, hOcj_symm 1]; ring
      have hY : ∑ r : Fin 4, (Yj r + Yj (r + 3)) = 2 * ∑ r : Fin 4, Yj r := by
        rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp only [Fin.reduceAdd]; ring
      have hEb : ∑ r : Fin 4, ∑ a ∈ Bg r, ∑ e ∈ E, T1.N a e ≤ b := by
        rw [← hsum_B_groups]
        calc ∑ a ∈ B, ∑ e ∈ E, T1.N a e ≤ ∑ a ∈ B, ∑ e ∈ E, T1.x a * T1.x e :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun e _ => T1.N_le_mul a e
          _ = (∑ a ∈ B, T1.x a) * b := by simp only [b, ← Finset.mul_sum, ← Finset.sum_mul]
          _ ≤ 1 * b := mul_le_mul_of_nonneg_right (by linarith [h1mb_eq, hb_nn]) hb_nn
          _ = b := one_mul b
      simp_rw [Finset.sum_add_distrib] at hsum4
      rw [hL] at hsum4
      have hY' : (∑ r : Fin 4, Yj r) + (∑ r : Fin 4, Yj (r + 3)) = 2 * ∑ r : Fin 4, Yj r := by
        rw [← Finset.sum_add_distrib]; exact hY
      linarith
    -- Part B: ∑_B x_a u1_a F_a = 0 gives ∑ Yj ≤ (1 + 2h/3) * Φ + h * b!
    have hY_le : ∑ r : Fin 4, Yj r ≤ (1 + (2 / 3 : ℝ) * (np.h : ℝ)) * (np.Phi : ℝ) + (np.h : ℝ) * (np.beta : ℝ) := by
      have hvir0 : ∑ a ∈ B, T1.x a * u1 a * T1.torque a = 0 :=
        Finset.sum_eq_zero fun a _ => by rw [hLS1.heq a, mul_zero]
      -- Expand ∑_{a ∈ B} ∑_{b'} N_{ab'} u1_a sin(θ_a - θ_b') = 0 into adjacent, same, opp, stray!
      have hexp0 : (∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1), T1.N a b' * (u1 a - u1 b') * Real.cos (u1 a - u1 b')) =
          (1 / 2 : ℝ) * (∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg r, T1.N a b' * (u1 a - u1 b') * Real.sin (u1 a - u1 b')) -
          (1 / 2 : ℝ) * (∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 2), T1.N a b' * (u1 a - u1 b') * Real.sin (u1 a - u1 b')) +
          (∑ a ∈ B, ∑ e ∈ E, T1.N a e * u1 a * Real.sin (T1.θ a - T1.θ e)) := by
        -- Rewrite ∑_B x_a u1_a F_a = ∑_r ∑_{a ∈ Bg r} (same + adj+1 + opp + adj+3 + stray) = 0!
        have htot : ∑ a ∈ B, T1.x a * u1 a * T1.torque a =
            (∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg r, T1.N a b' * u1 a * Real.sin (u1 a - u1 b')) +
            (∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1), T1.N a b' * u1 a * (-Real.cos (u1 a - u1 b'))) +
            (∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 2), T1.N a b' * u1 a * (-Real.sin (u1 a - u1 b'))) +
            (∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 3), T1.N a b' * u1 a * Real.cos (u1 a - u1 b')) +
            (∑ a ∈ B, ∑ e ∈ E, T1.N a e * u1 a * Real.sin (T1.θ a - T1.θ e)) := by
          rw [hsum_B_groups]
          have hrow : ∀ r : Fin 4, ∀ a ∈ Bg r, T1.x a * u1 a * T1.torque a =
              (∑ b' ∈ Bg r, T1.N a b' * u1 a * Real.sin (u1 a - u1 b')) +
              (∑ b' ∈ Bg (r + 1), T1.N a b' * u1 a * (-Real.cos (u1 a - u1 b'))) +
              (∑ b' ∈ Bg (r + 2), T1.N a b' * u1 a * (-Real.sin (u1 a - u1 b'))) +
              (∑ b' ∈ Bg (r + 3), T1.N a b' * u1 a * Real.cos (u1 a - u1 b')) +
              (∑ e ∈ E, T1.N a e * u1 a * Real.sin (T1.θ a - T1.θ e)) := by
            intro r a ha
            have hja : j1 a = r := (Finset.mem_filter.mp ha).2
            unfold Macrostate.torque
            rw [Finset.mul_sum]
            have huniv : (Finset.univ : Finset (Fin m)) = B ∪ E := by simp [E]
            have hdBE : Disjoint B E := disjoint_compl_right
            rw [huniv, Finset.sum_union hdBE, hsum_B_groups]
            rw [hfin4_sum_shift r]
            refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) (congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_) ?_) ?_
            · refine Finset.sum_congr rfl fun b' hb' => ?_
              rw [((hdiff_trig a b').1 (by rw [hja, (Finset.mem_filter.mp hb').2])).1]; unfold Macrostate.N; ring
            · refine Finset.sum_congr rfl fun b' hb' => ?_
              rw [((hdiff_trig a b').2.1 (by rw [hja, (Finset.mem_filter.mp hb').2])).1]; unfold Macrostate.N; ring
            · refine Finset.sum_congr rfl fun b' hb' => ?_
              rw [((hdiff_trig a b').2.2.1 (by rw [hja, (Finset.mem_filter.mp hb').2])).1]; unfold Macrostate.N; ring
            · refine Finset.sum_congr rfl fun b' hb' => ?_
              rw [((hdiff_trig a b').2.2.2 (by rw [hja, (Finset.mem_filter.mp hb').2])).1]; unfold Macrostate.N; ring
            · refine Finset.sum_congr rfl fun e _ => by unfold Macrostate.N; ring
          have h1 : ∑ r : Fin 4, ∑ a ∈ Bg r, T1.x a * u1 a * T1.torque a =
              ∑ r : Fin 4, ∑ a ∈ Bg r,
                ((∑ b' ∈ Bg r, T1.N a b' * u1 a * Real.sin (u1 a - u1 b')) +
                 (∑ b' ∈ Bg (r + 1), T1.N a b' * u1 a * (-Real.cos (u1 a - u1 b'))) +
                 (∑ b' ∈ Bg (r + 2), T1.N a b' * u1 a * (-Real.sin (u1 a - u1 b'))) +
                 (∑ b' ∈ Bg (r + 3), T1.N a b' * u1 a * Real.cos (u1 a - u1 b')) +
                 (∑ e ∈ E, T1.N a e * u1 a * Real.sin (T1.θ a - T1.θ e))) :=
            Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl (hrow r)
          rw [h1]; simp_rw [Finset.sum_add_distrib, ← hsum_B_groups]
        -- Pair same, opp, and (adj+1, adj+3) by swapping (a, b'):
        have hsame_pair : (∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg r, T1.N a b' * u1 a * Real.sin (u1 a - u1 b')) =
            (1 / 2 : ℝ) * ∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg r, T1.N a b' * (u1 a - u1 b') * Real.sin (u1 a - u1 b') := by
          have hsw : ∀ r : Fin 4, (∑ a ∈ Bg r, ∑ b' ∈ Bg r, T1.N a b' * u1 b' * Real.sin (u1 a - u1 b')) =
              -(∑ a ∈ Bg r, ∑ b' ∈ Bg r, T1.N a b' * u1 a * Real.sin (u1 a - u1 b')) := fun r => by
            rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun b' _ => ?_
            rw [T1.N_symm b' a, show u1 b' - u1 a = -(u1 a - u1 b') by ring, Real.sin_neg]; ring
          have hdiff : ∀ r : Fin 4, (∑ a ∈ Bg r, ∑ b' ∈ Bg r, T1.N a b' * (u1 a - u1 b') * Real.sin (u1 a - u1 b')) =
              2 * ∑ a ∈ Bg r, ∑ b' ∈ Bg r, T1.N a b' * u1 a * Real.sin (u1 a - u1 b') := fun r => by
            have hsp : (∑ a ∈ Bg r, ∑ b' ∈ Bg r, T1.N a b' * (u1 a - u1 b') * Real.sin (u1 a - u1 b')) =
                (∑ a ∈ Bg r, ∑ b' ∈ Bg r, T1.N a b' * u1 a * Real.sin (u1 a - u1 b')) -
                (∑ a ∈ Bg r, ∑ b' ∈ Bg r, T1.N a b' * u1 b' * Real.sin (u1 a - u1 b')) := by
              rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun b' _ => by ring
            rw [hsp, hsw r]; ring
          simp_rw [hdiff, ← Finset.mul_sum]; ring
        have hopp_pair : (∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 2), T1.N a b' * u1 a * (-Real.sin (u1 a - u1 b'))) =
            -(1 / 2 : ℝ) * ∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 2), T1.N a b' * (u1 a - u1 b') * Real.sin (u1 a - u1 b') := by
          have hsw : (∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 2), T1.N a b' * u1 b' * Real.sin (u1 a - u1 b')) =
              -(∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 2), T1.N a b' * u1 a * Real.sin (u1 a - u1 b')) := by
            have h1 : ∀ r : Fin 4, (∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 2), T1.N a b' * u1 b' * Real.sin (u1 a - u1 b')) =
                -(∑ a ∈ Bg (r + 2), ∑ b' ∈ Bg (r + 2 + 2), T1.N a b' * u1 a * Real.sin (u1 a - u1 b')) := fun r => by
              have hr2 : r + 2 + 2 = r := by fin_cases r <;> decide
              rw [hr2, Finset.sum_comm, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun b' _ => ?_
              rw [T1.N_symm b' a, show u1 b' - u1 a = -(u1 a - u1 b') by ring, Real.sin_neg]; ring
            simp_rw [h1, Finset.sum_neg_distrib]
            congr 1; rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp only [Fin.reduceAdd]; ring
          have hsp : (∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 2), T1.N a b' * (u1 a - u1 b') * Real.sin (u1 a - u1 b')) =
              (∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 2), T1.N a b' * u1 a * Real.sin (u1 a - u1 b')) -
              (∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 2), T1.N a b' * u1 b' * Real.sin (u1 a - u1 b')) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun b' _ => by ring
          have hneg : (∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 2), T1.N a b' * u1 a * (-Real.sin (u1 a - u1 b'))) =
              -(∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 2), T1.N a b' * u1 a * Real.sin (u1 a - u1 b')) := by
            simp_rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ =>
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b' _ => by ring
          rw [hneg, hsp, hsw]; ring
        have hadj_pair : (∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1), T1.N a b' * u1 a * (-Real.cos (u1 a - u1 b'))) +
            (∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 3), T1.N a b' * u1 a * Real.cos (u1 a - u1 b')) =
            -(∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1), T1.N a b' * (u1 a - u1 b') * Real.cos (u1 a - u1 b')) := by
          have hsw3 : (∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 3), T1.N a b' * u1 a * Real.cos (u1 a - u1 b')) =
              ∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1), T1.N a b' * u1 b' * Real.cos (u1 a - u1 b') := by
            have h1 : ∀ r : Fin 4, (∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 3), T1.N a b' * u1 a * Real.cos (u1 a - u1 b')) =
                ∑ a ∈ Bg (r + 3), ∑ b' ∈ Bg (r + 3 + 1), T1.N a b' * u1 b' * Real.cos (u1 a - u1 b') := fun r => by
              have hr : r + 3 + 1 = r := by fin_cases r <;> decide
              rw [hr, Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b' _ => ?_
              rw [T1.N_symm b' a, ← Real.cos_neg (u1 a - u1 b'), show -(u1 a - u1 b') = u1 b' - u1 a by ring]
            simp_rw [h1]
            rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp only [Fin.reduceAdd]; ring
          rw [hsw3, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun b' _ => by ring
        rw [hvir0] at htot
        linarith
      -- Bound each piece of ∑ Yj = ∑ N (u_a - u_b) cos + ∑ N (sin - (u_a - u_b) cos):
      have hY_split : ∑ r : Fin 4, Yj r =
          (∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1), T1.N a b' * (u1 a - u1 b') * Real.cos (u1 a - u1 b')) +
          (∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1), T1.N a b' * (Real.sin (u1 a - u1 b') - (u1 a - u1 b') * Real.cos (u1 a - u1 b'))) := by
        unfold Yj; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b' _ => by ring
      have h2h_le_pi : 2 * (np.h : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
      have hsame_bnd : (1 / 2 : ℝ) * (∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg r, T1.N a b' * (u1 a - u1 b') * Real.sin (u1 a - u1 b')) ≤ (np.Phi : ℝ) := by
        have h1 : ∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg r, T1.N a b' * (u1 a - u1 b') * Real.sin (u1 a - u1 b') ≤
            ∑ a ∈ B, ∑ b' ∈ B, T1.x a * T1.x b' * (u1 a - u1 b') ^ 2 := by
          rw [hsum_B_groups]
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun a ha => ?_
          have hsub : Bg r ⊆ B := Finset.filter_subset _ B
          calc ∑ b' ∈ Bg r, T1.N a b' * (u1 a - u1 b') * Real.sin (u1 a - u1 b')
              ≤ ∑ b' ∈ Bg r, T1.x a * T1.x b' * (u1 a - u1 b') ^ 2 := by
                refine Finset.sum_le_sum fun b' hb' => ?_
                have habs : |u1 a - u1 b'| ≤ Real.pi := by
                  have ha' := (Finset.mem_filter.mp ha).1; have hb'' := (Finset.mem_filter.mp hb').1
                  have h1' := (Finset.mem_filter.mp ha').2; have h2' := (Finset.mem_filter.mp hb'').2
                  calc |u1 a - u1 b'| ≤ |u1 a| + |u1 b'| := abs_sub _ _
                    _ ≤ 2 * (np.h : ℝ) := by linarith
                    _ ≤ Real.pi := h2h_le_pi
                have hms := TrigBounds.mul_sin_nonneg_and_le_sq habs
                have hN1 := T1.N_nonneg a b'; have hN2 := T1.N_le_mul a b'
                nlinarith
            _ ≤ ∑ b' ∈ B, T1.x a * T1.x b' * (u1 a - u1 b') ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun b' _ _ =>
                  mul_nonneg (mul_nonneg (T1.hx_nonneg a) (T1.hx_nonneg b')) (sq_nonneg _)
        linarith [double_sum_sq_diff_le T1 B u1]
      have hopp_nn : 0 ≤ ∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 2), T1.N a b' * (u1 a - u1 b') * Real.sin (u1 a - u1 b') := by
        refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b' hb' => ?_
        have habs : |u1 a - u1 b'| ≤ Real.pi := by
          have h1' := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
          have h2' := (Finset.mem_filter.mp (Finset.mem_filter.mp hb').1).2
          calc |u1 a - u1 b'| ≤ |u1 a| + |u1 b'| := abs_sub _ _
            _ ≤ 2 * (np.h : ℝ) := by linarith
            _ ≤ Real.pi := h2h_le_pi
        have hms := (TrigBounds.mul_sin_nonneg_and_le_sq habs).1
        have hN := T1.N_nonneg a b'
        nlinarith
      have hstray_bnd : ∑ a ∈ B, ∑ e ∈ E, T1.N a e * u1 a * Real.sin (T1.θ a - T1.θ e) ≤ (np.h : ℝ) * (np.beta : ℝ) := by
        calc ∑ a ∈ B, ∑ e ∈ E, T1.N a e * u1 a * Real.sin (T1.θ a - T1.θ e)
            ≤ ∑ a ∈ B, ∑ e ∈ E, T1.x a * T1.x e * (np.h : ℝ) := by
              refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun e _ => ?_
              have hu : |u1 a| ≤ (np.h : ℝ) := (Finset.mem_filter.mp ha).2
              have hsin : |Real.sin (T1.θ a - T1.θ e)| ≤ 1 := Real.abs_sin_le_one _
              have h1 : u1 a * Real.sin (T1.θ a - T1.θ e) ≤ (np.h : ℝ) := by
                calc u1 a * Real.sin (T1.θ a - T1.θ e) ≤ |u1 a * Real.sin (T1.θ a - T1.θ e)| := le_abs_self _
                  _ = |u1 a| * |Real.sin (T1.θ a - T1.θ e)| := abs_mul _ _
                  _ ≤ (np.h : ℝ) * 1 := mul_le_mul hu hsin (abs_nonneg _) (le_of_lt hSc.hh_pos)
                  _ = (np.h : ℝ) := mul_one _
              have hN1 := T1.N_nonneg a e; have hN2 := T1.N_le_mul a e
              nlinarith [hSc.hh_pos]
          _ = (∑ a ∈ B, T1.x a) * b * (np.h : ℝ) := by
              simp only [b, ← Finset.sum_mul, ← Finset.mul_sum]
          _ ≤ 1 * (np.beta : ℝ) * (np.h : ℝ) := by
              have h1 : ∑ a ∈ B, T1.x a ≤ 1 := by linarith [h1mb_eq, hb_nn]
              have h2 : (∑ a ∈ B, T1.x a) * b ≤ 1 * (np.beta : ℝ) :=
                mul_le_mul h1 hb_le hb_nn (by norm_num)
              exact mul_le_mul_of_nonneg_right h2 (le_of_lt hSc.hh_pos)
          _ = (np.h : ℝ) * (np.beta : ℝ) := by ring
      have hrem_bnd : ∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1),
          T1.N a b' * (Real.sin (u1 a - u1 b') - (u1 a - u1 b') * Real.cos (u1 a - u1 b')) ≤
          (2 / 3 : ℝ) * (np.h : ℝ) * (np.Phi : ℝ) := by
        -- Each term ≤ (2h/3) * N_{ab'} * (u_a - u_b)^2, summed over unordered adjacent pairs (at most 1/2 of B × B)!
        -- Wait: each pair {a, b'} with a ∈ Bg r, b' ∈ Bg (r+1) appears ONCE in ∑_r ∑_{Bg r} ∑_{Bg(r+1)},
        -- while in ∑_{B} ∑_{B} BOTH (a, b') and (b', a) appear! So ∑_{adj} ≤ (1/2) ∑_{B×B} ≤ Φ!
        have hhalf : 2 * ∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1), T1.x a * T1.x b' * (u1 a - u1 b') ^ 2 ≤
            ∑ a ∈ B, ∑ b' ∈ B, T1.x a * T1.x b' * (u1 a - u1 b') ^ 2 := by
          have hsw : ∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1), T1.x a * T1.x b' * (u1 a - u1 b') ^ 2 =
              ∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 3), T1.x a * T1.x b' * (u1 a - u1 b') ^ 2 := by
            have h1 : ∀ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1), T1.x a * T1.x b' * (u1 a - u1 b') ^ 2 =
                ∑ a ∈ Bg (r + 1), ∑ b' ∈ Bg (r + 1 + 3), T1.x a * T1.x b' * (u1 a - u1 b') ^ 2 := fun r => by
              have hr : r + 1 + 3 = r := by fin_cases r <;> decide
              rw [hr, Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b' _ => by ring
            simp_rw [h1]; rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp only [Fin.reduceAdd]; ring
          have h2 : 2 * ∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1), T1.x a * T1.x b' * (u1 a - u1 b') ^ 2 =
              ∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1) ∪ Bg (r + 3), T1.x a * T1.x b' * (u1 a - u1 b') ^ 2 := by
            have hd : ∀ r : Fin 4, Disjoint (Bg (r + 1)) (Bg (r + 3)) := fun r => hB_disj _ _ (by fin_cases r <;> decide)
            simp_rw [Finset.sum_union (hd _), Finset.sum_add_distrib]
            linarith
          rw [h2, hsum_B_groups]
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun a _ => ?_
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.union_subset (Finset.filter_subset _ B) (Finset.filter_subset _ B)
          · intro b' _ _; exact mul_nonneg (mul_nonneg (T1.hx_nonneg a) (T1.hx_nonneg b')) (sq_nonneg _)
        have hpt_le : ∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1),
            T1.N a b' * (Real.sin (u1 a - u1 b') - (u1 a - u1 b') * Real.cos (u1 a - u1 b')) ≤
            (2 / 3 : ℝ) * (np.h : ℝ) * ∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1), T1.x a * T1.x b' * (u1 a - u1 b') ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a ha => ?_
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b' hb' => ?_
          have habs : |u1 a - u1 b'| ≤ 2 * (np.h : ℝ) := by
            have h1' := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
            have h2' := (Finset.mem_filter.mp (Finset.mem_filter.mp hb').1).2
            linarith [abs_sub (u1 a) (u1 b')]
          have hcub := le_trans (le_abs_self _) (TrigBounds.abs_sin_sub_mul_cos_le (u1 a - u1 b'))
          have h3 : |u1 a - u1 b'| ^ 3 / 3 ≤ (2 / 3 : ℝ) * (np.h : ℝ) * (u1 a - u1 b') ^ 2 := by
            rw [← sq_abs (u1 a - u1 b')]; nlinarith [sq_nonneg |u1 a - u1 b'|]
          have hN1 := T1.N_nonneg a b'; have hN2 := T1.N_le_mul a b'
          have hsc_nn : 0 ≤ (2 / 3 : ℝ) * (np.h : ℝ) * (u1 a - u1 b') ^ 2 := by
            have := hSc.hh_pos; positivity
          nlinarith
        have hPhi_bnd : ∑ r : Fin 4, ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1), T1.x a * T1.x b' * (u1 a - u1 b') ^ 2 ≤ (np.Phi : ℝ) := by
          linarith [double_sum_sq_diff_le T1 B u1]
        nlinarith [hSc.hh_pos]
      rw [hY_split, hexp0]; linarith
    -- Part C: Ocj r ≥ (1 - 2 h^2) * Oj r => (1 - 2 h^2) * (Oj 0 + Oj 1) ≤ Ocj 0 + Ocj 1 ≤ ∑ Yj + b/2!
    have hOc_ge : ∀ r : Fin 4, (1 - 2 * (np.h : ℝ) ^ 2) * Oj r ≤ Ocj r := fun r => by
      unfold Oj Ocj; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b' hb' => ?_
      have habs : |u1 a - u1 b'| ≤ 2 * (np.h : ℝ) := by
        have h1' := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
        have h2' := (Finset.mem_filter.mp (Finset.mem_filter.mp hb').1).2
        linarith [abs_sub (u1 a) (u1 b')]
      have hcos := TrigBounds.cos_ge_one_sub_half_sq (u1 a - u1 b')
      have hsq : (u1 a - u1 b') ^ 2 ≤ 4 * (np.h : ℝ) ^ 2 := by
        rw [← sq_abs (u1 a - u1 b')]; nlinarith [abs_nonneg (u1 a - u1 b'), hSc.hh_pos]
      have hN := T1.N_nonneg a b'
      nlinarith
    have h1 := hOc_ge 0; have h2 := hOc_ge 1
    have hpos := hSc.h1_2h2
    nlinarith [hSc.hOstar_bnd]
  -- 7. Cut balance |K r - K (r + 3)| ≤ Φ/2 + 2 h Oj r + X1 r * b AND degree bound on each group!
  have hcut_bal : ∀ r : Fin 4, |K r - K (r + 3)| ≤ (np.Phi : ℝ) / 2 + 2 * (np.h : ℝ) * Oj r + X1 r * b := by
    intro r
    -- Summing x_a F_a = 0 over a ∈ Bg r cancels internal terms:
    -- K r - K (r+3) = ∑_{r,r+1} N (1 - cos d) - ∑_{r,r+3} N (1 - cos d) - ∑_{r,r+2} N sin d + ∑_{r,E} N sin!
    have hF0 : ∑ a ∈ Bg r, T1.x a * T1.torque a = 0 := Finset.sum_eq_zero fun a _ => by rw [hLS1.heq a, mul_zero]
    have hbal_eq : K r - K (r + 3) =
        (∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1), T1.N a b' * (1 - Real.cos (u1 a - u1 b'))) -
        (∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 3), T1.N a b' * (1 - Real.cos (u1 a - u1 b'))) -
        (∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 2), T1.N a b' * Real.sin (u1 a - u1 b')) +
        (∑ a ∈ Bg r, ∑ e ∈ E, T1.N a e * Real.sin (T1.θ a - T1.θ e)) := by
      have hrow : ∀ a ∈ Bg r, T1.x a * T1.torque a =
          (∑ b' ∈ Bg r, T1.N a b' * Real.sin (u1 a - u1 b')) +
          (∑ b' ∈ Bg (r + 1), T1.N a b' * (-Real.cos (u1 a - u1 b'))) +
          (∑ b' ∈ Bg (r + 2), T1.N a b' * (-Real.sin (u1 a - u1 b'))) +
          (∑ b' ∈ Bg (r + 3), T1.N a b' * Real.cos (u1 a - u1 b')) +
          (∑ e ∈ E, T1.N a e * Real.sin (T1.θ a - T1.θ e)) := by
        intro a ha; have hja : j1 a = r := (Finset.mem_filter.mp ha).2
        unfold Macrostate.torque; rw [Finset.mul_sum]
        have huniv : (Finset.univ : Finset (Fin m)) = B ∪ E := by simp [E]
        rw [huniv, Finset.sum_union disjoint_compl_right, hsum_B_groups]
        rw [hfin4_sum_shift r]
        refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) (congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_) ?_) ?_
        · refine Finset.sum_congr rfl fun b' hb' => ?_
          rw [((hdiff_trig a b').1 (by rw [hja, (Finset.mem_filter.mp hb').2])).1]; unfold Macrostate.N; ring
        · refine Finset.sum_congr rfl fun b' hb' => ?_
          rw [((hdiff_trig a b').2.1 (by rw [hja, (Finset.mem_filter.mp hb').2])).1]; unfold Macrostate.N; ring
        · refine Finset.sum_congr rfl fun b' hb' => ?_
          rw [((hdiff_trig a b').2.2.1 (by rw [hja, (Finset.mem_filter.mp hb').2])).1]; unfold Macrostate.N; ring
        · refine Finset.sum_congr rfl fun b' hb' => ?_
          rw [((hdiff_trig a b').2.2.2 (by rw [hja, (Finset.mem_filter.mp hb').2])).1]; unfold Macrostate.N; ring
        · refine Finset.sum_congr rfl fun e _ => by unfold Macrostate.N; ring
      have hint0 : ∑ a ∈ Bg r, ∑ b' ∈ Bg r, T1.N a b' * Real.sin (u1 a - u1 b') = 0 := by
        have hsw : (∑ a ∈ Bg r, ∑ b' ∈ Bg r, T1.N a b' * Real.sin (u1 a - u1 b')) =
            -(∑ a ∈ Bg r, ∑ b' ∈ Bg r, T1.N a b' * Real.sin (u1 a - u1 b')) := by
          conv_lhs => rw [Finset.sum_comm]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [T1.N_symm b' a, show u1 b' - u1 a = -(u1 a - u1 b') by ring, Real.sin_neg]; ring
        linarith
      have hK3 : K (r + 3) = ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 3), T1.N a b' := by
        unfold K; rw [Finset.sum_comm]
        have hr : r + 3 + 1 = r := by fin_cases r <;> decide
        rw [hr]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b' _ => T1.N_symm b' a
      have hsum_eq := Finset.sum_congr rfl hrow
      rw [hF0] at hsum_eq
      simp_rw [Finset.sum_add_distrib, hint0, zero_add] at hsum_eq
      -- Rewrite -cos = (1 - cos) - 1 and +cos = 1 - (1 - cos)
      have h1 : (∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1), T1.N a b' * (-Real.cos (u1 a - u1 b'))) =
          (∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1), T1.N a b' * (1 - Real.cos (u1 a - u1 b'))) - K r := by
        unfold K; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun b' _ => by ring
      have h3 : (∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 3), T1.N a b' * Real.cos (u1 a - u1 b')) =
          K (r + 3) - (∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 3), T1.N a b' * (1 - Real.cos (u1 a - u1 b'))) := by
        rw [hK3, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun b' _ => by ring
      have h2 : (∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 2), T1.N a b' * (-Real.sin (u1 a - u1 b'))) =
          -(∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 2), T1.N a b' * Real.sin (u1 a - u1 b')) := by
        simp_rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b' _ => by ring
      rw [h1, h2, h3] at hsum_eq; linarith
    -- Bound the 3 error pieces in hbal_eq:
    have hcos_sum : (∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1), T1.N a b' * (1 - Real.cos (u1 a - u1 b'))) +
        (∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 3), T1.N a b' * (1 - Real.cos (u1 a - u1 b'))) ≤ (np.Phi : ℝ) / 2 := by
      -- Disjoint subsets of B × B, symmetric! So 2 * (sum) ≤ (1/2) ∑_{B×B} x_a x_b (u_a - u_b)^2 ≤ Φ!
      have hd13 : Disjoint (Bg (r + 1)) (Bg (r + 3)) := hB_disj _ _ (by fin_cases r <;> decide)
      have hcomb : (∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1), T1.N a b' * (1 - Real.cos (u1 a - u1 b'))) +
          (∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 3), T1.N a b' * (1 - Real.cos (u1 a - u1 b'))) ≤
          (1 / 2 : ℝ) * ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1) ∪ Bg (r + 3), T1.x a * T1.x b' * (u1 a - u1 b') ^ 2 := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.sum_union hd13, mul_add, Finset.mul_sum, Finset.mul_sum]
        refine add_le_add ?_ ?_
        · refine Finset.sum_le_sum fun b' _ => ?_
          have h1 := TrigBounds.one_sub_cos_le_half_sq (u1 a - u1 b')
          have hN1 := T1.N_nonneg a b'; have hN2 := T1.N_le_mul a b'
          nlinarith [sq_nonneg (u1 a - u1 b')]
        · refine Finset.sum_le_sum fun b' _ => ?_
          have h1 := TrigBounds.one_sub_cos_le_half_sq (u1 a - u1 b')
          have hN1 := T1.N_nonneg a b'; have hN2 := T1.N_le_mul a b'
          nlinarith [sq_nonneg (u1 a - u1 b')]
      have h2le : 2 * ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1) ∪ Bg (r + 3), T1.x a * T1.x b' * (u1 a - u1 b') ^ 2 ≤
          ∑ a ∈ B, ∑ b' ∈ B, T1.x a * T1.x b' * (u1 a - u1 b') ^ 2 := by
        have hdisj_r : Disjoint (Bg r) (Bg (r + 1) ∪ Bg (r + 3)) :=
          Finset.disjoint_union_right.mpr ⟨hB_disj _ _ (by fin_cases r <;> decide), hB_disj _ _ (by fin_cases r <;> decide)⟩
        have hsw : ∑ a ∈ Bg (r + 1) ∪ Bg (r + 3), ∑ b' ∈ Bg r, T1.x a * T1.x b' * (u1 a - u1 b') ^ 2 =
            ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1) ∪ Bg (r + 3), T1.x a * T1.x b' * (u1 a - u1 b') ^ 2 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b' _ => by ring
        have hsub1 : Bg r ⊆ B := Finset.filter_subset _ B
        have hsub2 : Bg (r + 1) ∪ Bg (r + 3) ⊆ B := Finset.union_subset (Finset.filter_subset _ B) (Finset.filter_subset _ B)
        have hA : ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1) ∪ Bg (r + 3), T1.x a * T1.x b' * (u1 a - u1 b') ^ 2 ≤
            ∑ a ∈ Bg r, ∑ b' ∈ B, T1.x a * T1.x b' * (u1 a - u1 b') ^ 2 :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun b' _ _ =>
            mul_nonneg (mul_nonneg (T1.hx_nonneg a) (T1.hx_nonneg b')) (sq_nonneg _)
        have hB' : ∑ a ∈ Bg (r + 1) ∪ Bg (r + 3), ∑ b' ∈ Bg r, T1.x a * T1.x b' * (u1 a - u1 b') ^ 2 ≤
            ∑ a ∈ Bg (r + 1) ∪ Bg (r + 3), ∑ b' ∈ B, T1.x a * T1.x b' * (u1 a - u1 b') ^ 2 :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun b' _ _ =>
            mul_nonneg (mul_nonneg (T1.hx_nonneg a) (T1.hx_nonneg b')) (sq_nonneg _)
        have hU : (∑ a ∈ Bg r, ∑ b' ∈ B, T1.x a * T1.x b' * (u1 a - u1 b') ^ 2) +
            (∑ a ∈ Bg (r + 1) ∪ Bg (r + 3), ∑ b' ∈ B, T1.x a * T1.x b' * (u1 a - u1 b') ^ 2) ≤
            ∑ a ∈ B, ∑ b' ∈ B, T1.x a * T1.x b' * (u1 a - u1 b') ^ 2 := by
          rw [← Finset.sum_union hdisj_r]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hsub1 hsub2) fun a _ _ =>
            Finset.sum_nonneg fun b' _ => mul_nonneg (mul_nonneg (T1.hx_nonneg a) (T1.hx_nonneg b')) (sq_nonneg _)
        linarith
      linarith [double_sum_sq_diff_le T1 B u1]
    have hcos_nn1 : 0 ≤ ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1), T1.N a b' * (1 - Real.cos (u1 a - u1 b')) :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b' _ => mul_nonneg (T1.N_nonneg a b') (by linarith [Real.cos_le_one (u1 a - u1 b')])
    have hcos_nn3 : 0 ≤ ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 3), T1.N a b' * (1 - Real.cos (u1 a - u1 b')) :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b' _ => mul_nonneg (T1.N_nonneg a b') (by linarith [Real.cos_le_one (u1 a - u1 b')])
    have hopp_sin : |∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 2), T1.N a b' * Real.sin (u1 a - u1 b')| ≤ 2 * (np.h : ℝ) * Oj r := by
      calc |∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 2), T1.N a b' * Real.sin (u1 a - u1 b')|
          ≤ ∑ a ∈ Bg r, |∑ b' ∈ Bg (r + 2), T1.N a b' * Real.sin (u1 a - u1 b')| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 2), |T1.N a b' * Real.sin (u1 a - u1 b')| :=
            Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 2), T1.N a b' * (2 * (np.h : ℝ)) := by
            refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b' hb' => ?_
            rw [abs_mul, abs_of_nonneg (T1.N_nonneg a b')]
            have h1' := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
            have h2' := (Finset.mem_filter.mp (Finset.mem_filter.mp hb').1).2
            have hs : |Real.sin (u1 a - u1 b')| ≤ 2 * (np.h : ℝ) :=
              le_trans (TrigBounds.abs_sin_le_abs _) (by linarith [abs_sub (u1 a) (u1 b')])
            exact mul_le_mul_of_nonneg_left hs (T1.N_nonneg a b')
        _ = 2 * (np.h : ℝ) * Oj r := by unfold Oj; simp_rw [← Finset.sum_mul]; ring
    have hstray_sin : |∑ a ∈ Bg r, ∑ e ∈ E, T1.N a e * Real.sin (T1.θ a - T1.θ e)| ≤ X1 r * b := by
      calc |∑ a ∈ Bg r, ∑ e ∈ E, T1.N a e * Real.sin (T1.θ a - T1.θ e)|
          ≤ ∑ a ∈ Bg r, ∑ e ∈ E, |T1.N a e * Real.sin (T1.θ a - T1.θ e)| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ a ∈ Bg r, ∑ e ∈ E, T1.x a * T1.x e := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun e _ => ?_
            rw [abs_mul, abs_of_nonneg (T1.N_nonneg a e)]
            have hN1 := T1.N_nonneg a e; have hN2 := T1.N_le_mul a e
            nlinarith [Real.abs_sin_le_one (T1.θ a - T1.θ e)]
        _ = X1 r * b := by simp only [X1, b, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hbal_eq]
    have h1 : |(∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1), T1.N a b' * (1 - Real.cos (u1 a - u1 b'))) -
        (∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 3), T1.N a b' * (1 - Real.cos (u1 a - u1 b')))| ≤ (np.Phi : ℝ) / 2 := by
      rw [abs_le]; constructor <;> linarith
    calc |(∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1), T1.N a b' * (1 - Real.cos (u1 a - u1 b'))) -
          (∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 3), T1.N a b' * (1 - Real.cos (u1 a - u1 b'))) -
          (∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 2), T1.N a b' * Real.sin (u1 a - u1 b')) +
          (∑ a ∈ Bg r, ∑ e ∈ E, T1.N a e * Real.sin (T1.θ a - T1.θ e))|
        ≤ |(∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1), T1.N a b' * (1 - Real.cos (u1 a - u1 b'))) -
           (∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 3), T1.N a b' * (1 - Real.cos (u1 a - u1 b'))) -
           (∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 2), T1.N a b' * Real.sin (u1 a - u1 b'))| +
          |∑ a ∈ Bg r, ∑ e ∈ E, T1.N a e * Real.sin (T1.θ a - T1.θ e)| := abs_add_le _ _
      _ ≤ |(∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1), T1.N a b' * (1 - Real.cos (u1 a - u1 b'))) -
           (∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 3), T1.N a b' * (1 - Real.cos (u1 a - u1 b')))| +
          |∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 2), T1.N a b' * Real.sin (u1 a - u1 b')| +
          |∑ a ∈ Bg r, ∑ e ∈ E, T1.N a e * Real.sin (T1.θ a - T1.θ e)| := by
            have hab := abs_sub
              ((∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1), T1.N a b' * (1 - Real.cos (u1 a - u1 b'))) -
               (∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 3), T1.N a b' * (1 - Real.cos (u1 a - u1 b'))))
              (∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 2), T1.N a b' * Real.sin (u1 a - u1 b'))
            linarith
      _ ≤ (np.Phi : ℝ) / 2 + 2 * (np.h : ℝ) * Oj r + X1 r * b := by linarith
  -- 8. Group degree identity: μ * X1 r ≤ X1 r ^ 2 + K r + K (r + 3) + Oj r + X1 r * b!
  have hdeg_grp : ∀ r : Fin 4, (np.mu : ℝ) * X1 r ≤ X1 r ^ 2 + K r + K (r + 3) + Oj r + X1 r * b := by
    intro r
    have h1 : (np.mu : ℝ) * X1 r ≤ ∑ a ∈ Bg r, T1.x a * T1.deg a := by
      unfold X1; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hLS1.hdeg a) (T1.hx_nonneg a)
    have h2 : ∑ a ∈ Bg r, T1.x a * T1.deg a =
        (∑ a ∈ Bg r, ∑ b' ∈ Bg r, T1.N a b') + K r + Oj r + K (r + 3) + ∑ a ∈ Bg r, ∑ e ∈ E, T1.N a e := by
      have hK3 : K (r + 3) = ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 3), T1.N a b' := by
        unfold K; rw [Finset.sum_comm]; have hr : r + 3 + 1 = r := by fin_cases r <;> decide
        rw [hr]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b' _ => T1.N_symm b' a
      have hrow : ∀ a ∈ Bg r, T1.x a * T1.deg a =
          (∑ b' ∈ Bg r, T1.N a b') + (∑ b' ∈ Bg (r + 1), T1.N a b') +
          (∑ b' ∈ Bg (r + 2), T1.N a b') + (∑ b' ∈ Bg (r + 3), T1.N a b') + ∑ e ∈ E, T1.N a e := by
        intro a _; unfold Macrostate.deg; rw [Finset.mul_sum]
        have huniv : (Finset.univ : Finset (Fin m)) = B ∪ E := by simp [E]
        rw [huniv, Finset.sum_union disjoint_compl_right, hsum_B_groups]
        rw [hfin4_sum_shift r]
        refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) (congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_) ?_) ?_ <;>
          (refine Finset.sum_congr rfl fun b' _ => by unfold Macrostate.N; ring)
      rw [Finset.sum_congr rfl hrow]; simp_rw [Finset.sum_add_distrib]
      rw [hK3]
    have hsame : ∑ a ∈ Bg r, ∑ b' ∈ Bg r, T1.N a b' ≤ X1 r ^ 2 := by
      calc ∑ a ∈ Bg r, ∑ b' ∈ Bg r, T1.N a b' ≤ ∑ a ∈ Bg r, ∑ b' ∈ Bg r, T1.x a * T1.x b' :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b' _ => T1.N_le_mul a b'
        _ = X1 r ^ 2 := by unfold X1; simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    have hstray : ∑ a ∈ Bg r, ∑ e ∈ E, T1.N a e ≤ X1 r * b := by
      calc ∑ a ∈ Bg r, ∑ e ∈ E, T1.N a e ≤ ∑ a ∈ Bg r, ∑ e ∈ E, T1.x a * T1.x e :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun e _ => T1.N_le_mul a e
        _ = X1 r * b := by simp only [X1, b, ← Finset.mul_sum, ← Finset.sum_mul]
    linarith
  have hK_le : ∀ r : Fin 4, K r ≤ X1 r * X1 (r + 1) := fun r => by
    calc K r ≤ ∑ a ∈ Bg r, ∑ b' ∈ Bg (r + 1), T1.x a * T1.x b' :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b' _ => T1.N_le_mul a b'
      _ = X1 r * X1 (r + 1) := by unfold X1; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hOj_nn : ∀ r : Fin 4, 0 ≤ Oj r := fun r =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b' _ => T1.N_nonneg a b'
  have hOj_le : ∀ r : Fin 4, Oj r ≤ (np.Ostar : ℝ) := fun r => by
    have h4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by rcases r with ⟨v, hv⟩; interval_cases v <;> simp
    rcases h4 with rfl | rfl | rfl | rfl
    · linarith [hOj_nn 1]
    · linarith [hOj_nn 0]
    · rw [show (2 : Fin 4) = 0 + 2 by decide, hOj_symm 0]; linarith [hOj_nn 1]
    · rw [show (3 : Fin 4) = 1 + 2 by decide, hOj_symm 1]; linarith [hOj_nn 0]
  -- 9. UNIVERSAL 4-LINE COARSE FLOOR m_0 ≤ X1 r!!
  have hX1_m0 : ∀ r : Fin 4, (np.m0 : ℝ) ≤ X1 r := by
    -- Step 9a: Fourier cap X1 r ≤ M_coarse = 1/4 + (1-μ)/2 + h2_cap/4 + α + β!
    have hMcoarse : ∀ r : Fin 4, X1 r ≤ 1 / 4 + (1 - (np.mu : ℝ)) / 2 + (np.h2Cap : ℝ) / 4 + (np.alpha : ℝ) + (np.beta : ℝ) := by
      intro r
      have hr1 := OrderBounds.norm_rho1_le hSc.hmu_gt T1 hLS1 hD4_pos1
      have hlin := OrderBounds.linear_order_bound hSc.hmu_gt T1 hLS1 hD4_pos1
      have hr2 : ‖T1.rho 2‖ ≤ (np.h2Cap : ℝ) := by
        have h1 : (2 - 12 * (1 - (np.mu : ℝ)) ^ 2) * ‖T1.rho 2‖ ^ 2 ≤ 16 * (1 - (np.mu : ℝ)) ^ 2 - 1 := by
          linarith [sq_nonneg ‖T1.rho 1‖]
        have hsq : ‖T1.rho 2‖ ^ 2 ≤ (np.h2Cap : ℝ) ^ 2 := by nlinarith [hSc.hA0_pos, hSc.hh2_bnd]
        exact le_of_sq_le_sq hsq (le_of_lt hSc.hh2_pos)
      -- Fourier inversion on the 4 corners: 4 X1 r = (1 - b) + Re(i^{-r} Xhat_1) + Re((-1)^r Xhat_2) + Re((-i)^{-r} Xhat_3)
      -- Explicitly: for any cluster a ∈ B, (1 + cos(π/2*(j1 a - r)) + cos(π*(j1 a - r)) + cos(3π/2*(j1 a - r))) / 4 = 1_{j1 a = r}!
      -- Even simpler: Re(∑_{l=0}^3 e^{-i l r π/2} e^{i l j π/2}) = 4 if j = r else 0!
      let Xhat : ℤ → ℂ := fun l => ∑ s : Fin 4, (X1 s : ℂ) * Complex.exp (Complex.I * ((l : ℝ) * (s.val : ℝ) * (Real.pi / 2)))
      have hinv : (4 : ℝ) * X1 r = (Xhat 0 + Complex.exp (Complex.I * (-(r.val : ℝ) * (Real.pi / 2))) * Xhat 1 +
          Complex.exp (Complex.I * (-(2 * (r.val : ℝ)) * (Real.pi / 2))) * Xhat 2 +
          Complex.exp (Complex.I * (-(3 * (r.val : ℝ)) * (Real.pi / 2))) * Xhat 3).re := by
        have hsum_c : (Xhat 0 + Complex.exp (Complex.I * (-(r.val : ℝ) * (Real.pi / 2))) * Xhat 1 +
            Complex.exp (Complex.I * (-(2 * (r.val : ℝ)) * (Real.pi / 2))) * Xhat 2 +
            Complex.exp (Complex.I * (-(3 * (r.val : ℝ)) * (Real.pi / 2))) * Xhat 3) =
            (4 * X1 r : ℂ) := by
          simp only [Xhat, Finset.mul_sum, ← Finset.sum_add_distrib]
          have hterm : ∀ s : Fin 4,
              (X1 s : ℂ) * Complex.exp (Complex.I * (((0 : ℤ) : ℝ) * (s.val : ℝ) * (Real.pi / 2))) +
              Complex.exp (Complex.I * (-(r.val : ℝ) * (Real.pi / 2))) * ((X1 s : ℂ) * Complex.exp (Complex.I * (((1 : ℤ) : ℝ) * (s.val : ℝ) * (Real.pi / 2)))) +
              Complex.exp (Complex.I * (-(2 * (r.val : ℝ)) * (Real.pi / 2))) * ((X1 s : ℂ) * Complex.exp (Complex.I * (((2 : ℤ) : ℝ) * (s.val : ℝ) * (Real.pi / 2)))) +
              Complex.exp (Complex.I * (-(3 * (r.val : ℝ)) * (Real.pi / 2))) * ((X1 s : ℂ) * Complex.exp (Complex.I * (((3 : ℤ) : ℝ) * (s.val : ℝ) * (Real.pi / 2)))) =
              if s = r then (4 * X1 s : ℂ) else 0 := by
            intro s
            have hpow : ∀ l : ℕ,
                Complex.exp (Complex.I * (-(l * (r.val : ℝ)) * (Real.pi / 2))) *
                Complex.exp (Complex.I * (((l : ℤ) : ℝ) * (s.val : ℝ) * (Real.pi / 2))) =
                (Complex.exp (Complex.I * (((s.val : ℝ) - (r.val : ℝ)) * (Real.pi / 2)))) ^ l := fun l => by
              rw [← Complex.exp_add, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
            set ζ : ℂ := Complex.exp (Complex.I * (((s.val : ℝ) - (r.val : ℝ)) * (Real.pi / 2)))
            have h4 : (X1 s : ℂ) * Complex.exp (Complex.I * (((0 : ℤ) : ℝ) * (s.val : ℝ) * (Real.pi / 2))) +
                Complex.exp (Complex.I * (-(r.val : ℝ) * (Real.pi / 2))) * ((X1 s : ℂ) * Complex.exp (Complex.I * (((1 : ℤ) : ℝ) * (s.val : ℝ) * (Real.pi / 2)))) +
                Complex.exp (Complex.I * (-(2 * (r.val : ℝ)) * (Real.pi / 2))) * ((X1 s : ℂ) * Complex.exp (Complex.I * (((2 : ℤ) : ℝ) * (s.val : ℝ) * (Real.pi / 2)))) +
                Complex.exp (Complex.I * (-(3 * (r.val : ℝ)) * (Real.pi / 2))) * ((X1 s : ℂ) * Complex.exp (Complex.I * (((3 : ℤ) : ℝ) * (s.val : ℝ) * (Real.pi / 2)))) =
                (X1 s : ℂ) * (1 + ζ + ζ ^ 2 + ζ ^ 3) := by
              have h0 : Complex.exp (Complex.I * (((0 : ℤ) : ℝ) * (s.val : ℝ) * (Real.pi / 2))) = 1 := by
                simp
              have hp1 : Complex.exp (Complex.I * (-(r.val : ℝ) * (Real.pi / 2))) *
                  Complex.exp (Complex.I * (((1 : ℤ) : ℝ) * (s.val : ℝ) * (Real.pi / 2))) = ζ := by
                simpa [ζ] using hpow 1
              have hp2 : Complex.exp (Complex.I * (-(2 * (r.val : ℝ)) * (Real.pi / 2))) *
                  Complex.exp (Complex.I * (((2 : ℤ) : ℝ) * (s.val : ℝ) * (Real.pi / 2))) = ζ ^ 2 := by
                simpa [ζ] using hpow 2
              have hp3 : Complex.exp (Complex.I * (-(3 * (r.val : ℝ)) * (Real.pi / 2))) *
                  Complex.exp (Complex.I * (((3 : ℤ) : ℝ) * (s.val : ℝ) * (Real.pi / 2))) = ζ ^ 3 := by
                simpa [ζ] using hpow 3
              linear_combination (X1 s : ℂ) * h0 + (X1 s : ℂ) * hp1 + (X1 s : ℂ) * hp2 + (X1 s : ℂ) * hp3
            rw [h4]
            by_cases hsr : s = r
            · subst hsr; simp only [↓reduceIte, ζ, sub_self, zero_mul, mul_zero, Complex.exp_zero]; ring
            · simp only [hsr, ↓reduceIte]
              have hζ4 : ζ ^ 4 = 1 := by
                simp only [ζ, ← Complex.exp_nat_mul]
                have harg : (4 : ℕ) * (Complex.I * (((s.val : ℝ) - (r.val : ℝ)) * (Real.pi / 2))) =
                    (((s.val : ℤ) - (r.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
                rw [harg, Complex.exp_int_mul_two_pi_mul_I]
              have hζ_ne1 : ζ ≠ 1 := by
                intro h1
                have hre : ζ.re = 1 := by rw [h1]; simp
                have hcos : Real.cos (((s.val : ℝ) - (r.val : ℝ)) * (Real.pi / 2)) = 1 := by
                  have hz : Complex.I * ((((s.val : ℝ) - (r.val : ℝ)) * (Real.pi / 2) : ℝ) : ℂ) =
                      ((((s.val : ℝ) - (r.val : ℝ)) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I := mul_comm _ _
                  have hre' : ζ.re = Real.cos (((s.val : ℝ) - (r.val : ℝ)) * (Real.pi / 2)) := by
                    dsimp only [ζ]; rw [show Complex.I * (((s.val : ℝ) - (r.val : ℝ)) * (Real.pi / 2)) =
                      ((((s.val : ℝ) - (r.val : ℝ)) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring]
                    exact Complex.exp_ofReal_mul_I_re _
                  linarith
                have hfin4_all : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
                have hr4 := hfin4_all r
                have hs4 := hfin4_all s
                have hc1 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
                have hc2 : Real.cos Real.pi = -1 := Real.cos_pi
                have hc3 : Real.cos (3 * (Real.pi / 2)) = 0 := by
                  rw [show (3 : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two]; ring
                rcases hr4 with rfl | rfl | rfl | rfl <;> rcases hs4 with rfl | rfl | rfl | rfl
                all_goals try exact hsr rfl
                all_goals simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4).val : ℕ) = 3 by decide,
                  Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hcos
                all_goals
                  first
                  | (rw [show ((1 : ℝ) - 0) * (Real.pi / 2) = Real.pi / 2 by ring, hc1] at hcos; norm_num at hcos)
                  | (rw [show ((2 : ℝ) - 1) * (Real.pi / 2) = Real.pi / 2 by ring, hc1] at hcos; norm_num at hcos)
                  | (rw [show ((3 : ℝ) - 2) * (Real.pi / 2) = Real.pi / 2 by ring, hc1] at hcos; norm_num at hcos)
                  | (rw [show ((0 : ℝ) - 1) * (Real.pi / 2) = -(Real.pi / 2) by ring, Real.cos_neg, hc1] at hcos; norm_num at hcos)
                  | (rw [show ((1 : ℝ) - 2) * (Real.pi / 2) = -(Real.pi / 2) by ring, Real.cos_neg, hc1] at hcos; norm_num at hcos)
                  | (rw [show ((2 : ℝ) - 3) * (Real.pi / 2) = -(Real.pi / 2) by ring, Real.cos_neg, hc1] at hcos; norm_num at hcos)
                  | (rw [show ((2 : ℝ) - 0) * (Real.pi / 2) = Real.pi by ring, hc2] at hcos; norm_num at hcos)
                  | (rw [show ((3 : ℝ) - 1) * (Real.pi / 2) = Real.pi by ring, hc2] at hcos; norm_num at hcos)
                  | (rw [show ((0 : ℝ) - 2) * (Real.pi / 2) = -Real.pi by ring, Real.cos_neg, hc2] at hcos; norm_num at hcos)
                  | (rw [show ((1 : ℝ) - 3) * (Real.pi / 2) = -Real.pi by ring, Real.cos_neg, hc2] at hcos; norm_num at hcos)
                  | (rw [show ((3 : ℝ) - 0) * (Real.pi / 2) = 3 * (Real.pi / 2) by ring, hc3] at hcos; norm_num at hcos)
                  | (rw [show ((0 : ℝ) - 3) * (Real.pi / 2) = -(3 * (Real.pi / 2)) by ring, Real.cos_neg, hc3] at hcos; norm_num at hcos)
              have hsum0 : 1 + ζ + ζ ^ 2 + ζ ^ 3 = 0 := by
                have hfac : (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3) = ζ ^ 4 - 1 := by ring
                rw [hζ4, sub_self] at hfac
                exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζ_ne1)
              rw [hsum0, mul_zero]
          simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hsum_c]; simp
      -- Bound |Xhat l - ρ_l| ≤ b + l * U_B ≤ b + l * α for l = 1, 2, 3 (and Xhat 3 = conj (Xhat 1))!
      have hUB : ∑ a ∈ B, T1.x a * |u1 a| ≤ (np.alpha : ℝ) := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq B (fun a => Real.sqrt (T1.x a)) (fun a => Real.sqrt (T1.x a) * |u1 a|)
        have h1 : (∑ a ∈ B, Real.sqrt (T1.x a) * (Real.sqrt (T1.x a) * |u1 a|)) = ∑ a ∈ B, T1.x a * |u1 a| :=
          Finset.sum_congr rfl fun a _ => by rw [← mul_assoc, Real.mul_self_sqrt (T1.hx_nonneg a)]
        have h2 : (∑ a ∈ B, Real.sqrt (T1.x a) ^ 2) = 1 - b := by
          rw [← h1mb_eq]; exact Finset.sum_congr rfl fun a _ => Real.sq_sqrt (T1.hx_nonneg a)
        have h3 : (∑ a ∈ B, (Real.sqrt (T1.x a) * |u1 a|) ^ 2) = ∑ a ∈ B, T1.x a * (u1 a) ^ 2 :=
          Finset.sum_congr rfl fun a _ => by rw [mul_pow, Real.sq_sqrt (T1.hx_nonneg a), sq_abs]
        rw [h1, h2, h3] at hcs
        have hsq : (∑ a ∈ B, T1.x a * |u1 a|) ^ 2 ≤ (np.alpha : ℝ) ^ 2 := by
          have h1mb_le1 : 1 - b ≤ 1 := by linarith [hb_nn]
          have hPhi_le_a2 : (np.Phi : ℝ) ≤ (np.alpha : ℝ) ^ 2 := by
            have : (1 - (np.beta : ℝ)) * (np.alpha : ℝ) ^ 2 ≤ (np.alpha : ℝ) ^ 2 := by nlinarith [hSc.hbeta_nn, sq_nonneg (np.alpha : ℝ)]
            linarith [hSc.halpha_bnd]
          nlinarith [Finset.sum_nonneg (s := B) fun a _ => mul_nonneg (T1.hx_nonneg a) (sq_nonneg (u1 a))]
        exact le_of_sq_le_sq hsq hSc.halpha_nn
      have hXhat_diff : ∀ l : ℕ, ‖Xhat l - T1.rho l‖ ≤ b + (l : ℝ) * (np.alpha : ℝ) := by
        intro l
        have hXhat_B : Xhat l = ∑ a ∈ B, (T1.x a : ℂ) * Complex.exp (Complex.I * ((l : ℝ) * ((j1 a).val : ℝ) * (Real.pi / 2))) := by
          rw [hsum_B_groups_C]; simp only [Xhat, X1]; refine Finset.sum_congr rfl fun s _ => ?_
          push_cast; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a ha => ?_
          rw [(Finset.mem_filter.mp ha).2]
        have hrho_split : T1.rho l = (∑ a ∈ B, (T1.x a : ℂ) * Complex.exp (Complex.I * ((l : ℝ) * T1.θ a))) +
            (∑ e ∈ E, (T1.x e : ℂ) * Complex.exp (Complex.I * ((l : ℝ) * T1.θ e))) := by
          unfold Macrostate.rho; simp only [Int.cast_natCast, E]; rw [Finset.sum_add_sum_compl]
        rw [hXhat_B, hrho_split]
        have hsub : (∑ a ∈ B, (T1.x a : ℂ) * Complex.exp (Complex.I * ((l : ℝ) * ((j1 a).val : ℝ) * (Real.pi / 2)))) -
            ((∑ a ∈ B, (T1.x a : ℂ) * Complex.exp (Complex.I * ((l : ℝ) * T1.θ a))) +
             (∑ e ∈ E, (T1.x e : ℂ) * Complex.exp (Complex.I * ((l : ℝ) * T1.θ e)))) =
            (∑ a ∈ B, (T1.x a : ℂ) * (Complex.exp (Complex.I * ((l : ℝ) * ((j1 a).val : ℝ) * (Real.pi / 2))) -
              Complex.exp (Complex.I * ((l : ℝ) * T1.θ a)))) -
            (∑ e ∈ E, (T1.x e : ℂ) * Complex.exp (Complex.I * ((l : ℝ) * T1.θ e))) := by
          rw [sub_add_eq_sub_sub, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun a _ => by ring
        rw [hsub]
        have hE_norm : ‖∑ e ∈ E, (T1.x e : ℂ) * Complex.exp (Complex.I * ((l : ℝ) * T1.θ e))‖ ≤ b := by
          calc ‖∑ e ∈ E, (T1.x e : ℂ) * Complex.exp (Complex.I * ((l : ℝ) * T1.θ e))‖
              ≤ ∑ e ∈ E, ‖(T1.x e : ℂ) * Complex.exp (Complex.I * ((l : ℝ) * T1.θ e))‖ := norm_sum_le _ _
            _ = b := by
                unfold b; refine Finset.sum_congr rfl fun e _ => ?_
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (T1.hx_nonneg e)]
                have h1 : Complex.I * ((l : ℝ) * (T1.θ e : ℂ)) = (((l : ℝ) * T1.θ e : ℝ) : ℂ) * Complex.I := by push_cast; ring
                rw [h1, Complex.norm_exp_ofReal_mul_I, mul_one]
        have hB_norm : ‖∑ a ∈ B, (T1.x a : ℂ) * (Complex.exp (Complex.I * ((l : ℝ) * ((j1 a).val : ℝ) * (Real.pi / 2))) -
            Complex.exp (Complex.I * ((l : ℝ) * T1.θ a)))‖ ≤ (l : ℝ) * (np.alpha : ℝ) := by
          calc _ ≤ ∑ a ∈ B, ‖(T1.x a : ℂ) * (Complex.exp (Complex.I * ((l : ℝ) * ((j1 a).val : ℝ) * (Real.pi / 2))) -
                Complex.exp (Complex.I * ((l : ℝ) * T1.θ a)))‖ := norm_sum_le _ _
            _ ≤ ∑ a ∈ B, T1.x a * ((l : ℝ) * |u1 a|) := by
                refine Finset.sum_le_sum fun a _ => ?_
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (T1.hx_nonneg a)]
                apply mul_le_mul_of_nonneg_left _ (T1.hx_nonneg a)
                obtain ⟨k, hk⟩ := hph1 a
                have heq : Complex.exp (Complex.I * ((l : ℝ) * T1.θ a)) =
                    Complex.exp (Complex.I * ((l : ℝ) * ((j1 a).val : ℝ) * (Real.pi / 2))) *
                    Complex.exp (Complex.I * ((l : ℝ) * u1 a)) := by
                  rw [hk, ← Complex.exp_add]
                  have h1 : Complex.I * ((l : ℝ) * ((((j1 a).val : ℝ) * (Real.pi / 2) + u1 a + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) =
                      Complex.I * ((l : ℝ) * ((j1 a).val : ℝ) * (Real.pi / 2)) + Complex.I * ((l : ℝ) * u1 a) +
                      (((l : ℤ) * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
                  rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
                rw [heq, show Complex.exp (Complex.I * ((l : ℝ) * ((j1 a).val : ℝ) * (Real.pi / 2))) -
                    Complex.exp (Complex.I * ((l : ℝ) * ((j1 a).val : ℝ) * (Real.pi / 2))) * Complex.exp (Complex.I * ((l : ℝ) * u1 a)) =
                    Complex.exp (Complex.I * ((l : ℝ) * ((j1 a).val : ℝ) * (Real.pi / 2))) * (1 - Complex.exp (Complex.I * ((l : ℝ) * u1 a))) by ring]
                rw [norm_mul]
                have hn1 : ‖Complex.exp (Complex.I * ((l : ℝ) * ((j1 a).val : ℝ) * (Real.pi / 2)))‖ = 1 := by
                  have h1 : Complex.I * ((l : ℝ) * ((j1 a).val : ℝ) * (Real.pi / 2)) =
                      ((((l : ℝ) * ((j1 a).val : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
                  rw [h1, Complex.norm_exp_ofReal_mul_I]
                rw [hn1, one_mul]
                -- ‖1 - e^{i θ}‖ ≤ |θ|! Proof: ‖1 - e^{i θ}‖^2 = 2(1 - cos θ) ≤ θ^2!
                have h1m : ‖1 - Complex.exp (Complex.I * ((l : ℝ) * u1 a))‖ ^ 2 ≤ ((l : ℝ) * |u1 a|) ^ 2 := by
                  have hns := Complex.normSq_sub (1 : ℂ) (Complex.exp (Complex.I * ((l : ℝ) * u1 a)))
                  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hns
                  have ha1 : ‖Complex.exp (Complex.I * ((l : ℝ) * (u1 a : ℂ)))‖ = 1 := by
                    have : Complex.I * ((l : ℝ) * (u1 a : ℂ)) = (((l : ℝ) * u1 a : ℝ) : ℂ) * Complex.I := by push_cast; ring
                    rw [this, Complex.norm_exp_ofReal_mul_I]
                  have hre : ((1 : ℂ) * starRingEnd ℂ (Complex.exp (Complex.I * ((l : ℝ) * (u1 a : ℂ))))).re =
                      Real.cos ((l : ℝ) * u1 a) := by
                    rw [one_mul, Complex.conj_re]
                    have : Complex.I * ((l : ℝ) * (u1 a : ℂ)) = (((l : ℝ) * u1 a : ℝ) : ℂ) * Complex.I := by push_cast; ring
                    rw [this, Complex.exp_ofReal_mul_I_re]
                  rw [norm_one, ha1, hre] at hns
                  have hcos := TrigBounds.one_sub_cos_le_half_sq ((l : ℝ) * u1 a)
                  rw [mul_pow, sq_abs]
                  nlinarith
                exact le_of_sq_le_sq h1m (by positivity)
            _ = (l : ℝ) * ∑ a ∈ B, T1.x a * |u1 a| := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
            _ ≤ (l : ℝ) * (np.alpha : ℝ) := mul_le_mul_of_nonneg_left hUB (Nat.cast_nonneg l)
        calc ‖(∑ a ∈ B, _) - (∑ e ∈ E, _)‖ ≤ ‖∑ a ∈ B, _‖ + ‖∑ e ∈ E, _‖ := norm_sub_le _ _
          _ ≤ (l : ℝ) * (np.alpha : ℝ) + b := add_le_add hB_norm hE_norm
          _ = b + (l : ℝ) * (np.alpha : ℝ) := add_comm _ _
      have hXhat3 : ‖Xhat 3‖ = ‖Xhat 1‖ := by
        have hc : Xhat 3 = starRingEnd ℂ (Xhat 1) := by
          simp only [Xhat, map_sum]; refine Finset.sum_congr rfl fun s _ => ?_
          rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
          congr 1
          have h1 : Complex.I * (((3 : ℤ) : ℝ) * (s.val : ℝ) * (Real.pi / 2)) =
              starRingEnd ℂ (Complex.I * (((1 : ℤ) : ℝ) * (s.val : ℝ) * (Real.pi / 2))) +
              ((s.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat]; push_cast; ring
          rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        rw [hc, Complex.norm_conj]
      have hX0 : (Xhat 0).re = 1 - b := by
        have h0 : Xhat 0 = ∑ s : Fin 4, (X1 s : ℂ) := by
          simp only [Xhat]; refine Finset.sum_congr rfl fun s _ => by simp
        rw [h0, Complex.re_sum]
        simp only [Complex.ofReal_re, Fin.sum_univ_four]
        linarith [hX1_sum]
      have hX1_norm : ‖Xhat 1‖ ≤ (1 - (np.mu : ℝ)) + b + (np.alpha : ℝ) := by
        have h1 := norm_add_le (Xhat 1 - T1.rho 1) (T1.rho 1)
        simp only [sub_add_cancel] at h1
        have h2 := hXhat_diff 1; simp only [Nat.cast_one, one_mul] at h2
        linarith
      have hX2_norm : ‖Xhat 2‖ ≤ (np.h2Cap : ℝ) + b + 2 * (np.alpha : ℝ) := by
        have h1 := norm_add_le (Xhat 2 - T1.rho 2) (T1.rho 2)
        simp only [sub_add_cancel] at h1
        have h2 := hXhat_diff 2; simp only [Nat.cast_ofNat] at h2
        linarith
      have hre_le : ∀ (θ0 : ℝ) (z : ℂ), (Complex.exp (Complex.I * (θ0 : ℂ)) * z).re ≤ ‖z‖ := fun θ0 z => by
        calc (Complex.exp (Complex.I * (θ0 : ℂ)) * z).re ≤ ‖Complex.exp (Complex.I * (θ0 : ℂ)) * z‖ := Complex.re_le_norm _
          _ = ‖z‖ := by rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
      have h4le : 4 * X1 r ≤ (1 - b) + ‖Xhat 1‖ + ‖Xhat 2‖ + ‖Xhat 3‖ := by
        rw [hinv]; simp only [Complex.add_re, hX0]
        have hr1' : (Complex.exp (Complex.I * (-(r.val : ℝ) * (Real.pi / 2))) * Xhat 1).re ≤ ‖Xhat 1‖ := by
          have := hre_le (-(r.val : ℝ) * (Real.pi / 2)) (Xhat 1); push_cast at this; exact this
        have hr2' : (Complex.exp (Complex.I * (-(2 * (r.val : ℝ)) * (Real.pi / 2))) * Xhat 2).re ≤ ‖Xhat 2‖ := by
          have := hre_le (-(2 * (r.val : ℝ)) * (Real.pi / 2)) (Xhat 2); push_cast at this; exact this
        have hr3' : (Complex.exp (Complex.I * (-(3 * (r.val : ℝ)) * (Real.pi / 2))) * Xhat 3).re ≤ ‖Xhat 3‖ := by
          have := hre_le (-(3 * (r.val : ℝ)) * (Real.pi / 2)) (Xhat 3); push_cast at this; exact this
        linarith
      rw [hXhat3] at h4le
      linarith [hX1_norm, hX2_norm, hb_le, hSc.halpha_nn, hSc.hbeta_nn]
    -- Step 9b: Universal 4-line Coarse Floor!
    -- From sum of all 4 degrees: μ(1 - b) ≤ ∑_r X_r^2 + 2 ∑_r K_r + 2 (O_0 + O_1) + b.
    -- And K_s ≤ K_r + 2 δ_{K,0} for all s, K_r + K_{r+3} ≤ X_r (1 - X_r), etc.!
    -- Wait: check exact 4-line algebra:
    -- For fixed r: K_s ≤ K_r + 2 δ_K (for every s ∈ Fin 4, since cyclic distance ≤ 2!).
    -- Actually K_r ≤ X_r X_{r+1} and K_{r+3} ≤ X_r X_{r+3}, so:
    --   K_r + K_{r+3} ≤ X_r (X_{r+1} + X_{r+3}) ≤ X_r (1 - X_r)!
    --   K_{r+1} ≤ K_r + δ_K, K_{r+2} ≤ K_{r+3} + δ_K => K_{r+1} + K_{r+2} ≤ K_r + K_{r+3} + 2 δ_K!
    -- Wait: K_{r+1} - K_r ≤ δ_K (from |K_{r+1} - K_r| ≤ δ_K!) and K_{r+2} - K_{r+3} ≤ δ_K!
    -- Therefore ∑_s K_s ≤ 2 (K_r + K_{r+3}) + 2 δ_K ≤ 2 X_r (1 - X_r) + 2 δ_K!
    -- So 2 ∑_s K_s ≤ 4 X_r (1 - X_r) + 4 δ_K! (Even tighter than 16 δ_K — our check used 16 δ_K which is even safer!)
    -- And ∑_s X_s^2 ≤ M_coarse * ∑_s X_s ≤ M_coarse!
    -- Thus μ(1 - b) ≤ M_coarse + 4 X_r(1 - X_r) + 4 δ_K + 2 O* + b ≤ M_coarse + 4 X_r(1 - X_r) + 16 δ_K + 4 O* + b!
    -- Hence 4 X_r(1 - X_r) ≥ R_coarse ≥ 4 m_0(1 - m_0)!
    -- Since X_r ≤ M_coarse < 1/2 (actually we just check X_r ≤ 1 - m_0 — wait: if X_r ≥ 1/2 > m_0 we're ALREADY done!!)!
    intro r
    rcases le_or_gt (1 / 2 : ℝ) (X1 r) with hge | hlt
    · linarith [hSc.hm0_lt]
    · set dKc : ℝ := (np.Phi : ℝ) / 2 + 2 * (np.h : ℝ) * (np.Ostar : ℝ) + (np.beta : ℝ)
      have hbal_c : ∀ s : Fin 4, |K s - K (s + 3)| ≤ dKc := fun s => by
        have h1 := hcut_bal s
        have hXs : X1 s ≤ 1 := by
          have : X1 s ≤ ∑ t : Fin 4, X1 t := Finset.single_le_sum (fun t _ => hX1_nn t) (Finset.mem_univ s)
          rw [Fin.sum_univ_four] at this; linarith [hX1_sum, hb_nn]
        have hXb : X1 s * b ≤ (np.beta : ℝ) := by
          calc X1 s * b ≤ 1 * (np.beta : ℝ) := mul_le_mul hXs hb_le hb_nn (by norm_num)
            _ = (np.beta : ℝ) := one_mul _
        have hOh : 2 * (np.h : ℝ) * Oj s ≤ 2 * (np.h : ℝ) * (np.Ostar : ℝ) :=
          mul_le_mul_of_nonneg_left (hOj_le s) (by linarith [hSc.hh_pos])
        dsimp only [dKc]; linarith only [h1, hXb, hOh]
      have hK_sum_le : 2 * ∑ s : Fin 4, K s ≤ 4 * X1 r * (1 - X1 r) + 16 * dKc := by
        have h1 : K (r + 1) ≤ K r + dKc := by
          have := (abs_le.mp (hbal_c (r + 1))).2
          have hr : r + 1 + 3 = r := by fin_cases r <;> decide
          rw [hr] at this; linarith
        have h2 : K (r + 2) ≤ K (r + 3) + dKc := by
          have := (abs_le.mp (hbal_c (r + 3))).1
          have hr : r + 3 + 3 = r + 2 := by fin_cases r <;> decide
          rw [hr] at this; linarith
        have h3 : K r + K (r + 3) ≤ X1 r * (1 - X1 r) := by
          have hkr := hK_le r
          have hkr3 := hK_le (r + 3)
          have hr : r + 3 + 1 = r := by fin_cases r <;> decide
          rw [hr] at hkr3
          have hsum_adj : X1 (r + 1) + X1 (r + 3) ≤ 1 - X1 r := by
            have h4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by rcases r with ⟨v, hv⟩; interval_cases v <;> simp
            rcases h4 with rfl | rfl | rfl | rfl <;> simp only [Fin.reduceAdd] <;> linarith [hX1_sum, hb_nn, hX1_nn 0, hX1_nn 1, hX1_nn 2, hX1_nn 3]
          nlinarith only [hkr, hkr3, hsum_adj, hX1_nn r]
        have hsum4 : ∑ s : Fin 4, K s = K r + K (r + 1) + K (r + 2) + K (r + 3) := hfin4_sum_shift r K
        have hdKc_nn : 0 ≤ dKc := by
          have := hSc.hPhi_nn; have := hSc.hh_pos; have := hSc.hOstar_nn; have := hSc.hbeta_nn; positivity
        rw [hsum4]; linarith
      have hsum_deg : (np.mu : ℝ) * (1 - (np.beta : ℝ)) ≤
          (1 / 4 + (1 - (np.mu : ℝ)) / 2 + (np.h2Cap : ℝ) / 4 + (np.alpha : ℝ) + (np.beta : ℝ)) +
          2 * (∑ s : Fin 4, K s) + 4 * (np.Ostar : ℝ) + (np.beta : ℝ) := by
        have hd := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) fun s _ => hdeg_grp s
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul] at hd
        have hsumX : ∑ s : Fin 4, X1 s = 1 - b := by rw [Fin.sum_univ_four]; linarith [hX1_sum]
        have hXsq : ∑ s : Fin 4, X1 s ^ 2 ≤ (1 / 4 + (1 - (np.mu : ℝ)) / 2 + (np.h2Cap : ℝ) / 4 + (np.alpha : ℝ) + (np.beta : ℝ)) := by
          calc ∑ s : Fin 4, X1 s ^ 2 ≤ ∑ s : Fin 4, X1 s * (1 / 4 + (1 - (np.mu : ℝ)) / 2 + (np.h2Cap : ℝ) / 4 + (np.alpha : ℝ) + (np.beta : ℝ)) :=
                Finset.sum_le_sum fun s _ => by nlinarith only [hX1_nn s, hMcoarse s]
            _ = (1 - b) * (1 / 4 + (1 - (np.mu : ℝ)) / 2 + (np.h2Cap : ℝ) / 4 + (np.alpha : ℝ) + (np.beta : ℝ)) := by
                rw [← Finset.sum_mul, hsumX]
            _ ≤ _ := by
                have hM_nn : 0 ≤ 1 / 4 + (1 - (np.mu : ℝ)) / 2 + (np.h2Cap : ℝ) / 4 + (np.alpha : ℝ) + (np.beta : ℝ) := by
                  linarith [hSc.hmu_lt, hSc.hh2_pos, hSc.halpha_nn, hSc.hbeta_nn]
                nlinarith only [hb_nn, hM_nn]
        have hK3_eq : ∑ s : Fin 4, K (s + 3) = ∑ s : Fin 4, K s := by
          rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp only [Fin.reduceAdd]; ring
        have hO_sum : ∑ s : Fin 4, Oj s ≤ 4 * (np.Ostar : ℝ) := by
          rw [Fin.sum_univ_four]; linarith [hOj_le 0, hOj_le 1, hOj_le 2, hOj_le 3]
        rw [hsumX, hK3_eq] at hd
        have hmu_b : (np.mu : ℝ) * (1 - (np.beta : ℝ)) ≤ (np.mu : ℝ) * (1 - b) := by
          nlinarith only [hSc.hmu_gt, hb_le]
        have h1mb_b : (1 - b) * b ≤ (np.beta : ℝ) := by
          nlinarith only [hb_nn, hb_le, hSc.hbeta_lt]
        linarith only [hd, hXsq, hO_sum, hmu_b, h1mb_b]
      have hquad : 4 * (np.m0 : ℝ) * (1 - (np.m0 : ℝ)) ≤ 4 * X1 r * (1 - X1 r) := by
        dsimp only [dKc] at hK_sum_le
        linarith only [hsum_deg, hK_sum_le, hSc.hm0_bnd]
      have hpos : 0 < 1 - X1 r - (np.m0 : ℝ) := by linarith only [hlt, hSc.hm0_lt]
      nlinarith only [hquad, hpos]
  -- 10. 4-step Bootstrap: m_3 ≤ X1 r ≤ M!
  have hboot_step : ∀ {mr : ℝ}, 0 < mr → (∀ r : Fin 4, mr ≤ X1 r) →
      (∀ r : Fin 4, X1 r ≤ 1 - (np.mu : ℝ) + (np.Ostar : ℝ) / mr) ∧
      (∀ r : Fin 4, max mr (((np.mu : ℝ) - (2 * (np.beta : ℝ) + (1 + 2 * (np.h : ℝ)) * (np.Ostar : ℝ) + (np.Phi : ℝ) / 2) / mr -
        (1 - (np.mu : ℝ) + (np.Ostar : ℝ) / mr)) / 2) ≤ X1 r) := by
    intro mr hmr_pos hmr_le
    -- Cap: μ X_r ≤ X_r (1 - X_{r+2}) + O_r => X_{r+2} ≤ 1 - μ + O*/mr!
    have hcap : ∀ r : Fin 4, X1 r ≤ 1 - (np.mu : ℝ) + (np.Ostar : ℝ) / mr := by
      intro r
      have hr2 := hdeg_grp (r + 2)
      have hK1 := hK_le (r + 2)
      have hK3 := hK_le (r + 2 + 3)
      have h31 : r + 2 + 3 + 1 = r + 2 := by fin_cases r <;> decide
      rw [h31] at hK3
      have hsum_non_opp : X1 (r + 2) + X1 (r + 2 + 1) + X1 (r + 2 + 3) + b = 1 - X1 r := by
        have h4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by rcases r with ⟨v, hv⟩; interval_cases v <;> simp
        rcases h4 with rfl | rfl | rfl | rfl <;> simp only [Fin.reduceAdd] <;> linarith [hX1_sum]
      have hX_le : X1 (r + 2) * (X1 (r + 2) + X1 (r + 2 + 1) + X1 (r + 2 + 3) + b) ≥
          X1 (r + 2) ^ 2 + K (r + 2) + K (r + 2 + 3) + X1 (r + 2) * b := by nlinarith only [hK1, hK3]
      have hXpos : 0 < X1 (r + 2) := lt_of_lt_of_le hmr_pos (hmr_le (r + 2))
      have hO := hOj_le (r + 2)
      have hmul : X1 (r + 2) * X1 r ≤ X1 (r + 2) * (1 - (np.mu : ℝ)) + (np.Ostar : ℝ) := by
        rw [hsum_non_opp] at hX_le
        linarith only [hr2, hX_le, hO]
      have hdiv : (np.Ostar : ℝ) / X1 (r + 2) ≤ (np.Ostar : ℝ) / mr :=
        div_le_div_of_nonneg_left hSc.hOstar_nn hmr_pos (hmr_le (r + 2))
      have hfin : X1 r ≤ 1 - (np.mu : ℝ) + (np.Ostar : ℝ) / X1 (r + 2) := by
        rw [← mul_le_mul_iff_right₀ hXpos]; field_simp [ne_of_gt hXpos]; linarith only [hmul]
      linarith only [hfin, hdiv]
    refine ⟨hcap, fun r => max_le (hmr_le r) ?_⟩
    -- Floor: μ X_{r+3} ≤ X_{r+3}^2 + 2 X_{r+3} X_r + Φ/2 + (1+2h) O* + 2 X_{r+3} b!
    let s : Fin 4 := r + 3
    have hs1 : s + 1 = r := by fin_cases r <;> decide
    have hd := hdeg_grp s
    have hK_sr := hK_le s; rw [hs1] at hK_sr
    have hbal := (abs_le.mp (hcut_bal s)).1
    have hK3_le : K (s + 3) ≤ X1 s * X1 r + (np.Phi : ℝ) / 2 + 2 * (np.h : ℝ) * (np.Ostar : ℝ) + X1 s * (np.beta : ℝ) := by
      have hO := hOj_le s
      nlinarith only [hK_sr, hbal, hO, hb_le, hX1_nn s, hSc.hh_pos]
    have hXs_pos : 0 < X1 s := lt_of_lt_of_le hmr_pos (hmr_le s)
    have h1 : (np.mu : ℝ) * X1 s ≤ X1 s ^ 2 + 2 * X1 s * X1 r +
        (2 * (np.beta : ℝ) + (1 + 2 * (np.h : ℝ)) * (np.Ostar : ℝ) + (np.Phi : ℝ) / 2) := by
      have hXs_le1 : X1 s ≤ 1 := by
        have : X1 s ≤ ∑ t : Fin 4, X1 t := Finset.single_le_sum (fun t _ => hX1_nn t) (Finset.mem_univ s)
        rw [Fin.sum_univ_four] at this; linarith [hX1_sum, hb_nn]
      have hO := hOj_le s
      nlinarith only [hd, hK_sr, hK3_le, hXs_le1, hO, hb_le, hX1_nn s, hSc.hbeta_nn]
    have herr_nn : 0 ≤ 2 * (np.beta : ℝ) + (1 + 2 * (np.h : ℝ)) * (np.Ostar : ℝ) + (np.Phi : ℝ) / 2 := by
      have := hSc.hbeta_nn; have := hSc.hh_pos; have := hSc.hOstar_nn; have := hSc.hPhi_nn; positivity
    have hdiv : (2 * (np.beta : ℝ) + (1 + 2 * (np.h : ℝ)) * (np.Ostar : ℝ) + (np.Phi : ℝ) / 2) / X1 s ≤
        (2 * (np.beta : ℝ) + (1 + 2 * (np.h : ℝ)) * (np.Ostar : ℝ) + (np.Phi : ℝ) / 2) / mr :=
      div_le_div_of_nonneg_left herr_nn hmr_pos (hmr_le s)
    have h2 : (np.mu : ℝ) ≤ X1 s + 2 * X1 r +
        (2 * (np.beta : ℝ) + (1 + 2 * (np.h : ℝ)) * (np.Ostar : ℝ) + (np.Phi : ℝ) / 2) / X1 s := by
      rw [← mul_le_mul_iff_right₀ hXs_pos]; field_simp [ne_of_gt hXs_pos]; linarith only [h1]
    linarith only [h2, hdiv, hcap s]
  -- Apply hboot_step 4 times from m_0 to reach m_3 ≤ X1 r ≤ M!
  set stepB : ℝ → ℝ := fun mr =>
    let Mr := 1 - (np.mu : ℝ) + (np.Ostar : ℝ) / mr
    let er := (2 * (np.beta : ℝ) + (1 + 2 * (np.h : ℝ)) * (np.Ostar : ℝ) + (np.Phi : ℝ) / 2) / mr
    max mr (((np.mu : ℝ) - er - Mr) / 2)
  have hm1_le : ∀ r, stepB (np.m0 : ℝ) ≤ X1 r := (hboot_step hSc.hm0_pos hX1_m0).2
  have hm1_pos : 0 < stepB (np.m0 : ℝ) := lt_of_lt_of_le hSc.hm0_pos (le_max_left _ _)
  have hm2_le : ∀ r, stepB (stepB (np.m0 : ℝ)) ≤ X1 r := (hboot_step hm1_pos hm1_le).2
  have hm2_pos : 0 < stepB (stepB (np.m0 : ℝ)) := lt_of_lt_of_le hm1_pos (le_max_left _ _)
  have hm3b_le : ∀ r, stepB (stepB (stepB (np.m0 : ℝ))) ≤ X1 r := (hboot_step hm2_pos hm2_le).2
  have hm3b_pos : 0 < stepB (stepB (stepB (np.m0 : ℝ))) := lt_of_lt_of_le hm2_pos (le_max_left _ _)
  have hm4_le : ∀ r, stepB (stepB (stepB (stepB (np.m0 : ℝ)))) ≤ X1 r := (hboot_step hm3b_pos hm3b_le).2
  have hX1_m3 : ∀ r : Fin 4, (np.m3 : ℝ) ≤ X1 r := fun r => le_trans hSc.hm3_boot (hm4_le r)
  have hX1_M : ∀ r : Fin 4, X1 r ≤ (np.M : ℝ) := fun r =>
    le_trans ((hboot_step hSc.hm3_pos hX1_m3).1 r) hSc.hM_bnd
  -- 11. Exact Monotone Opposite-Cut Inequality: X1 r * (μ - X1 r) ≤ X1 (r+2) * (1 - X1 r - X1 (r+2)) + ε_opp!
  have hX1_opp : ∀ r : Fin 4,
      X1 r * ((np.mu : ℝ) - X1 r) ≤ X1 (r + 2) * (1 - X1 r - X1 (r + 2)) + (np.epsOpp : ℝ) := by
    intro r
    set dK : ℝ := (np.Phi : ℝ) / 2 + 2 * (np.h : ℝ) * (np.Ostar : ℝ) + (np.M : ℝ) * (np.beta : ℝ)
    have hbal_dK : ∀ s : Fin 4, |K s - K (s + 3)| ≤ dK := fun s => by
      have h1 := hcut_bal s; have hO := hOj_le s; have hXM := hX1_M s
      dsimp only [dK]
      nlinarith only [h1, hO, hXM, hb_le, hb_nn, hX1_nn s, hSc.hh_pos]
    have hK_opp : K r + K (r + 3) ≤ K (r + 1) + K (r + 2) + 2 * dK := by
      have h1 := (abs_le.mp (hbal_dK (r + 1))).1
      have hr1 : r + 1 + 3 = r := by fin_cases r <;> decide
      rw [hr1] at h1
      have h2 := (abs_le.mp (hbal_dK (r + 3))).2
      have hr2 : r + 3 + 3 = r + 2 := by fin_cases r <;> decide
      rw [hr2] at h2
      linarith only [h1, h2]
    have hK12 : K (r + 1) + K (r + 2) ≤ X1 (r + 2) * (1 - X1 r - X1 (r + 2)) := by
      have hk1 := hK_le (r + 1)
      have hk2 := hK_le (r + 2)
      have hsum_adj : X1 (r + 1) + X1 (r + 3) ≤ 1 - X1 r - X1 (r + 2) := by
        have h4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by rcases r with ⟨v, hv⟩; interval_cases v <;> simp
        rcases h4 with rfl | rfl | rfl | rfl <;> simp only [Fin.reduceAdd] <;> linarith [hX1_sum, hb_nn]
      have hr12 : r + 1 + 1 = r + 2 := by fin_cases r <;> decide
      have hr21 : r + 2 + 1 = r + 3 := by fin_cases r <;> decide
      rw [hr12] at hk1; rw [hr21] at hk2
      nlinarith only [hk1, hk2, hsum_adj, hX1_nn (r + 2)]
    have hd := hdeg_grp r
    have hO := hOj_le r
    have hXM := hX1_M r
    have hXb : X1 r * b ≤ (np.M : ℝ) * (np.beta : ℝ) := by nlinarith only [hXM, hb_le, hb_nn, hX1_nn r]
    dsimp only [dK] at hK_opp
    linarith only [hd, hK_opp, hK12, hO, hXb, hSc.hepsOpp_bnd]
  -- 12. WLOG orientation: if X1 0 + X1 2 ≥ X1 1 + X1 3 keep T1; else rotate by -π/2 (shifts j ↦ j - 1)!
  rcases le_total (X1 1 + X1 3) (X1 0 + X1 2) with hwlog | hwlog
  · exact ⟨T1, ⟨⟨hLS1, hD4_pos1, hD4_le1, j1, u1, hu1_lo, hu1_hi, hph1,
      B, E, fun a => by simp [B], rfl, ubar, t1, fun _ => rfl, b, rfl, V, rfl, X1, fun _ => rfl,
      hsin2_sum, hb_le, hV_le, hubar_le, ht1_center, ht1_bound, hD4_le_16V_4b,
      hX1_sum, hX1_m3, hX1_M, hX1_opp, hwlog⟩⟩⟩
  · -- Rotate T1 by +π/2: shifts j1 a ↦ j1 a + 1, swapping (0,2) ↔ (1,3)!
    let T2 := T1.rotate (Real.pi / 2)
    have hLS2 := T1.rotate_linearlyStable hLS1 (Real.pi / 2)
    have hD4_pos2 : 0 < T2.D4 := by rw [T1.rotate_D4]; exact hD4_pos1
    have hD4_le2 : T2.D4 ≤ (np.Delta : ℝ) := by rw [T1.rotate_D4]; exact hD4_le1
    let j2 : Fin m → Fin 4 := fun a => j1 a + 1
    have hph2 : ∀ a, ∃ k : ℤ, T2.θ a = ((j2 a).val : ℝ) * (Real.pi / 2) + u1 a + (k : ℝ) * (2 * Real.pi) := by
      intro a; obtain ⟨k, hk⟩ := hph1 a
      simp only [T2, Macrostate.rotate, j2, hk]
      have h4 : j1 a = 0 ∨ j1 a = 1 ∨ j1 a = 2 ∨ j1 a = 3 := by
        rcases j1 a with ⟨v, hv⟩; interval_cases v <;> simp
      rcases h4 with h | h | h | h <;> rw [h]
      · refine ⟨k, ?_⟩; simp; ring
      · refine ⟨k, ?_⟩; simp; ring
      · refine ⟨k, ?_⟩; simp; ring
      · refine ⟨k + 1, ?_⟩
        simp only [show ((3 : Fin 4) + 1 : Fin 4).val = 0 by decide, show ((3 : Fin 4).val : ℕ) = 3 by decide]
        push_cast; ring
    let X2 : Fin 4 → ℝ := fun r => X1 (r + 3)
    have hX2_def : ∀ r : Fin 4, X2 r = ∑ a ∈ B.filter (fun a => j2 a = r), T2.x a := by
      intro r; simp only [X2, X1, Bg, T2, Macrostate.rotate, j2]
      congr 1; ext a; simp only [Finset.mem_filter]
      have hiff : j1 a = r + 3 ↔ j1 a + 1 = r := by
        constructor
        · intro h; rw [h]; fin_cases r <;> decide
        · intro h; rw [← h]
          have h4 : j1 a = 0 ∨ j1 a = 1 ∨ j1 a = 2 ∨ j1 a = 3 := by
            rcases j1 a with ⟨v, hv⟩; interval_cases v <;> simp
          rcases h4 with h' | h' | h' | h' <;> rw [h'] <;> decide
      rw [hiff]
    refine ⟨T2, ⟨⟨hLS2, hD4_pos2, hD4_le2, j2, u1, hu1_lo, hu1_hi, hph2,
      B, E, fun a => by simp [B], rfl, ubar, t1, fun _ => rfl, b, rfl, V, rfl, X2, hX2_def,
      hsin2_sum, hb_le, hV_le, hubar_le, ht1_center, ht1_bound, by simpa [T2, Macrostate.rotate_D4] using hD4_le_16V_4b,
      ?_, fun r => hX1_m3 (r + 3), fun r => hX1_M (r + 3), ?_, ?_⟩⟩⟩
    · simp only [X2, Fin.reduceAdd]; linarith
    · intro r
      have hr : r + 2 + 3 = r + 3 + 2 := by fin_cases r <;> decide
      simpa only [X2, hr] using hX1_opp (r + 3)
    · simp only [X2, Fin.reduceAdd]; linarith

end KuramotoSync.NearBase
