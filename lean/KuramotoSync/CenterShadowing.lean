import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic
import KuramotoSync.GlobalDynamics
import KuramotoSync.KuramotoODE
import KuramotoSync.StrictSaddleNull
import KuramotoSync.ProductCubicSaddle

/-!
# Center-Manifold Cubic Reduction & Shadowing Null-Set Pullback (O'Keeffe Appendices C & E)

This module formally proves inside Lean 4.36.0:

1. **Shift, `2π`-periodicity, and signature decomposition for `kuramotoFlow G`** (Part 1):
   `kuramotoField G` and `kuramotoFlow G` are invariant under `θ ↦ θ + c • 1 + (2π) • k`
   (`c : ℝ`, `k : Fin n → ℤ`), and `phaseSignature hn θ₁ = phaseSignature hn θ₂` iff `θ₁` and
   `θ₂` differ by such a shift.
2. **Rigid group coordinate matrix `J`, positive-definite mass matrix `M = Jᵀ J`, and rescaled
   ellipsoid `W = (4 m_adj)⁻¹ M`** (Part 2):
   Connects `GlobalDynamics.flat_square_state_structure_and_gap` directly to the `3 × 3`
   symmetric positive-definite matrix `W` and proves `H(θ*) *ᵥ J_k = 0` for every rigid column
   `J_k` at a flat square state `θ*`, as well as the exact trigonometric gradient identity
   `Jᵀ *ᵥ kuramotoField G (θ* + J x) = -(4 m_adj) ![cos x₀ sin x₁ sin x₂, ...]`.
3. **Exact integral-remainder cubic expansion & O'Keeffe Appendix C (`reduced_center_field_blowUp`)**
   (Part 3):
   For ANY local center-manifold graph `h : (Fin 3 → ℝ) → V_perp` with `h(0) = 0, Dh(0) = 0`
   (expressed via its `C³` Taylor quadratic quotient `h(r • ω) = r² • h_quad r ω`), the exact
   reduced 3D center ODE
   `F_red(x) = M⁻¹ *ᵥ (Jᵀ *ᵥ kuramotoField G (θ* + J x + h x))`
   satisfies `ProductCubicSaddle.ProductCubicBlowUp W F_red` with explicit bounded, Lipschitz
   cubic remainder `rem r ω`.
4. **Shadowing Null-Set Pullback & Global Square-State Basin (`flat_square_class_basin_null`)**
   (Part 4):
   Given classical **Fenichel (1971)** center-manifold & `C¹` strong-stable fibration data
   (`FenichelCenterManifoldData`), invokes our unconditionally Lean-proved
   `ProductCubicSaddle.product_cubic_saddle_null_basin` on `F_red`, pulls back the 3D null
   center basin to `Fin n → ℝ` via Fubini + `KuramotoODE.addHaar_zero_of_expansive_map_to_null`,
   and globalizes over countable rational rotations, `2π`-lattice shifts, and integer times via
   `KuramotoODE.kuramotoFlow_preimage_null`.
-/

namespace KuramotoSync.CenterShadowing

open MeasureTheory Metric Set Filter Matrix
open scoped BigOperators NNReal Topology
open KuramotoSync.GlobalDynamics KuramotoSync.KuramotoODE KuramotoSync.ProductCubicSaddle

/-! ### Part 1: Shift / `2π`-Periodicity Invariance & Phase Signatures -/

/-- `kuramotoField G` is invariant under adding a global constant `c` and integer multiples of `2π`. -/
lemma kuramotoField_add_const_two_pi {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (θ : Fin n → ℝ) (c : ℝ) (k : Fin n → ℤ) :
    kuramotoField G (fun a => θ a + c + 2 * Real.pi * (k a : ℝ)) = kuramotoField G θ := by
  ext a
  simp only [kuramotoField]
  rw [neg_inj]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : G.Adj a b
  · simp only [hab, ↓reduceIte]
    have harg : (θ a + c + 2 * Real.pi * (k a : ℝ)) - (θ b + c + 2 * Real.pi * (k b : ℝ)) =
        (θ a - θ b) + ((k a - k b : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg]
    exact Real.sin_add_int_mul_two_pi (θ a - θ b) (k a - k b)
  · simp [hab]

/-- The global Kuramoto flow `kuramotoFlow G` commutes with `θ ↦ θ + c • 1 + (2π) • k`. -/
lemma kuramotoFlow_add_const_two_pi {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : ℝ) (θ₀ : Fin n → ℝ) (c : ℝ) (k : Fin n → ℤ) :
    kuramotoFlow G t (fun a => θ₀ a + c + 2 * Real.pi * (k a : ℝ)) =
      fun a => kuramotoFlow G t θ₀ a + c + 2 * Real.pi * (k a : ℝ) := by
  let α : ℝ → (Fin n → ℝ) := fun s a => kuramotoFlow G s θ₀ a + c + 2 * Real.pi * (k a : ℝ)
  have hα_d : ∀ s : ℝ, HasDerivAt α (kuramotoField G (α s)) s := fun s => by
    rw [kuramotoField_add_const_two_pi]
    rw [hasDerivAt_pi]
    intro a
    have h1 := hasDerivAt_pi.mp (kuramotoFlow_hasDerivAt G θ₀ s) a
    exact (h1.add_const c).add_const (2 * Real.pi * (k a : ℝ))
  have huniq := kuramotoFlow_unique G (t₀ := 0) hα_d t
  have hα0 : α 0 = fun a => θ₀ a + c + 2 * Real.pi * (k a : ℝ) := by
    ext a; simp [α, kuramotoFlow_zero]
  rw [sub_zero, hα0] at huniq
  exact huniq.symm

/-- Two phase vectors have the same `phaseSignature` only if they differ by a global constant
shift plus integer multiples of `2π`. -/
lemma exists_const_int_of_phaseSignature_eq {n : ℕ} (hn : 1 ≤ n)
    {θ₁ θ₂ : Fin n → ℝ} (hsig : phaseSignature hn θ₁ = phaseSignature hn θ₂) :
    ∃ (c : ℝ) (k : Fin n → ℤ), ∀ a : Fin n, θ₁ a = θ₂ a + c + 2 * Real.pi * (k a : ℝ) := by
  let a0 : Fin n := ⟨0, by omega⟩
  have hex : ∀ a : Fin n, ∃ m : ℤ, θ₁ a - θ₁ a0 = θ₂ a - θ₂ a0 + (m : ℝ) * (2 * Real.pi) := fun a => by
    have ha := congr_fun hsig a
    simp only [phaseSignature] at ha
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp ha
    have him := congr_arg Complex.im hm
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat] at him
    refine ⟨m, ?_⟩
    linarith
  choose k hk using hex
  refine ⟨θ₁ a0 - θ₂ a0, k, fun a => ?_⟩
  linarith [hk a]

/-! ### Part 2: Smooth Integral-Remainder Building Blocks (`σ`, `κ_c`, `τ_s`) -/

/-- Smooth entire quotient `σ(t) = ∫₀¹ cos(s t) ds`, satisfying `t * σ(t) = sin t` everywhere. -/
noncomputable def sigmaSinc (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, Real.cos (s * t)

/-- Smooth entire quotient `κ_c(t) = ∫₀¹ (-sin(s t)) ds`, satisfying `t * κ_c(t) = cos t - 1`. -/
noncomputable def kappaCos (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, -(Real.sin (s * t))

/-- Smooth entire quotient `τ_s(t) = ∫₀¹ s κ_c(s t) ds`, satisfying `t * τ_s(t) = σ(t) - 1`. -/
noncomputable def tauSinc (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, s * kappaCos (s * t)

lemma sigmaSinc_mul (t : ℝ) : t * sigmaSinc t = Real.sin t := by
  unfold sigmaSinc
  rw [← intervalIntegral.integral_const_mul]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun s => Real.sin (s * t)) (f' := fun s => t * Real.cos (s * t))
    (fun s _ => by
      have h1 : HasDerivAt (fun u => u * t) t s := by simpa using (hasDerivAt_id s).mul_const t
      have h2 := (Real.hasDerivAt_sin (s * t)).comp s h1
      change HasDerivAt (fun u => Real.sin (u * t)) (Real.cos (s * t) * t) s at h2
      convert h2 using 1; ring)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [hftc]; simp

lemma abs_sigmaSinc_le_one (t : ℝ) : |sigmaSinc t| ≤ 1 := by
  unfold sigmaSinc
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1)
    (f := fun s => Real.cos (s * t))
    (fun s _ => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (s * t))
  simpa [Real.norm_eq_abs] using h

lemma abs_sigmaSinc_sub_le (t₁ t₂ : ℝ) : |sigmaSinc t₁ - sigmaSinc t₂| ≤ |t₁ - t₂| := by
  unfold sigmaSinc
  rw [← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := |t₁ - t₂|) (f := fun s => Real.cos (s * t₁) - Real.cos (s * t₂))
    (fun s hs => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      rw [Real.norm_eq_abs]
      have hlip : |Real.cos (s * t₁) - Real.cos (s * t₂)| ≤ |s * t₁ - s * t₂| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (s * t₁) (s * t₂)
      have hs_abs : |s| ≤ 1 := by rw [abs_of_pos hs.1]; exact hs.2
      calc |Real.cos (s * t₁) - Real.cos (s * t₂)| ≤ |s * (t₁ - t₂)| := by
            simpa [mul_sub] using hlip
        _ = |s| * |t₁ - t₂| := abs_mul _ _
        _ ≤ 1 * |t₁ - t₂| := mul_le_mul_of_nonneg_right hs_abs (abs_nonneg _)
        _ = |t₁ - t₂| := one_mul _)
  simpa [Real.norm_eq_abs] using h

lemma continuous_sigmaSinc : Continuous sigmaSinc :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun t₁ t₂ => by
    simpa [Real.dist_eq] using abs_sigmaSinc_sub_le t₁ t₂).continuous

lemma kappaCos_mul (t : ℝ) : t * kappaCos t = Real.cos t - 1 := by
  unfold kappaCos
  rw [← intervalIntegral.integral_const_mul]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun s => Real.cos (s * t)) (f' := fun s => t * (-Real.sin (s * t)))
    (fun s _ => by
      have h1 : HasDerivAt (fun u => u * t) t s := by simpa using (hasDerivAt_id s).mul_const t
      have h2 := (Real.hasDerivAt_cos (s * t)).comp s h1
      change HasDerivAt (fun u => Real.cos (u * t)) (-Real.sin (s * t) * t) s at h2
      convert h2 using 1; ring)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [hftc]; simp

lemma abs_kappaCos_le_one (t : ℝ) : |kappaCos t| ≤ 1 := by
  unfold kappaCos
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1)
    (f := fun s => -(Real.sin (s * t)))
    (fun s _ => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (s * t))
  simpa [Real.norm_eq_abs] using h

lemma abs_kappaCos_sub_le (t₁ t₂ : ℝ) : |kappaCos t₁ - kappaCos t₂| ≤ |t₁ - t₂| := by
  unfold kappaCos
  rw [← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := |t₁ - t₂|) (f := fun s => -(Real.sin (s * t₁)) - -(Real.sin (s * t₂)))
    (fun s hs => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      rw [Real.norm_eq_abs]
      have hrew : -(Real.sin (s * t₁)) - -(Real.sin (s * t₂)) = Real.sin (s * t₂) - Real.sin (s * t₁) := by ring
      rw [hrew]
      have hlip : |Real.sin (s * t₂) - Real.sin (s * t₁)| ≤ |s * t₂ - s * t₁| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (s * t₂) (s * t₁)
      have hs_abs : |s| ≤ 1 := by rw [abs_of_pos hs.1]; exact hs.2
      calc |Real.sin (s * t₂) - Real.sin (s * t₁)| ≤ |s * (t₂ - t₁)| := by
            simpa [mul_sub] using hlip
        _ = |s| * |t₁ - t₂| := by rw [abs_mul, abs_sub_comm]
        _ ≤ 1 * |t₁ - t₂| := mul_le_mul_of_nonneg_right hs_abs (abs_nonneg _)
        _ = |t₁ - t₂| := one_mul _)
  simpa [Real.norm_eq_abs] using h

lemma continuous_kappaCos : Continuous kappaCos :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun t₁ t₂ => by
    simpa [Real.dist_eq] using abs_kappaCos_sub_le t₁ t₂).continuous

lemma tauSinc_mul (t : ℝ) : t * tauSinc t = sigmaSinc t - 1 := by
  have hsub : sigmaSinc t - 1 = ∫ s in (0 : ℝ)..1, (Real.cos (s * t) - 1) := by
    unfold sigmaSinc
    rw [intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable continuous_const 0 1)]
    simp
  rw [hsub]
  unfold tauSinc
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have h := kappaCos_mul (s * t)
  linarith

lemma abs_tauSinc_le_one (t : ℝ) : |tauSinc t| ≤ 1 := by
  unfold tauSinc
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1)
    (f := fun s => s * kappaCos (s * t))
    (fun s hs => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs.1]
      calc s * |kappaCos (s * t)| ≤ 1 * 1 := mul_le_mul hs.2 (abs_kappaCos_le_one _) (abs_nonneg _) (by norm_num)
        _ = 1 := one_mul 1)
  simpa [Real.norm_eq_abs] using h

lemma abs_tauSinc_sub_le (t₁ t₂ : ℝ) : |tauSinc t₁ - tauSinc t₂| ≤ |t₁ - t₂| := by
  unfold tauSinc
  have hcont : ∀ t, Continuous (fun s => s * kappaCos (s * t)) := fun t =>
    continuous_id.mul (continuous_kappaCos.comp (continuous_id.mul continuous_const))
  rw [← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (hcont t₁) 0 1)
    (Continuous.intervalIntegrable (hcont t₂) 0 1)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := |t₁ - t₂|) (f := fun s => s * kappaCos (s * t₁) - s * kappaCos (s * t₂))
    (fun s hs => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hs.1]
      have hlip := abs_kappaCos_sub_le (s * t₁) (s * t₂)
      have hst : |s * t₁ - s * t₂| = s * |t₁ - t₂| := by rw [← mul_sub, abs_mul, abs_of_pos hs.1]
      rw [hst] at hlip
      have hs1 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
      calc s * |kappaCos (s * t₁) - kappaCos (s * t₂)| ≤ s * (s * |t₁ - t₂|) :=
            mul_le_mul_of_nonneg_left hlip (le_of_lt hs.1)
        _ = s ^ 2 * |t₁ - t₂| := by ring
        _ ≤ 1 * |t₁ - t₂| := mul_le_mul_of_nonneg_right hs1 (abs_nonneg _)
        _ = |t₁ - t₂| := one_mul _)
  simpa [Real.norm_eq_abs] using h

/-- Exact cubic remainder factor for `cos(r a) sin(r b) sin(r c) - r² b c = r³ * trigCubicRem r a b c`. -/
noncomputable def trigCubicRem (r a b c : ℝ) : ℝ :=
  b * c * (a * kappaCos (r * a) * sigmaSinc (r * b) * sigmaSinc (r * c) +
    b * tauSinc (r * b) * sigmaSinc (r * c) + c * tauSinc (r * c))

lemma trigCubicRem_eq (r a b c : ℝ) :
    Real.cos (r * a) * Real.sin (r * b) * Real.sin (r * c) - r ^ 2 * (b * c) =
      r ^ 3 * trigCubicRem r a b c := by
  have hsb : Real.sin (r * b) = (r * b) * sigmaSinc (r * b) := (sigmaSinc_mul (r * b)).symm
  have hsc : Real.sin (r * c) = (r * c) * sigmaSinc (r * c) := (sigmaSinc_mul (r * c)).symm
  have hca : Real.cos (r * a) = 1 + (r * a) * kappaCos (r * a) := by
    linarith [kappaCos_mul (r * a)]
  have htb : sigmaSinc (r * b) = 1 + (r * b) * tauSinc (r * b) := by
    linarith [tauSinc_mul (r * b)]
  have htc : sigmaSinc (r * c) = 1 + (r * c) * tauSinc (r * c) := by
    linarith [tauSinc_mul (r * c)]
  rw [hsb, hsc]
  unfold trigCubicRem
  have hdiff : Real.cos (r * a) * sigmaSinc (r * b) * sigmaSinc (r * c) - 1 =
      (Real.cos (r * a) - 1) * sigmaSinc (r * b) * sigmaSinc (r * c) +
      (sigmaSinc (r * b) - 1) * sigmaSinc (r * c) +
      (sigmaSinc (r * c) - 1) := by ring
  have hrew : Real.cos (r * a) * (r * b * sigmaSinc (r * b)) * (r * c * sigmaSinc (r * c)) - r ^ 2 * (b * c) =
      r ^ 2 * (b * c) * (Real.cos (r * a) * sigmaSinc (r * b) * sigmaSinc (r * c) - 1) := by ring
  rw [hrew, hdiff]
  have h1 : Real.cos (r * a) - 1 = r * a * kappaCos (r * a) := by linarith [hca]
  have h2 : sigmaSinc (r * b) - 1 = r * b * tauSinc (r * b) := by linarith [htb]
  have h3 : sigmaSinc (r * c) - 1 = r * c * tauSinc (r * c) := by linarith [htc]
  rw [h1, h2, h3]; ring

lemma trigCubicRem_bound {r a b c M : ℝ} (hM : 0 ≤ M)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) :
    |trigCubicRem r a b c| ≤ 3 * M ^ 3 := by
  unfold trigCubicRem
  have h1 : |a * kappaCos (r * a) * sigmaSinc (r * b) * sigmaSinc (r * c)| ≤ M := by
    rw [abs_mul, abs_mul, abs_mul]
    have hk := abs_kappaCos_le_one (r * a)
    have hs1 := abs_sigmaSinc_le_one (r * b)
    have hs2 := abs_sigmaSinc_le_one (r * c)
    have h12 : |a| * |kappaCos (r * a)| ≤ M := by nlinarith only [ha, hk, abs_nonneg a, abs_nonneg (kappaCos (r * a))]
    have h123 : |a| * |kappaCos (r * a)| * |sigmaSinc (r * b)| ≤ M := by
      nlinarith only [h12, hs1, abs_nonneg (sigmaSinc (r * b)), hM]
    nlinarith only [h123, hs2, abs_nonneg (sigmaSinc (r * c)), hM]
  have h2 : |b * tauSinc (r * b) * sigmaSinc (r * c)| ≤ M := by
    rw [abs_mul, abs_mul]
    have ht := abs_tauSinc_le_one (r * b)
    have hs := abs_sigmaSinc_le_one (r * c)
    have h12 : |b| * |tauSinc (r * b)| ≤ M := by nlinarith only [hb, ht, abs_nonneg b, abs_nonneg (tauSinc (r * b))]
    nlinarith only [h12, hs, abs_nonneg (sigmaSinc (r * c)), hM]
  have h3 : |c * tauSinc (r * c)| ≤ M := by
    rw [abs_mul]
    have ht := abs_tauSinc_le_one (r * c)
    nlinarith [abs_nonneg c, abs_nonneg (tauSinc (r * c))]
  have hsum : |a * kappaCos (r * a) * sigmaSinc (r * b) * sigmaSinc (r * c) +
      b * tauSinc (r * b) * sigmaSinc (r * c) + c * tauSinc (r * c)| ≤ 3 * M := by
    have t1 := abs_add_le (a * kappaCos (r * a) * sigmaSinc (r * b) * sigmaSinc (r * c) +
      b * tauSinc (r * b) * sigmaSinc (r * c)) (c * tauSinc (r * c))
    have t2 := abs_add_le (a * kappaCos (r * a) * sigmaSinc (r * b) * sigmaSinc (r * c))
      (b * tauSinc (r * b) * sigmaSinc (r * c))
    linarith
  have hbc : |b * c| ≤ M ^ 2 := by
    rw [abs_mul]; nlinarith [abs_nonneg b, abs_nonneg c]
  rw [abs_mul]
  calc |b * c| * |a * kappaCos (r * a) * sigmaSinc (r * b) * sigmaSinc (r * c) +
        b * tauSinc (r * b) * sigmaSinc (r * c) + c * tauSinc (r * c)|
      ≤ M ^ 2 * (3 * M) := mul_le_mul hbc hsum (abs_nonneg _) (sq_nonneg M)
    _ = 3 * M ^ 3 := by ring

/-- Helper for Lipschitz bound on products of 2 bounded Lipschitz quantities. -/
lemma abs_mul_sub_mul_le {u₁ u₂ v₁ v₂ Mu Mv : ℝ}
    (hu : |u₁| ≤ Mu) (hv : |v₂| ≤ Mv) :
    |u₁ * v₁ - u₂ * v₂| ≤ Mu * |v₁ - v₂| + Mv * |u₁ - u₂| := by
  have hrew : u₁ * v₁ - u₂ * v₂ = u₁ * (v₁ - v₂) + (u₁ - u₂) * v₂ := by ring
  rw [hrew]
  calc |u₁ * (v₁ - v₂) + (u₁ - u₂) * v₂|
      ≤ |u₁ * (v₁ - v₂)| + |(u₁ - u₂) * v₂| := abs_add_le _ _
    _ = |u₁| * |v₁ - v₂| + |v₂| * |u₁ - u₂| := by rw [abs_mul, abs_mul, mul_comm |u₁ - u₂|]
    _ ≤ Mu * |v₁ - v₂| + Mv * |u₁ - u₂| :=
        add_le_add (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hv (abs_nonneg _))

lemma trigCubicRem_lip {R₀ M : ℝ} (hR₀ : 0 ≤ R₀) (hM : 0 ≤ M)
    {r₁ r₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (hr₁ : |r₁| ≤ R₀) (_hr₂ : |r₂| ≤ R₀)
    (ha₁ : |a₁| ≤ M) (ha₂ : |a₂| ≤ M)
    (hb₁ : |b₁| ≤ M) (hb₂ : |b₂| ≤ M)
    (hc₁ : |c₁| ≤ M) (hc₂ : |c₂| ≤ M) :
    |trigCubicRem r₁ a₁ b₁ c₁ - trigCubicRem r₂ a₂ b₂ c₂| ≤
      (9 * M ^ 2 + 6 * M ^ 3 * (R₀ + M)) *
        (|r₁ - r₂| + |a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂|) := by
  -- Helper for `|r₁ u₁ - r₂ u₂| ≤ R₀ |u₁ - u₂| + M |r₁ - r₂|`
  have hru : ∀ u₁ u₂ : ℝ, |u₂| ≤ M → |r₁ * u₁ - r₂ * u₂| ≤ R₀ * |u₁ - u₂| + M * |r₁ - r₂| :=
    fun u₁ u₂ hu₂ => abs_mul_sub_mul_le hr₁ hu₂
  let d := |r₁ - r₂| + |a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂|
  have hd_nn : 0 ≤ d := by dsimp only [d]; positivity
  have hra : |r₁ * a₁ - r₂ * a₂| ≤ (R₀ + M) * d := by
    have h1 := hru a₁ a₂ ha₂
    have h2 : |a₁ - a₂| ≤ d := by dsimp only [d]; linarith [abs_nonneg (r₁ - r₂), abs_nonneg (b₁ - b₂), abs_nonneg (c₁ - c₂)]
    have h3 : |r₁ - r₂| ≤ d := by dsimp only [d]; linarith [abs_nonneg (a₁ - a₂), abs_nonneg (b₁ - b₂), abs_nonneg (c₁ - c₂)]
    nlinarith only [h1, h2, h3, hR₀, hM]
  have hrb : |r₁ * b₁ - r₂ * b₂| ≤ (R₀ + M) * d := by
    have h1 := hru b₁ b₂ hb₂
    have h2 : |b₁ - b₂| ≤ d := by dsimp only [d]; linarith [abs_nonneg (r₁ - r₂), abs_nonneg (a₁ - a₂), abs_nonneg (c₁ - c₂)]
    have h3 : |r₁ - r₂| ≤ d := by dsimp only [d]; linarith [abs_nonneg (a₁ - a₂), abs_nonneg (b₁ - b₂), abs_nonneg (c₁ - c₂)]
    nlinarith only [h1, h2, h3, hR₀, hM]
  have hrc : |r₁ * c₁ - r₂ * c₂| ≤ (R₀ + M) * d := by
    have h1 := hru c₁ c₂ hc₂
    have h2 : |c₁ - c₂| ≤ d := by dsimp only [d]; linarith [abs_nonneg (r₁ - r₂), abs_nonneg (a₁ - a₂), abs_nonneg (b₁ - b₂)]
    have h3 : |r₁ - r₂| ≤ d := by dsimp only [d]; linarith [abs_nonneg (a₁ - a₂), abs_nonneg (b₁ - b₂), abs_nonneg (c₁ - c₂)]
    nlinarith only [h1, h2, h3, hR₀, hM]
  have hk_d : |kappaCos (r₁ * a₁) - kappaCos (r₂ * a₂)| ≤ (R₀ + M) * d :=
    le_trans (abs_kappaCos_sub_le _ _) hra
  have hsb_d : |sigmaSinc (r₁ * b₁) - sigmaSinc (r₂ * b₂)| ≤ (R₀ + M) * d :=
    le_trans (abs_sigmaSinc_sub_le _ _) hrb
  have hsc_d : |sigmaSinc (r₁ * c₁) - sigmaSinc (r₂ * c₂)| ≤ (R₀ + M) * d :=
    le_trans (abs_sigmaSinc_sub_le _ _) hrc
  have htb_d : |tauSinc (r₁ * b₁) - tauSinc (r₂ * b₂)| ≤ (R₀ + M) * d :=
    le_trans (abs_tauSinc_sub_le _ _) hrb
  have htc_d : |tauSinc (r₁ * c₁) - tauSinc (r₂ * c₂)| ≤ (R₀ + M) * d :=
    le_trans (abs_tauSinc_sub_le _ _) hrc
  -- Bound difference of each of the 3 inner terms
  let A₁ := a₁ * kappaCos (r₁ * a₁) * sigmaSinc (r₁ * b₁) * sigmaSinc (r₁ * c₁)
  let A₂ := a₂ * kappaCos (r₂ * a₂) * sigmaSinc (r₂ * b₂) * sigmaSinc (r₂ * c₂)
  let B₁ := b₁ * tauSinc (r₁ * b₁) * sigmaSinc (r₁ * c₁)
  let B₂ := b₂ * tauSinc (r₂ * b₂) * sigmaSinc (r₂ * c₂)
  let C₁ := c₁ * tauSinc (r₁ * c₁)
  let C₂ := c₂ * tauSinc (r₂ * c₂)
  have hda : |a₁ - a₂| ≤ d := by dsimp only [d]; linarith [abs_nonneg (r₁ - r₂), abs_nonneg (b₁ - b₂), abs_nonneg (c₁ - c₂)]
  have hdb : |b₁ - b₂| ≤ d := by dsimp only [d]; linarith [abs_nonneg (r₁ - r₂), abs_nonneg (a₁ - a₂), abs_nonneg (c₁ - c₂)]
  have hdc : |c₁ - c₂| ≤ d := by dsimp only [d]; linarith [abs_nonneg (r₁ - r₂), abs_nonneg (a₁ - a₂), abs_nonneg (b₁ - b₂)]
  have hA_d : |A₁ - A₂| ≤ (1 + 3 * M * (R₀ + M)) * d := by
    have h1 : |a₁ * kappaCos (r₁ * a₁) - a₂ * kappaCos (r₂ * a₂)| ≤ M * ((R₀ + M) * d) + 1 * d := by
      have t := abs_mul_sub_mul_le (u₁ := a₁) (u₂ := a₂) (v₁ := kappaCos (r₁ * a₁))
        (v₂ := kappaCos (r₂ * a₂)) ha₁ (abs_kappaCos_le_one (r₂ * a₂))
      nlinarith only [t, hk_d, hda, hM]
    have h1b : |a₁ * kappaCos (r₁ * a₁)| ≤ M := by
      rw [abs_mul]; nlinarith only [ha₁, abs_kappaCos_le_one (r₁ * a₁), abs_nonneg a₁, abs_nonneg (kappaCos (r₁ * a₁))]
    have h2 : |a₁ * kappaCos (r₁ * a₁) * sigmaSinc (r₁ * b₁) - a₂ * kappaCos (r₂ * a₂) * sigmaSinc (r₂ * b₂)| ≤
        M * ((R₀ + M) * d) + 1 * (M * ((R₀ + M) * d) + 1 * d) := by
      have t := abs_mul_sub_mul_le (u₁ := a₁ * kappaCos (r₁ * a₁)) (u₂ := a₂ * kappaCos (r₂ * a₂))
        (v₁ := sigmaSinc (r₁ * b₁)) (v₂ := sigmaSinc (r₂ * b₂)) h1b (abs_sigmaSinc_le_one (r₂ * b₂))
      nlinarith only [t, hsb_d, h1, hM]
    have h2b : |a₁ * kappaCos (r₁ * a₁) * sigmaSinc (r₁ * b₁)| ≤ M := by
      rw [abs_mul]; nlinarith only [h1b, abs_sigmaSinc_le_one (r₁ * b₁), abs_nonneg (a₁ * kappaCos (r₁ * a₁)), abs_nonneg (sigmaSinc (r₁ * b₁))]
    have h3 := abs_mul_sub_mul_le (u₁ := a₁ * kappaCos (r₁ * a₁) * sigmaSinc (r₁ * b₁))
      (u₂ := a₂ * kappaCos (r₂ * a₂) * sigmaSinc (r₂ * b₂))
      (v₁ := sigmaSinc (r₁ * c₁)) (v₂ := sigmaSinc (r₂ * c₂)) h2b (abs_sigmaSinc_le_one (r₂ * c₂))
    dsimp only [A₁, A₂]
    nlinarith only [h3, hsc_d, h2, hM]
  have hB_d : |B₁ - B₂| ≤ (1 + 2 * M * (R₀ + M)) * d := by
    have h1 : |b₁ * tauSinc (r₁ * b₁) - b₂ * tauSinc (r₂ * b₂)| ≤ M * ((R₀ + M) * d) + 1 * d := by
      have t := abs_mul_sub_mul_le (u₁ := b₁) (u₂ := b₂) (v₁ := tauSinc (r₁ * b₁))
        (v₂ := tauSinc (r₂ * b₂)) hb₁ (abs_tauSinc_le_one (r₂ * b₂))
      nlinarith only [t, htb_d, hdb, hM]
    have h1b : |b₁ * tauSinc (r₁ * b₁)| ≤ M := by
      rw [abs_mul]; nlinarith only [hb₁, abs_tauSinc_le_one (r₁ * b₁), abs_nonneg b₁, abs_nonneg (tauSinc (r₁ * b₁))]
    have h2 := abs_mul_sub_mul_le (u₁ := b₁ * tauSinc (r₁ * b₁)) (u₂ := b₂ * tauSinc (r₂ * b₂))
      (v₁ := sigmaSinc (r₁ * c₁)) (v₂ := sigmaSinc (r₂ * c₂)) h1b (abs_sigmaSinc_le_one (r₂ * c₂))
    dsimp only [B₁, B₂]
    nlinarith only [h2, hsc_d, h1, hM]
  have hC_d : |C₁ - C₂| ≤ (1 + M * (R₀ + M)) * d := by
    have t := abs_mul_sub_mul_le (u₁ := c₁) (u₂ := c₂) (v₁ := tauSinc (r₁ * c₁))
      (v₂ := tauSinc (r₂ * c₂)) hc₁ (abs_tauSinc_le_one (r₂ * c₂))
    dsimp only [C₁, C₂]
    nlinarith only [t, htc_d, hdc, hM]
  have hS_d : |(A₁ + B₁ + C₁) - (A₂ + B₂ + C₂)| ≤ (3 + 6 * M * (R₀ + M)) * d := by
    have hrew : (A₁ + B₁ + C₁) - (A₂ + B₂ + C₂) = (A₁ - A₂) + (B₁ - B₂) + (C₁ - C₂) := by ring
    rw [hrew]
    have t1 := abs_add_le ((A₁ - A₂) + (B₁ - B₂)) (C₁ - C₂)
    have t2 := abs_add_le (A₁ - A₂) (B₁ - B₂)
    nlinarith only [t1, t2, hA_d, hB_d, hC_d]
  have hS₂_b : |A₂ + B₂ + C₂| ≤ 3 * M := by
    have hA2 : |A₂| ≤ M := by
      dsimp only [A₂]; rw [abs_mul, abs_mul, abs_mul]
      have p1 : |a₂| * |kappaCos (r₂ * a₂)| ≤ M := by
        nlinarith only [ha₂, abs_kappaCos_le_one (r₂ * a₂), abs_nonneg a₂, abs_nonneg (kappaCos (r₂ * a₂))]
      have p2 : |a₂| * |kappaCos (r₂ * a₂)| * |sigmaSinc (r₂ * b₂)| ≤ M := by
        nlinarith only [p1, abs_sigmaSinc_le_one (r₂ * b₂), abs_nonneg (sigmaSinc (r₂ * b₂)), hM]
      nlinarith only [p2, abs_sigmaSinc_le_one (r₂ * c₂), abs_nonneg (sigmaSinc (r₂ * c₂)), hM]
    have hB2 : |B₂| ≤ M := by
      dsimp only [B₂]; rw [abs_mul, abs_mul]
      have p1 : |b₂| * |tauSinc (r₂ * b₂)| ≤ M := by
        nlinarith only [hb₂, abs_tauSinc_le_one (r₂ * b₂), abs_nonneg b₂, abs_nonneg (tauSinc (r₂ * b₂))]
      nlinarith only [p1, abs_sigmaSinc_le_one (r₂ * c₂), abs_nonneg (sigmaSinc (r₂ * c₂)), hM]
    have hC2 : |C₂| ≤ M := by
      dsimp only [C₂]; rw [abs_mul]
      nlinarith only [hc₂, abs_tauSinc_le_one (r₂ * c₂), abs_nonneg c₂, abs_nonneg (tauSinc (r₂ * c₂))]
    have t1 := abs_add_le (A₂ + B₂) C₂
    have t2 := abs_add_le A₂ B₂
    linarith
  have hbc₁ : |b₁ * c₁| ≤ M ^ 2 := by rw [abs_mul]; nlinarith only [hb₁, hc₁, abs_nonneg b₁, abs_nonneg c₁]
  have hbc_d : |b₁ * c₁ - b₂ * c₂| ≤ 2 * M * d := by
    have t := abs_mul_sub_mul_le (u₁ := b₁) (u₂ := b₂) (v₁ := c₁) (v₂ := c₂) hb₁ hc₂
    nlinarith only [t, hdb, hdc, hM]
  have hfin := abs_mul_sub_mul_le (u₁ := b₁ * c₁) (u₂ := b₂ * c₂)
    (v₁ := A₁ + B₁ + C₁) (v₂ := A₂ + B₂ + C₂) hbc₁ hS₂_b
  change |(b₁ * c₁) * (A₁ + B₁ + C₁) - (b₂ * c₂) * (A₂ + B₂ + C₂)| ≤ _
  have hcalc : M ^ 2 * ((3 + 6 * M * (R₀ + M)) * d) + 3 * M * (2 * M * d) =
      (9 * M ^ 2 + 6 * M ^ 3 * (R₀ + M)) * d := by ring
  nlinarith only [hfin, hS_d, hbc_d, hcalc, sq_nonneg M, hM]

/-- Exact cubic perturbation remainder for
`sin(Δθ + r A + r² B) - sin(Δθ + r A) - cos(Δθ) (r² B) = r³ * sinPerturbRem Δθ r A B`. -/
noncomputable def sinPerturbRem (Δθ r A B : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    B * (A + s * r * B) *
      (Real.cos Δθ * kappaCos (r * (A + s * r * B)) - Real.sin Δθ * sigmaSinc (r * (A + s * r * B)))

lemma sinPerturbRem_eq (Δθ r A B : ℝ) :
    Real.sin (Δθ + r * A + r ^ 2 * B) - Real.sin (Δθ + r * A) - Real.cos Δθ * (r ^ 2 * B) =
      r ^ 3 * sinPerturbRem Δθ r A B := by
  unfold sinPerturbRem
  rw [← intervalIntegral.integral_const_mul]
  have hcos_sub : ∀ t : ℝ, Real.cos (Δθ + t) - Real.cos Δθ =
      t * (Real.cos Δθ * kappaCos t - Real.sin Δθ * sigmaSinc t) := fun t => by
    rw [Real.cos_add]
    linear_combination -(Real.cos Δθ) * kappaCos_mul t + Real.sin Δθ * sigmaSinc_mul t
  have hlin_cont : Continuous (fun s : ℝ => A + s * r * B) :=
    continuous_const.add ((continuous_id.mul continuous_const).mul continuous_const)
  have hcont : Continuous (fun s : ℝ =>
      r ^ 3 * (B * (A + s * r * B) *
        (Real.cos Δθ * kappaCos (r * (A + s * r * B)) - Real.sin Δθ * sigmaSinc (r * (A + s * r * B))))) := by
    have harg : Continuous (fun s : ℝ => r * (A + s * r * B)) := continuous_const.mul hlin_cont
    exact continuous_const.mul ((continuous_const.mul hlin_cont).mul
      ((continuous_const.mul (continuous_kappaCos.comp harg)).sub
        (continuous_const.mul (continuous_sigmaSinc.comp harg))))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun s => Real.sin (Δθ + r * A + s * (r ^ 2 * B)) - s * (Real.cos Δθ * (r ^ 2 * B)))
    (f' := fun s => r ^ 3 * (B * (A + s * r * B) *
      (Real.cos Δθ * kappaCos (r * (A + s * r * B)) - Real.sin Δθ * sigmaSinc (r * (A + s * r * B)))))
    (fun s _ => by
      have harg_d : HasDerivAt (fun u => Δθ + r * A + u * (r ^ 2 * B)) (r ^ 2 * B) s := by
        simpa using ((hasDerivAt_id s).mul_const (r ^ 2 * B)).const_add (Δθ + r * A)
      have h1 := harg_d.sin
      have h2 : HasDerivAt (fun u => u * (Real.cos Δθ * (r ^ 2 * B))) (Real.cos Δθ * (r ^ 2 * B)) s := by
        simpa using (hasDerivAt_id s).mul_const (Real.cos Δθ * (r ^ 2 * B))
      have hd := h1.fun_sub h2
      convert hd using 1
      have hrew : Δθ + r * A + s * (r ^ 2 * B) = Δθ + r * (A + s * r * B) := by ring
      rw [hrew]
      have hc := hcos_sub (r * (A + s * r * B))
      linear_combination -(r ^ 2 * B) * hc)
    (Continuous.intervalIntegrable hcont 0 1)
  have hftc' : (∫ s in (0 : ℝ)..1, r ^ 3 * (B * (A + s * r * B) *
      (Real.cos Δθ * kappaCos (r * (A + s * r * B)) - Real.sin Δθ * sigmaSinc (r * (A + s * r * B))))) =
      Real.sin (Δθ + r * A + r ^ 2 * B) - Real.sin (Δθ + r * A) - Real.cos Δθ * (r ^ 2 * B) := by
    have h0 : Real.sin (Δθ + r * A + 1 * (r ^ 2 * B)) - 1 * (Real.cos Δθ * (r ^ 2 * B)) -
        (Real.sin (Δθ + r * A + 0 * (r ^ 2 * B)) - 0 * (Real.cos Δθ * (r ^ 2 * B))) =
        Real.sin (Δθ + r * A + r ^ 2 * B) - Real.sin (Δθ + r * A) - Real.cos Δθ * (r ^ 2 * B) := by
      simp only [one_mul, zero_mul, add_zero, sub_zero]; ring
    linarith [hftc, h0]
  exact hftc'.symm

lemma sinPerturbRem_bound {Δθ r A B R₀ MA MB : ℝ}
    (hR₀ : 0 ≤ R₀) (hMA : 0 ≤ MA) (hMB : 0 ≤ MB)
    (hr : |r| ≤ R₀) (hA : |A| ≤ MA) (hB : |B| ≤ MB) :
    |sinPerturbRem Δθ r A B| ≤ 2 * MB * (MA + R₀ * MB) := by
  unfold sinPerturbRem
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := 2 * MB * (MA + R₀ * MB))
    (f := fun s => B * (A + s * r * B) *
      (Real.cos Δθ * kappaCos (r * (A + s * r * B)) - Real.sin Δθ * sigmaSinc (r * (A + s * r * B))))
    (fun s hs => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |A + s * r * B| ≤ MA + R₀ * MB := by
        have hsrB : |s * r * B| ≤ R₀ * MB := by
          rw [abs_mul, abs_mul, abs_of_pos hs.1]
          have hrB : |r| * |B| ≤ R₀ * MB := mul_le_mul hr hB (abs_nonneg _) hR₀
          calc s * |r| * |B| = s * (|r| * |B|) := by ring
            _ ≤ 1 * (R₀ * MB) := mul_le_mul hs.2 hrB (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
            _ = R₀ * MB := one_mul _
        calc |A + s * r * B| ≤ |A| + |s * r * B| := abs_add_le _ _
          _ ≤ MA + R₀ * MB := add_le_add hA hsrB
      have h2 : |Real.cos Δθ * kappaCos (r * (A + s * r * B)) - Real.sin Δθ * sigmaSinc (r * (A + s * r * B))| ≤ 2 := by
        have hc1 : |Real.cos Δθ * kappaCos (r * (A + s * r * B))| ≤ 1 := by
          rw [abs_mul]; nlinarith only [Real.abs_cos_le_one Δθ, abs_kappaCos_le_one (r * (A + s * r * B)),
            abs_nonneg (Real.cos Δθ), abs_nonneg (kappaCos (r * (A + s * r * B)))]
        have hs1 : |Real.sin Δθ * sigmaSinc (r * (A + s * r * B))| ≤ 1 := by
          rw [abs_mul]; nlinarith only [Real.abs_sin_le_one Δθ, abs_sigmaSinc_le_one (r * (A + s * r * B)),
            abs_nonneg (Real.sin Δθ), abs_nonneg (sigmaSinc (r * (A + s * r * B)))]
        have t := abs_sub (Real.cos Δθ * kappaCos (r * (A + s * r * B))) (Real.sin Δθ * sigmaSinc (r * (A + s * r * B)))
        linarith
      have h12 : |B| * |A + s * r * B| ≤ MB * (MA + R₀ * MB) :=
        mul_le_mul hB h1 (abs_nonneg _) hMB
      calc |B| * |A + s * r * B| *
            |Real.cos Δθ * kappaCos (r * (A + s * r * B)) - Real.sin Δθ * sigmaSinc (r * (A + s * r * B))|
          ≤ (MB * (MA + R₀ * MB)) * 2 :=
            mul_le_mul h12 h2 (abs_nonneg _) (mul_nonneg hMB (add_nonneg hMA (mul_nonneg hR₀ hMB)))
        _ = 2 * MB * (MA + R₀ * MB) := by ring)
  simpa [Real.norm_eq_abs] using h

lemma sinPerturbRem_lip {Δθ R₀ MA MB : ℝ}
    (hR₀ : 0 ≤ R₀) (hMA : 0 ≤ MA) (hMB : 0 ≤ MB)
    {r₁ r₂ A₁ A₂ B₁ B₂ : ℝ}
    (hr₁ : |r₁| ≤ R₀) (hr₂ : |r₂| ≤ R₀)
    (hA₁ : |A₁| ≤ MA) (hA₂ : |A₂| ≤ MA)
    (hB₁ : |B₁| ≤ MB) (hB₂ : |B₂| ≤ MB) :
    |sinPerturbRem Δθ r₁ A₁ B₁ - sinPerturbRem Δθ r₂ A₂ B₂| ≤
      let K := MA + R₀ * MB
      (2 * K + 2 * MB * (1 + R₀ + MB) + 2 * MB * K * (K + R₀ * (1 + R₀ + MB))) *
        (|r₁ - r₂| + |A₁ - A₂| + |B₁ - B₂|) := by
  dsimp only
  let K := MA + R₀ * MB
  have hK_nn : 0 ≤ K := add_nonneg hMA (mul_nonneg hR₀ hMB)
  let d := |r₁ - r₂| + |A₁ - A₂| + |B₁ - B₂|
  have hd_nn : 0 ≤ d := by dsimp only [d]; positivity
  let f : ℝ → ℝ → ℝ → ℝ → ℝ := fun r A B s =>
    B * (A + s * r * B) *
      (Real.cos Δθ * kappaCos (r * (A + s * r * B)) - Real.sin Δθ * sigmaSinc (r * (A + s * r * B)))
  have hf_cont : ∀ r A B, Continuous (f r A B) := fun r A B => by
    have hlin : Continuous (fun s : ℝ => A + s * r * B) :=
      continuous_const.add ((continuous_id.mul continuous_const).mul continuous_const)
    have harg : Continuous (fun s : ℝ => r * (A + s * r * B)) := continuous_const.mul hlin
    exact (continuous_const.mul hlin).mul
      ((continuous_const.mul (continuous_kappaCos.comp harg)).sub
        (continuous_const.mul (continuous_sigmaSinc.comp harg)))
  unfold sinPerturbRem
  rw [← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (hf_cont r₁ A₁ B₁) 0 1)
    (Continuous.intervalIntegrable (hf_cont r₂ A₂ B₂) 0 1)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := (2 * K + 2 * MB * (1 + R₀ + MB) + 2 * MB * K * (K + R₀ * (1 + R₀ + MB))) * d)
    (f := fun s => f r₁ A₁ B₁ s - f r₂ A₂ B₂ s)
    (fun s hs => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      rw [Real.norm_eq_abs]
      let u₁ := A₁ + s * r₁ * B₁
      let u₂ := A₂ + s * r₂ * B₂
      let w₁ := Real.cos Δθ * kappaCos (r₁ * u₁) - Real.sin Δθ * sigmaSinc (r₁ * u₁)
      let w₂ := Real.cos Δθ * kappaCos (r₂ * u₂) - Real.sin Δθ * sigmaSinc (r₂ * u₂)
      have hu1_b : |u₁| ≤ K := by
        dsimp only [u₁, K]
        have hsr : |s * r₁ * B₁| ≤ R₀ * MB := by
          rw [abs_mul, abs_mul, abs_of_pos hs.1]
          have h1 := mul_le_mul hr₁ hB₁ (abs_nonneg _) hR₀
          calc s * |r₁| * |B₁| = s * (|r₁| * |B₁|) := by ring
            _ ≤ 1 * (R₀ * MB) := mul_le_mul hs.2 h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
            _ = R₀ * MB := one_mul _
        exact le_trans (abs_add_le _ _) (add_le_add hA₁ hsr)
      have hu2_b : |u₂| ≤ K := by
        dsimp only [u₂, K]
        have hsr : |s * r₂ * B₂| ≤ R₀ * MB := by
          rw [abs_mul, abs_mul, abs_of_pos hs.1]
          have h1 := mul_le_mul hr₂ hB₂ (abs_nonneg _) hR₀
          calc s * |r₂| * |B₂| = s * (|r₂| * |B₂|) := by ring
            _ ≤ 1 * (R₀ * MB) := mul_le_mul hs.2 h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
            _ = R₀ * MB := one_mul _
        exact le_trans (abs_add_le _ _) (add_le_add hA₂ hsr)
      have hsrB_d : |s * r₁ * B₁ - s * r₂ * B₂| ≤ (R₀ + MB) * d := by
        have hrew : s * r₁ * B₁ - s * r₂ * B₂ = s * (r₁ * B₁ - r₂ * B₂) := by ring
        rw [hrew, abs_mul, abs_of_pos hs.1]
        have h1 := abs_mul_sub_mul_le (u₁ := r₁) (u₂ := r₂) (v₁ := B₁) (v₂ := B₂) hr₁ hB₂
        have hr_le : |r₁ - r₂| ≤ d := by dsimp only [d]; linarith [abs_nonneg (A₁ - A₂), abs_nonneg (B₁ - B₂)]
        have hB_le : |B₁ - B₂| ≤ d := by dsimp only [d]; linarith [abs_nonneg (r₁ - r₂), abs_nonneg (A₁ - A₂)]
        have h2 : |r₁ * B₁ - r₂ * B₂| ≤ (R₀ + MB) * d := by nlinarith only [h1, hr_le, hB_le, hR₀, hMB]
        calc s * |r₁ * B₁ - r₂ * B₂| ≤ 1 * ((R₀ + MB) * d) :=
              mul_le_mul hs.2 h2 (abs_nonneg _) (by norm_num)
          _ = (R₀ + MB) * d := one_mul _
      have hu_d : |u₁ - u₂| ≤ (1 + R₀ + MB) * d := by
        have hrew : u₁ - u₂ = (A₁ - A₂) + (s * r₁ * B₁ - s * r₂ * B₂) := by dsimp only [u₁, u₂]; ring
        rw [hrew]
        have hA_le : |A₁ - A₂| ≤ d := by dsimp only [d]; linarith [abs_nonneg (r₁ - r₂), abs_nonneg (B₁ - B₂)]
        have t := abs_add_le (A₁ - A₂) (s * r₁ * B₁ - s * r₂ * B₂)
        linarith
      have hru_d : |r₁ * u₁ - r₂ * u₂| ≤ (K + R₀ * (1 + R₀ + MB)) * d := by
        have t := abs_mul_sub_mul_le (u₁ := r₁) (u₂ := r₂) (v₁ := u₁) (v₂ := u₂) hr₁ hu2_b
        have hr_le : |r₁ - r₂| ≤ d := by dsimp only [d]; linarith [abs_nonneg (A₁ - A₂), abs_nonneg (B₁ - B₂)]
        nlinarith only [t, hu_d, hr_le, hR₀, hK_nn]
      have hw_d : |w₁ - w₂| ≤ 2 * (K + R₀ * (1 + R₀ + MB)) * d := by
        have hrew : w₁ - w₂ = Real.cos Δθ * (kappaCos (r₁ * u₁) - kappaCos (r₂ * u₂)) -
            Real.sin Δθ * (sigmaSinc (r₁ * u₁) - sigmaSinc (r₂ * u₂)) := by dsimp only [w₁, w₂]; ring
        rw [hrew]
        have hc1 : |Real.cos Δθ * (kappaCos (r₁ * u₁) - kappaCos (r₂ * u₂))| ≤ |r₁ * u₁ - r₂ * u₂| := by
          rw [abs_mul]
          calc |Real.cos Δθ| * |kappaCos (r₁ * u₁) - kappaCos (r₂ * u₂)|
              ≤ 1 * |r₁ * u₁ - r₂ * u₂| :=
                mul_le_mul (Real.abs_cos_le_one Δθ) (abs_kappaCos_sub_le _ _) (abs_nonneg _) (by norm_num)
            _ = |r₁ * u₁ - r₂ * u₂| := one_mul _
        have hs1 : |Real.sin Δθ * (sigmaSinc (r₁ * u₁) - sigmaSinc (r₂ * u₂))| ≤ |r₁ * u₁ - r₂ * u₂| := by
          rw [abs_mul]
          calc |Real.sin Δθ| * |sigmaSinc (r₁ * u₁) - sigmaSinc (r₂ * u₂)|
              ≤ 1 * |r₁ * u₁ - r₂ * u₂| :=
                mul_le_mul (Real.abs_sin_le_one Δθ) (abs_sigmaSinc_sub_le _ _) (abs_nonneg _) (by norm_num)
            _ = |r₁ * u₁ - r₂ * u₂| := one_mul _
        have t := abs_sub (Real.cos Δθ * (kappaCos (r₁ * u₁) - kappaCos (r₂ * u₂)))
          (Real.sin Δθ * (sigmaSinc (r₁ * u₁) - sigmaSinc (r₂ * u₂)))
        linarith
      have hw2_b : |w₂| ≤ 2 := by
        dsimp only [w₂]
        have hc1 : |Real.cos Δθ * kappaCos (r₂ * u₂)| ≤ 1 := by
          rw [abs_mul]; nlinarith only [Real.abs_cos_le_one Δθ, abs_kappaCos_le_one (r₂ * u₂),
            abs_nonneg (Real.cos Δθ), abs_nonneg (kappaCos (r₂ * u₂))]
        have hs1 : |Real.sin Δθ * sigmaSinc (r₂ * u₂)| ≤ 1 := by
          rw [abs_mul]; nlinarith only [Real.abs_sin_le_one Δθ, abs_sigmaSinc_le_one (r₂ * u₂),
            abs_nonneg (Real.sin Δθ), abs_nonneg (sigmaSinc (r₂ * u₂))]
        linarith [abs_sub (Real.cos Δθ * kappaCos (r₂ * u₂)) (Real.sin Δθ * sigmaSinc (r₂ * u₂))]
      have hBu1_b : |B₁ * u₁| ≤ MB * K := by
        rw [abs_mul]; exact mul_le_mul hB₁ hu1_b (abs_nonneg _) hMB
      have hBu_d : |B₁ * u₁ - B₂ * u₂| ≤ (MB * (1 + R₀ + MB) + K) * d := by
        have t := abs_mul_sub_mul_le (u₁ := B₁) (u₂ := B₂) (v₁ := u₁) (v₂ := u₂) hB₁ hu2_b
        have hB_le : |B₁ - B₂| ≤ d := by dsimp only [d]; linarith [abs_nonneg (r₁ - r₂), abs_nonneg (A₁ - A₂)]
        nlinarith only [t, hu_d, hB_le, hMB, hK_nn]
      have hfin := abs_mul_sub_mul_le (u₁ := B₁ * u₁) (u₂ := B₂ * u₂) (v₁ := w₁) (v₂ := w₂) hBu1_b hw2_b
      change |(B₁ * u₁) * w₁ - (B₂ * u₂) * w₂| ≤ _
      have hw_scaled := mul_le_mul_of_nonneg_left hw_d (mul_nonneg hMB hK_nn)
      have hBu_scaled := mul_le_mul_of_nonneg_left hBu_d (by norm_num : (0 : ℝ) ≤ 2)
      have halg : MB * K * (2 * (K + R₀ * (1 + R₀ + MB)) * d) + 2 * ((MB * (1 + R₀ + MB) + K) * d) =
          (2 * K + 2 * MB * (1 + R₀ + MB) + 2 * MB * K * (K + R₀ * (1 + R₀ + MB))) * d := by ring
      linarith only [hfin, hw_scaled, hBu_scaled, halg])
  simpa [Real.norm_eq_abs] using h

/-! ### Part 3: Rigid Group Coordinates, Mass Matrix, Ellipsoid `W`, and Exact Reduced Field -/

/-- `n × 3` matrix `J` whose columns are the zero-mean rigid group displacement basis vectors
`rigidCentered g (Pi.single k 1)`. -/
noncomputable def rigidMat {n : ℕ} (g : Fin n → Fin 4) : Matrix (Fin n) (Fin 3) ℝ :=
  fun a k => rigidCentered g (Pi.single k 1) a

lemma rigidShift_linear {n : ℕ} (g : Fin n → Fin 4) (x : Fin 3 → ℝ) (a : Fin n) :
    rigidShift g x a = ∑ k : Fin 3, rigidShift g (Pi.single k 1) a * x k := by
  simp only [Fin.sum_univ_three, rigidShift]
  rcases (by decide : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) (g a) with h | h | h | h
  · simp [h]
  · simp [h]; ring
  · simp [h]
  · simp [h]

lemma rigidCentered_eq_mulVec {n : ℕ} (g : Fin n → Fin 4) (x : Fin 3 → ℝ) :
    rigidCentered g x = rigidMat g *ᵥ x := by
  ext a
  simp only [rigidMat, Matrix.mulVec, dotProduct, rigidCentered]
  have h1 : rigidShift g x a = ∑ k : Fin 3, rigidShift g (Pi.single k 1) a * x k :=
    rigidShift_linear g x a
  have h2 : ∑ b : Fin n, rigidShift g x b =
      ∑ k : Fin 3, (∑ b : Fin n, rigidShift g (Pi.single k 1) b) * x k := by
    simp_rw [rigidShift_linear g x, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- `3 × 3` symmetric mass matrix `M = Jᵀ J` of the zero-mean rigid group displacements. -/
noncomputable def rigidMassMat {n : ℕ} (g : Fin n → Fin 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  (rigidMat g)ᵀ * rigidMat g

lemma rigidMassMat_isSymm {n : ℕ} (g : Fin n → Fin 4) : (rigidMassMat g).IsSymm := by
  ext i j
  simp [rigidMassMat, Matrix.transpose_apply, Matrix.mul_apply, mul_comm]

lemma rigidMassMat_quad {n : ℕ} (g : Fin n → Fin 4) (x : Fin 3 → ℝ) :
    dotProduct x (rigidMassMat g *ᵥ x) = ∑ a : Fin n, (rigidCentered g x a) ^ 2 := by
  rw [rigidCentered_eq_mulVec, rigidMassMat, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  simp [dotProduct, sq]

/-- Rescaled `3 × 3` ellipsoid matrix `W = (4 m_adj)⁻¹ M` matching `P(x) = x₀ x₁ x₂`. -/
noncomputable def squareEllipsoidMat {n : ℕ} (g : Fin n → Fin 4) (m_adj : ℕ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ((4 * (m_adj : ℝ))⁻¹) • rigidMassMat g

lemma squareEllipsoidMat_isSymmPosDef3 {n : ℕ} (g : Fin n → Fin 4) {m_adj : ℕ}
    (hm_pos : 0 < m_adj)
    (hmass_pd : ∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < ∑ a : Fin n, (rigidCentered g x a) ^ 2) :
    IsSymmPosDef3 (squareEllipsoidMat g m_adj) := by
  have hc_pos : 0 < (4 * (m_adj : ℝ))⁻¹ := by positivity
  refine ⟨?_, fun v hv => ?_⟩
  · ext i j
    simp only [squareEllipsoidMat, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    have hsym := congr_fun (congr_fun (rigidMassMat_isSymm g).eq i) j
    simp only [Matrix.transpose_apply] at hsym
    rw [hsym]
  · simp only [squareEllipsoidMat, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      rigidMassMat_quad]
    exact mul_pos hc_pos (hmass_pd v hv)

/-- Exact reduced 3D center vector field on a center-manifold graph `h : (Fin 3 → ℝ) → V_perp`:
`F_red(x) = M⁻¹ *ᵥ (Jᵀ *ᵥ kuramotoField G (θ* + J x + h x))`,
where `M⁻¹ = (4 m_adj)⁻¹ • W⁻¹ = (4 m_adj)⁻¹ • (mkSPD3Root hW).S`. -/
noncomputable def reducedCenterField {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (g : Fin n → Fin 4) (m_adj : ℕ) (θ_star : Fin n → ℝ)
    (hW : IsSymmPosDef3 (squareEllipsoidMat g m_adj))
    (h : (Fin 3 → ℝ) → (Fin n → ℝ)) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (((4 * (m_adj : ℝ))⁻¹) • (mkSPD3Root hW).S) *ᵥ
    ((rigidMat g)ᵀ *ᵥ kuramotoField G (fun a => θ_star a + rigidCentered g x a + h x a))

/-- Directional derivative of `kuramotoEnergy G` at `θ` along `v` equals `-v ⬝ᵥ kuramotoField G θ`. -/
lemma kuramotoEnergy_directional_deriv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (θ v : Fin n → ℝ) :
    HasDerivAt (fun t => kuramotoEnergy G (fun a => θ a + t * v a))
      (-dotProduct v (kuramotoField G θ)) 0 := by
  have hterm : ∀ a b : Fin n,
      HasDerivAt (fun t => if G.Adj a b then 1 - Real.cos ((θ a + t * v a) - (θ b + t * v b)) else 0)
        (if G.Adj a b then Real.sin (θ a - θ b) * (v a - v b) else 0) 0 := fun a b => by
    by_cases hab : G.Adj a b
    · simp only [hab, ↓reduceIte]
      have harg : HasDerivAt (fun t : ℝ => (θ a + t * v a) - (θ b + t * v b)) (v a - v b) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => θ a + t * v a) (v a) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v a)).const_add (θ a)
        have h2 : HasDerivAt (fun t : ℝ => θ b + t * v b) (v b) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v b)).const_add (θ b)
        exact h1.fun_sub h2
      have hsub := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub harg.cos
      convert hsub using 1
      simp
    · simp only [hab, ↓reduceIte]; exact hasDerivAt_const 0 0
  have hsum : HasDerivAt (fun t => kuramotoEnergy G (fun a => θ a + t * v a))
      ((1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n,
        if G.Adj a b then Real.sin (θ a - θ b) * (v a - v b) else 0) 0 := by
    unfold kuramotoEnergy
    exact (HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => hterm a b).const_mul (1 / 2 : ℝ)
  convert hsum using 1
  -- Symmetrize `(1/2) ∑_{a,b} A_{ab} sin(θ_a - θ_b) (v_a - v_b) = ∑_a v_a ∑_{b~a} sin(θ_a - θ_b)`
  have hswap : (∑ a : Fin n, ∑ b : Fin n, if G.Adj a b then Real.sin (θ a - θ b) * v b else 0) =
      -(∑ a : Fin n, ∑ b : Fin n, if G.Adj a b then Real.sin (θ a - θ b) * v a else 0) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : G.Adj a b
    · have hba : G.Adj b a := hab.symm
      simp only [hab, hba, ↓reduceIte]
      have hneg : θ b - θ a = -(θ a - θ b) := by ring
      rw [hneg, Real.sin_neg]; ring
    · have hba : ¬G.Adj b a := fun h => hab h.symm
      simp [hab, hba]
  have hsplit : (∑ a : Fin n, ∑ b : Fin n, if G.Adj a b then Real.sin (θ a - θ b) * (v a - v b) else 0) =
      (∑ a : Fin n, ∑ b : Fin n, if G.Adj a b then Real.sin (θ a - θ b) * v a else 0) -
      (∑ a : Fin n, ∑ b : Fin n, if G.Adj a b then Real.sin (θ a - θ b) * v b else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  rw [hsplit, hswap]
  simp only [dotProduct, kuramotoField, mul_neg, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum]
  have hr : ∀ a : Fin n, ∑ b : Fin n, v a * (if G.Adj a b then Real.sin (θ a - θ b) else 0) =
      ∑ b : Fin n, if G.Adj a b then Real.sin (θ a - θ b) * v a else 0 := fun a =>
    Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
  simp_rw [hr]
  ring

/-- Exact rigid-motion gradient identity: from `E_G(θ* + J x) - E_G(θ*) = 4 m_adj sin x₀ sin x₁ sin x₂`,
differentiating in `x_k` yields
`(Jᵀ *ᵥ kuramotoField G (θ* + J x)) = -(4 m_adj) • ![cos x₀ sin x₁ sin x₂, sin x₀ cos x₁ sin x₂, sin x₀ sin x₁ cos x₂]`. -/
lemma rigidMat_transpose_kuramotoField_rigid {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (g : Fin n → Fin 4) (m_adj : ℕ) (θ_star : Fin n → ℝ)
    (hprod : ∀ x : Fin 3 → ℝ,
      kuramotoEnergy G (fun a => θ_star a + rigidCentered g x a) - kuramotoEnergy G θ_star =
      4 * (m_adj : ℝ) * Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2))
    (x : Fin 3 → ℝ) :
    (rigidMat g)ᵀ *ᵥ kuramotoField G (fun a => θ_star a + rigidCentered g x a) =
      (-(4 * (m_adj : ℝ))) •
        ![Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2),
          Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2),
          Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2)] := by
  have hlin : ∀ (k : Fin 3) (t : ℝ) (a : Fin n),
      θ_star a + rigidCentered g x a + t * rigidCentered g (Pi.single k 1) a =
      θ_star a + rigidCentered g (x + t • Pi.single k 1) a := fun k t a => by
    rw [rigidCentered_eq_mulVec, rigidCentered_eq_mulVec, rigidCentered_eq_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  ext k
  let ek : Fin 3 → ℝ := Pi.single k 1
  have hd_lhs : HasDerivAt (fun t : ℝ => kuramotoEnergy G (fun a => θ_star a + rigidCentered g (x + t • ek) a) - kuramotoEnergy G θ_star)
      (-dotProduct (rigidCentered g ek) (kuramotoField G (fun a => θ_star a + rigidCentered g x a))) 0 := by
    have h1 := (kuramotoEnergy_directional_deriv G (fun a => θ_star a + rigidCentered g x a)
      (rigidCentered g ek)).sub_const (kuramotoEnergy G θ_star)
    have hfeq : (fun t : ℝ => kuramotoEnergy G (fun a => θ_star a + rigidCentered g (x + t • ek) a) - kuramotoEnergy G θ_star) =
        fun t : ℝ => kuramotoEnergy G (fun a => θ_star a + rigidCentered g x a + t * rigidCentered g ek a) - kuramotoEnergy G θ_star := by
      ext t; congr 2; ext a; exact (hlin k t a).symm
    rw [hfeq]; exact h1
  have hfun_eq : (fun t : ℝ => kuramotoEnergy G (fun a => θ_star a + rigidCentered g (x + t • ek) a) - kuramotoEnergy G θ_star) =
      fun t : ℝ => 4 * (m_adj : ℝ) * Real.sin ((x + t • ek) 0) *
        Real.sin ((x + t • ek) 1) * Real.sin ((x + t • ek) 2) := by
    ext t; exact hprod (x + t • ek)
  rw [hfun_eq] at hd_lhs
  have hdot_eq : ((rigidMat g)ᵀ *ᵥ kuramotoField G (fun a => θ_star a + rigidCentered g x a)) k =
      dotProduct (rigidCentered g ek) (kuramotoField G (fun a => θ_star a + rigidCentered g x a)) := by
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, rigidMat, ek]
  rw [hdot_eq]
  rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) k with rfl | rfl | rfl
  · have hd_rhs : HasDerivAt (fun t : ℝ => 4 * (m_adj : ℝ) * Real.sin ((x + t • ek) 0) *
        Real.sin ((x + t • ek) 1) * Real.sin ((x + t • ek) 2))
        (4 * (m_adj : ℝ) * Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2)) 0 := by
      have hf : (fun t : ℝ => 4 * (m_adj : ℝ) * Real.sin ((x + t • ek) 0) *
          Real.sin ((x + t • ek) 1) * Real.sin ((x + t • ek) 2)) =
          fun t : ℝ => (4 * (m_adj : ℝ) * Real.sin (x 1) * Real.sin (x 2)) * Real.sin (x 0 + t) := by
        ext t; simp [ek, Pi.add_apply, Pi.smul_apply]; ring
      rw [hf]
      have h1 := (((hasDerivAt_id' (0 : ℝ)).const_add (x 0)).sin).const_mul
        (4 * (m_adj : ℝ) * Real.sin (x 1) * Real.sin (x 2))
      convert h1 using 1; rw [add_zero, mul_one]; ring
    have heq := hd_lhs.unique hd_rhs
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]; linarith
  · have hd_rhs : HasDerivAt (fun t : ℝ => 4 * (m_adj : ℝ) * Real.sin ((x + t • ek) 0) *
        Real.sin ((x + t • ek) 1) * Real.sin ((x + t • ek) 2))
        (4 * (m_adj : ℝ) * Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2)) 0 := by
      have hf : (fun t : ℝ => 4 * (m_adj : ℝ) * Real.sin ((x + t • ek) 0) *
          Real.sin ((x + t • ek) 1) * Real.sin ((x + t • ek) 2)) =
          fun t : ℝ => (4 * (m_adj : ℝ) * Real.sin (x 0) * Real.sin (x 2)) * Real.sin (x 1 + t) := by
        ext t; simp [ek, Pi.add_apply, Pi.smul_apply]; ring
      rw [hf]
      have h1 := (((hasDerivAt_id' (0 : ℝ)).const_add (x 1)).sin).const_mul
        (4 * (m_adj : ℝ) * Real.sin (x 0) * Real.sin (x 2))
      convert h1 using 1; rw [add_zero, mul_one]; ring
    have heq := hd_lhs.unique hd_rhs
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
  · have hd_rhs : HasDerivAt (fun t : ℝ => 4 * (m_adj : ℝ) * Real.sin ((x + t • ek) 0) *
        Real.sin ((x + t • ek) 1) * Real.sin ((x + t • ek) 2))
        (4 * (m_adj : ℝ) * Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2)) 0 := by
      have hf : (fun t : ℝ => 4 * (m_adj : ℝ) * Real.sin ((x + t • ek) 0) *
          Real.sin ((x + t • ek) 1) * Real.sin ((x + t • ek) 2)) =
          fun t : ℝ => (4 * (m_adj : ℝ) * Real.sin (x 0) * Real.sin (x 1)) * Real.sin (x 2 + t) := by
        ext t; simp [ek, Pi.add_apply, Pi.smul_apply]
      rw [hf]
      have h1 := (((hasDerivAt_id' (0 : ℝ)).const_add (x 2)).sin).const_mul
        (4 * (m_adj : ℝ) * Real.sin (x 0) * Real.sin (x 1))
      convert h1 using 1; rw [add_zero, mul_one]
    have heq := hd_lhs.unique hd_rhs
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; linarith

/-- At any flat equilibrium (`H ≥ 0`), any vector `v` in the quadratic kernel (`vᵀ H v = 0`)
satisfies `H *ᵥ v = 0`. -/
lemma hessian_mulVec_eq_zero_of_flat_ker {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {θ_star : Fin n → ℝ} (hflat : IsFlatEquilibrium G θ_star)
    {v : Fin n → ℝ} (hker : kuramotoHessianQuad G θ_star v = 0) :
    kuramotoHessianMat G θ_star *ᵥ v = 0 := by
  let H := kuramotoHessianMat G θ_star
  have hsym : H.IsSymm := kuramotoHessianMat_isSymm G θ_star
  have hcomm : ∀ u w : Fin n → ℝ, dotProduct u (H *ᵥ w) = dotProduct w (H *ᵥ u) := fun u w => by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hab : H b a = H a b := by
      have := congr_fun (congr_fun hsym.eq a) b; simpa [Matrix.transpose_apply] using this
    rw [hab]; ring
  have hdot_zero : ∀ w : Fin n → ℝ, dotProduct w (H *ᵥ v) = 0 := fun w => by
    have hq : ∀ t : ℝ, 0 ≤ 2 * t * dotProduct w (H *ᵥ v) + t ^ 2 * dotProduct w (H *ᵥ w) := fun t => by
      have hnn := hflat.2 (v + t • w)
      rw [← kuramotoHessianMat_quad] at hnn
      have hv0 : dotProduct v (H *ᵥ v) = 0 := by rw [kuramotoHessianMat_quad]; exact hker
      have hexp : dotProduct (v + t • w) (H *ᵥ (v + t • w)) =
          dotProduct v (H *ᵥ v) + 2 * t * dotProduct w (H *ᵥ v) + t ^ 2 * dotProduct w (H *ᵥ w) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
          smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, hcomm v w]
        simp only [smul_eq_mul]; ring
      rw [hexp, hv0, zero_add] at hnn
      exact hnn
    by_contra hne
    let a := dotProduct w (H *ᵥ v)
    let b := dotProduct w (H *ᵥ w)
    have hb_nn : 0 ≤ b := by dsimp only [b]; rw [kuramotoHessianMat_quad]; exact hflat.2 w
    let t := -a / (b + 1)
    have h1 := hq t
    have hneg : 2 * t * a + t ^ 2 * b < 0 := by
      have hden : 0 < b + 1 := by linarith
      have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero hne
      have hrew : 2 * t * a + t ^ 2 * b = -(a ^ 2 * (b + 2)) / (b + 1) ^ 2 := by
        dsimp only [t]; field_simp [ne_of_gt hden]; ring
      rw [hrew]
      have hnum : 0 < a ^ 2 * (b + 2) := mul_pos ha2 (by linarith)
      have hden2 : 0 < (b + 1) ^ 2 := sq_pos_of_pos hden
      have hdiv := div_pos hnum hden2
      rw [neg_div]; linarith
    linarith
  ext a
  have h1 := hdot_zero (Pi.single a 1)
  rw [dotProduct, Finset.sum_eq_single a] at h1
  · simpa [H] using h1
  · intro b _ hba; simp [Pi.single_eq_of_ne hba]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- **O'Keeffe Appendix C (Lean 4 formalization):**
For ANY flat square-state equilibrium `θ_star` with partition `g`, adjacent edge count `m_adj > 0`,
exact rigid product-of-sines energy `hprod`, and ANY local center-manifold graph `h` that is
Lipschitz on `{ x | xᵀ W x < r₀² }` and quadratically tangent (`h(r • ω) = r² • h_quad r ω` with
bounded, Lipschitz `h_quad`), the exact reduced 3D center field `reducedCenterField` satisfies
`ProductCubicBlowUp W (reducedCenterField ...)`. -/
theorem reduced_center_field_blowUp {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (g : Fin n → Fin 4) (m_adj : ℕ) (hm_pos : 0 < m_adj) (θ_star : Fin n → ℝ)
    (hflat : IsFlatEquilibrium G θ_star)
    (hker : ∀ v : Fin n → ℝ, (∀ a b : Fin n, g a = g b → v a = v b) → kuramotoHessianQuad G θ_star v = 0)
    (hprod : ∀ x : Fin 3 → ℝ,
      kuramotoEnergy G (fun a => θ_star a + rigidCentered g x a) - kuramotoEnergy G θ_star =
      4 * (m_adj : ℝ) * Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2))
    (hW : IsSymmPosDef3 (squareEllipsoidMat g m_adj))
    {r₀ M_h L_hq : ℝ} (hr₀ : 0 < r₀) (hM_h : 0 ≤ M_h) (hL_hq : 0 ≤ L_hq)
    (h : (Fin 3 → ℝ) → (Fin n → ℝ))
    (hh_lip : ∃ L_h : ℝ≥0, LipschitzOnWith L_h h
      { x : Fin 3 → ℝ | dotProduct x (squareEllipsoidMat g m_adj *ᵥ x) < r₀ ^ 2 })
    (h_quad : ℝ → (Fin 3 → ℝ) → (Fin n → ℝ))
    (hh_quad_eq : ∀ {r : ℝ} {ω : Fin 3 → ℝ}, 0 ≤ r → r < r₀ →
      dotProduct ω (squareEllipsoidMat g m_adj *ᵥ ω) = 1 → h (r • ω) = (r ^ 2) • h_quad r ω)
    (hh_quad_bound : ∀ {r : ℝ} {ω : Fin 3 → ℝ}, 0 ≤ r → r < r₀ →
      dotProduct ω (squareEllipsoidMat g m_adj *ᵥ ω) = 1 → ‖h_quad r ω‖ ≤ M_h)
    (hh_quad_lip : ∀ {r₁ r₂ : ℝ} {ω₁ ω₂ : Fin 3 → ℝ},
      0 ≤ r₁ → r₁ < r₀ → 0 ≤ r₂ → r₂ < r₀ →
      dotProduct ω₁ (squareEllipsoidMat g m_adj *ᵥ ω₁) = 1 →
      dotProduct ω₂ (squareEllipsoidMat g m_adj *ᵥ ω₂) = 1 →
      ‖h_quad r₁ ω₁ - h_quad r₂ ω₂‖ ≤ L_hq * (|r₁ - r₂| + ‖ω₁ - ω₂‖)) :
    Nonempty { B : ProductCubicBlowUp (squareEllipsoidMat g m_adj)
      (reducedCenterField G g m_adj θ_star hW h) // B.r₀ = r₀ } := by
  let W := squareEllipsoidMat g m_adj
  let R := mkSPD3Root hW
  let c_m : ℝ := (4 * (m_adj : ℝ))⁻¹
  have hcm_pos : 0 < c_m := by dsimp only [c_m]; positivity
  -- Explicit cubic remainder `rem_raw r ω` in `Jᵀ`-coordinates (before multiplying by `c_m • R.S`):
  -- `rem_raw = remA + remB` where `remA` comes from `trigCubicRem` and `remB` from `sinPerturbRem`!
  let remA : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun r ω =>
    (-(4 * (m_adj : ℝ))) •
      ![trigCubicRem r (ω 0) (ω 1) (ω 2),
        trigCubicRem r (ω 1) (ω 0) (ω 2),
        trigCubicRem r (ω 2) (ω 0) (ω 1)]
  let remB : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun r ω k =>
    -(∑ a : Fin n, rigidMat g a k * ∑ b : Fin n,
      if G.Adj a b then
        sinPerturbRem (θ_star a - θ_star b) r
          (rigidCentered g ω a - rigidCentered g ω b)
          (h_quad r ω a - h_quad r ω b)
      else 0)
  let rem : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun r ω =>
    (c_m • R.S) *ᵥ (remA r ω + remB r ω)
  -- 1. Check `F_red` is Lipschitz on `{ x | xᵀ W x < r₀² }`!
  have hF_lip : ∃ L : ℝ≥0, LipschitzOnWith L (reducedCenterField G g m_adj θ_star hW h)
      { x : Fin 3 → ℝ | dotProduct x (W *ᵥ x) < r₀ ^ 2 } := by
    obtain ⟨L_h, hLh⟩ := hh_lip
    let MJ : ℝ := ∑ a : Fin n, ∑ k : Fin 3, |rigidMat g a k| + 1
    let MS : ℝ := c_m * (∑ i : Fin 3, ∑ j : Fin 3, |R.S i j| + 1)
    let L_tot : ℝ≥0 := Real.toNNReal (MS * MJ * (2 * (n : ℝ)) * (MJ + (L_h : ℝ)))
    refine ⟨L_tot, LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hL_eq : (L_tot : ℝ) = MS * MJ * (2 * (n : ℝ)) * (MJ + (L_h : ℝ)) :=
      Real.coe_toNNReal _ (by dsimp only [MS, MJ]; positivity)
    rw [hL_eq]
    let θ₁ := fun a => θ_star a + rigidCentered g x₁ a + h x₁ a
    let θ₂ := fun a => θ_star a + rigidCentered g x₂ a + h x₂ a
    have hθ_d : ‖θ₁ - θ₂‖ ≤ (MJ + (L_h : ℝ)) * ‖x₁ - x₂‖ := by
      have hJ_d : ‖rigidCentered g x₁ - rigidCentered g x₂‖ ≤ MJ * ‖x₁ - x₂‖ := by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by dsimp only [MJ]; positivity) (norm_nonneg _))]
        intro a
        rw [rigidCentered_eq_mulVec, rigidCentered_eq_mulVec, ← Matrix.mulVec_sub]
        simp only [Matrix.mulVec, dotProduct, Real.norm_eq_abs]
        calc |∑ k : Fin 3, rigidMat g a k * (x₁ - x₂) k|
            ≤ ∑ k : Fin 3, |rigidMat g a k| * |(x₁ - x₂) k| := by
              simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun k => rigidMat g a k * (x₁ - x₂) k) Finset.univ
          _ ≤ ∑ k : Fin 3, |rigidMat g a k| * ‖x₁ - x₂‖ := Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x₁ - x₂) k) (abs_nonneg _)
          _ = (∑ k : Fin 3, |rigidMat g a k|) * ‖x₁ - x₂‖ := (Finset.sum_mul _ _ _).symm
          _ ≤ MJ * ‖x₁ - x₂‖ := mul_le_mul_of_nonneg_right (by
              have hle := Finset.single_le_sum (f := fun a' => ∑ k : Fin 3, |rigidMat g a' k|)
                (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
              dsimp only [MJ]; linarith) (norm_nonneg _)
      have hh_d : ‖h x₁ - h x₂‖ ≤ (L_h : ℝ) * ‖x₁ - x₂‖ := by
        simpa [dist_eq_norm] using hLh.dist_le_mul x₁ hx₁ x₂ hx₂
      have hsub : θ₁ - θ₂ = (rigidCentered g x₁ - rigidCentered g x₂) + (h x₁ - h x₂) := by
        ext a; simp [θ₁, θ₂]; ring
      rw [hsub]
      calc ‖(rigidCentered g x₁ - rigidCentered g x₂) + (h x₁ - h x₂)‖
          ≤ ‖rigidCentered g x₁ - rigidCentered g x₂‖ + ‖h x₁ - h x₂‖ := norm_add_le _ _
        _ ≤ MJ * ‖x₁ - x₂‖ + (L_h : ℝ) * ‖x₁ - x₂‖ := add_le_add hJ_d hh_d
        _ = (MJ + (L_h : ℝ)) * ‖x₁ - x₂‖ := by ring
    have hKF_d : ‖kuramotoField G θ₁ - kuramotoField G θ₂‖ ≤ (2 * (n : ℝ)) * ‖θ₁ - θ₂‖ :=
      kuramotoField_sub_norm_le G θ₁ θ₂
    have hJT_d : ∀ v : Fin n → ℝ, ‖(rigidMat g)ᵀ *ᵥ v‖ ≤ MJ * ‖v‖ := fun v => by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by dsimp only [MJ]; positivity) (norm_nonneg _))]
      intro k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Real.norm_eq_abs]
      calc |∑ a : Fin n, rigidMat g a k * v a|
          ≤ ∑ a : Fin n, |rigidMat g a k| * |v a| := by
            simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun a => rigidMat g a k * v a) Finset.univ
        _ ≤ ∑ a : Fin n, |rigidMat g a k| * ‖v‖ := Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v a) (abs_nonneg _)
        _ = (∑ a : Fin n, |rigidMat g a k|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ MJ * ‖v‖ := mul_le_mul_of_nonneg_right (by
            have hle : ∑ a : Fin n, |rigidMat g a k| ≤ ∑ a : Fin n, ∑ k' : Fin 3, |rigidMat g a k'| :=
              Finset.sum_le_sum fun a _ => Finset.single_le_sum (f := fun k' => |rigidMat g a k'|)
                (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
            dsimp only [MJ]; linarith) (norm_nonneg _)
    have hS_d : ∀ u : Fin 3 → ℝ, ‖(c_m • R.S) *ᵥ u‖ ≤ MS * ‖u‖ := fun u => by
      rw [Matrix.smul_mulVec, norm_smul, Real.norm_eq_abs, abs_of_pos hcm_pos]
      have h1 := mulVec_norm_le_sum_abs R.S u
      dsimp only [MS]
      have hnn := norm_nonneg u
      nlinarith only [h1, hcm_pos, hnn]
    change ‖(c_m • R.S) *ᵥ ((rigidMat g)ᵀ *ᵥ kuramotoField G θ₁) -
        (c_m • R.S) *ᵥ ((rigidMat g)ᵀ *ᵥ kuramotoField G θ₂)‖ ≤ _
    rw [← Matrix.mulVec_sub, ← Matrix.mulVec_sub]
    calc ‖(c_m • R.S) *ᵥ ((rigidMat g)ᵀ *ᵥ (kuramotoField G θ₁ - kuramotoField G θ₂))‖
        ≤ MS * ‖(rigidMat g)ᵀ *ᵥ (kuramotoField G θ₁ - kuramotoField G θ₂)‖ := hS_d _
      _ ≤ MS * (MJ * ‖kuramotoField G θ₁ - kuramotoField G θ₂‖) :=
          mul_le_mul_of_nonneg_left (hJT_d _) (by dsimp only [MS]; positivity)
      _ ≤ MS * (MJ * ((2 * (n : ℝ)) * ‖θ₁ - θ₂‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKF_d (by dsimp only [MJ]; positivity))
            (by dsimp only [MS]; positivity)
      _ ≤ MS * (MJ * ((2 * (n : ℝ)) * ((MJ + (L_h : ℝ)) * ‖x₁ - x₂‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ_d
            (by positivity)) (by dsimp only [MJ]; positivity)) (by dsimp only [MS]; positivity)
      _ = MS * MJ * (2 * (n : ℝ)) * (MJ + (L_h : ℝ)) * ‖x₁ - x₂‖ := by ring
  -- 2. Check exact expansion `F_red (r • ω) = r² • (-R.S *ᵥ gradProdCubic ω + r • rem r ω)`!
  have hF_eq : ∀ {r : ℝ} {ω : Fin 3 → ℝ}, 0 ≤ r → r < r₀ → dotProduct ω (W *ᵥ ω) = 1 →
      reducedCenterField G g m_adj θ_star hW h (r • ω) =
        (r ^ 2) • (-R.S *ᵥ gradProdCubic ω + r • rem r ω) := by
    intro r ω hr0 hrr0 hω
    -- First show `Jᵀ *ᵥ H(θ*) *ᵥ h(r ω) = 0` via `hessian_mulVec_eq_zero_of_flat_ker`!
    have hJTH : ∀ z : Fin n → ℝ, (rigidMat g)ᵀ *ᵥ (kuramotoHessianMat G θ_star *ᵥ z) = 0 := fun z => by
      ext k
      have hcol_ker : kuramotoHessianQuad G θ_star (rigidCentered g (Pi.single k 1)) = 0 := by
        refine hker _ fun a b hgab => ?_
        simp only [rigidCentered, rigidShift, hgab]
      have hHv0 := hessian_mulVec_eq_zero_of_flat_ker G hflat hcol_ker
      have hdot : ((rigidMat g)ᵀ *ᵥ (kuramotoHessianMat G θ_star *ᵥ z)) k =
          dotProduct (rigidCentered g (Pi.single k 1)) (kuramotoHessianMat G θ_star *ᵥ z) := by
        simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, rigidMat]
      rw [hdot]
      have hsym := kuramotoHessianMat_isSymm G θ_star
      have hcomm : dotProduct (rigidCentered g (Pi.single k 1)) (kuramotoHessianMat G θ_star *ᵥ z) =
          dotProduct z (kuramotoHessianMat G θ_star *ᵥ rigidCentered g (Pi.single k 1)) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have hab : kuramotoHessianMat G θ_star b a = kuramotoHessianMat G θ_star a b := by
          have := congr_fun (congr_fun hsym.eq a) b; simpa [Matrix.transpose_apply] using this
        rw [hab]; ring
      rw [hcomm, hHv0, dotProduct_zero, Pi.zero_apply]
    -- Split `Jᵀ *ᵥ F(θ* + J(r ω) + h(r ω)) = Jᵀ *ᵥ F(θ* + J(r ω)) + Jᵀ *ᵥ (F(θ* + J(r ω) + h(r ω)) - F(θ* + J(r ω)) + H(θ*) *ᵥ h(r ω))`
    have hTermA : (rigidMat g)ᵀ *ᵥ kuramotoField G (fun a => θ_star a + rigidCentered g (r • ω) a) =
        (-(4 * (m_adj : ℝ)) * r ^ 2) • gradProdCubic ω + (r ^ 3) • remA r ω := by
      rw [rigidMat_transpose_kuramotoField_rigid G g m_adj θ_star hprod (r • ω)]
      ext k
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, remA, gradProdCubic]
      rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) k with rfl | rfl | rfl
      · simp only [Matrix.cons_val_zero]; linear_combination -(4 * (m_adj : ℝ)) * trigCubicRem_eq r (ω 0) (ω 1) (ω 2)
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        have h := trigCubicRem_eq r (ω 1) (ω 0) (ω 2)
        linear_combination -(4 * (m_adj : ℝ)) * h
      · simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        have h := trigCubicRem_eq r (ω 2) (ω 0) (ω 1)
        linear_combination -(4 * (m_adj : ℝ)) * h
    have hTermB : (rigidMat g)ᵀ *ᵥ
        (kuramotoField G (fun a => θ_star a + rigidCentered g (r • ω) a + h (r • ω) a) -
          kuramotoField G (fun a => θ_star a + rigidCentered g (r • ω) a)) = (r ^ 3) • remB r ω := by
      have hadd0 := hJTH (h (r • ω))
      have hrew : (rigidMat g)ᵀ *ᵥ
          (kuramotoField G (fun a => θ_star a + rigidCentered g (r • ω) a + h (r • ω) a) -
            kuramotoField G (fun a => θ_star a + rigidCentered g (r • ω) a)) =
          (rigidMat g)ᵀ *ᵥ
            (kuramotoField G (fun a => θ_star a + rigidCentered g (r • ω) a + h (r • ω) a) -
              kuramotoField G (fun a => θ_star a + rigidCentered g (r • ω) a) +
              kuramotoHessianMat G θ_star *ᵥ h (r • ω)) := by
        rw [Matrix.mulVec_add, hadd0, add_zero]
      rw [hrew]
      ext k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, kuramotoField, remB]
      rw [mul_neg, Finset.mul_sum]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hH_a : (∑ x : Fin n, kuramotoHessianMat G θ_star a x * h (r • ω) x) =
          ∑ b : Fin n, if G.Adj a b then Real.cos (θ_star a - θ_star b) * (h (r • ω) a - h (r • ω) b) else 0 := by
        simpa [Matrix.mulVec, dotProduct] using kuramotoHessianMat_mulVec G θ_star (h (r • ω)) a
      rw [hH_a]
      have hinner : (-(∑ b : Fin n, if G.Adj a b then Real.sin (θ_star a + rigidCentered g (r • ω) a + h (r • ω) a -
            (θ_star b + rigidCentered g (r • ω) b + h (r • ω) b)) else 0) -
          -(∑ b : Fin n, if G.Adj a b then Real.sin (θ_star a + rigidCentered g (r • ω) a -
            (θ_star b + rigidCentered g (r • ω) b)) else 0) +
          ∑ b : Fin n, if G.Adj a b then Real.cos (θ_star a - θ_star b) * (h (r • ω) a - h (r • ω) b) else 0) =
          -(r ^ 3 * ∑ b : Fin n, if G.Adj a b then
            sinPerturbRem (θ_star a - θ_star b) r (rigidCentered g ω a - rigidCentered g ω b)
              (h_quad r ω a - h_quad r ω b) else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, sub_neg_eq_add, ← Finset.sum_neg_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hab : G.Adj a b
        · simp only [hab, ↓reduceIte]
          have hJ_s : rigidCentered g (r • ω) a - rigidCentered g (r • ω) b =
              r * (rigidCentered g ω a - rigidCentered g ω b) := by
            rw [rigidCentered_eq_mulVec, rigidCentered_eq_mulVec, Matrix.mulVec_smul]
            simp only [Pi.smul_apply, smul_eq_mul]; ring
          have hh_s : h (r • ω) a - h (r • ω) b = r ^ 2 * (h_quad r ω a - h_quad r ω b) := by
            rw [hh_quad_eq hr0 hrr0 hω]; simp only [Pi.smul_apply, smul_eq_mul]; ring
          have harg1 : θ_star a + rigidCentered g (r • ω) a + h (r • ω) a -
              (θ_star b + rigidCentered g (r • ω) b + h (r • ω) b) =
              (θ_star a - θ_star b) + r * (rigidCentered g ω a - rigidCentered g ω b) +
              r ^ 2 * (h_quad r ω a - h_quad r ω b) := by linarith
          have harg2 : θ_star a + rigidCentered g (r • ω) a - (θ_star b + rigidCentered g (r • ω) b) =
              (θ_star a - θ_star b) + r * (rigidCentered g ω a - rigidCentered g ω b) := by linarith
          rw [harg1, harg2, hh_s]
          linear_combination -sinPerturbRem_eq (θ_star a - θ_star b) r
            (rigidCentered g ω a - rigidCentered g ω b) (h_quad r ω a - h_quad r ω b)
        · simp [hab]
      rw [hinner]; ring
    -- Combine Term A + Term B and multiply by `c_m • R.S`!
    unfold reducedCenterField
    have hsplit_F : kuramotoField G (fun a => θ_star a + rigidCentered g (r • ω) a + h (r • ω) a) =
        kuramotoField G (fun a => θ_star a + rigidCentered g (r • ω) a) +
        (kuramotoField G (fun a => θ_star a + rigidCentered g (r • ω) a + h (r • ω) a) -
          kuramotoField G (fun a => θ_star a + rigidCentered g (r • ω) a)) := by
      ext a; simp
    rw [hsplit_F, Matrix.mulVec_add, hTermA, hTermB]
    have hcm_mul : c_m * -(4 * (m_adj : ℝ)) = -1 := by
      dsimp only [c_m]; field_simp [show (4 * (m_adj : ℝ)) ≠ 0 by positivity]
    have hsmul_r : r ^ 3 = r ^ 2 * r := by ring
    change (c_m • R.S) *ᵥ ((-(4 * (m_adj : ℝ)) * r ^ 2) • gradProdCubic ω +
        (r ^ 3) • remA r ω + (r ^ 3) • remB r ω) = _
    rw [add_assoc, ← smul_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.smul_mulVec, smul_smul, show -(4 * (m_adj : ℝ)) * r ^ 2 * c_m = -(r ^ 2) by
        calc -(4 * (m_adj : ℝ)) * r ^ 2 * c_m = r ^ 2 * (c_m * -(4 * (m_adj : ℝ))) := by ring
          _ = -(r ^ 2) := by rw [hcm_mul]; ring]
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.neg_mulVec, Pi.neg_apply, smul_eq_mul, rem]
    ring
  -- 3. Bound and Lipschitz constants for `rem r ω` on `[0, r₀) × E_W`!
  let Mω : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, |R.Binv i j| + 1
  have hMω_pos : 0 < Mω := by dsimp only [Mω]; positivity
  have hω_norm : ∀ {ω : Fin 3 → ℝ}, dotProduct ω (W *ᵥ ω) = 1 → ‖ω‖ ≤ Mω := fun {ω} hω => by
    let u := R.B *ᵥ ω
    have hu1 : dotProduct u u = 1 := by dsimp only [u]; rw [R.dot_B]; exact hω
    have hu_n : ‖u‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
      have hle : (u i) ^ 2 ≤ ∑ j : Fin 3, (u j) ^ 2 :=
        Finset.single_le_sum (f := fun j => (u j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hsum : ∑ j : Fin 3, (u j) ^ 2 = 1 := by simpa [dotProduct, sq] using hu1
      linarith
    have hω_eq : ω = R.Binv *ᵥ u := by dsimp only [u]; rw [Matrix.mulVec_mulVec, R.hBinv_B, Matrix.one_mulVec]
    rw [hω_eq]
    have h1 := mulVec_norm_le_sum_abs R.Binv u
    dsimp only [Mω]
    nlinarith only [h1, hu_n, norm_nonneg u, Finset.sum_nonneg (s := Finset.univ)
      (f := fun i : Fin 3 => ∑ j : Fin 3, |R.Binv i j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  let MJ : ℝ := ∑ a : Fin n, ∑ k : Fin 3, |rigidMat g a k| + 1
  have hMJ_pos : 0 < MJ := by dsimp only [MJ]; positivity
  let MS : ℝ := c_m * (∑ i : Fin 3, ∑ j : Fin 3, |R.S i j| + 1)
  have hMS_pos : 0 < MS := by dsimp only [MS]; positivity
  have hS_norm : ∀ v : Fin 3 → ℝ, ‖(c_m • R.S) *ᵥ v‖ ≤ MS * ‖v‖ := fun v => by
    rw [Matrix.smul_mulVec, norm_smul, Real.norm_eq_abs, abs_of_pos hcm_pos]
    have h1 := mulVec_norm_le_sum_abs R.S v
    dsimp only [MS]; nlinarith only [h1, hcm_pos, norm_nonneg v]
  have hJ_coord_le : ∀ (ω : Fin 3 → ℝ) (a : Fin n), |rigidCentered g ω a| ≤ MJ * ‖ω‖ := fun ω a => by
    rw [rigidCentered_eq_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    calc |∑ k : Fin 3, rigidMat g a k * ω k|
        ≤ ∑ k : Fin 3, |rigidMat g a k| * |ω k| := by
          simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun k => rigidMat g a k * ω k) Finset.univ
      _ ≤ ∑ k : Fin 3, |rigidMat g a k| * ‖ω‖ := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ω k) (abs_nonneg _)
      _ = (∑ k : Fin 3, |rigidMat g a k|) * ‖ω‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ MJ * ‖ω‖ := mul_le_mul_of_nonneg_right (by
          have hle := Finset.single_le_sum (f := fun a' => ∑ k : Fin 3, |rigidMat g a' k|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
          dsimp only [MJ]; linarith) (norm_nonneg _)
  let MA : ℝ := 2 * MJ * Mω
  let MB : ℝ := 2 * M_h
  have hMA_nn : 0 ≤ MA := by dsimp only [MA]; positivity
  have hMB_nn : 0 ≤ MB := by dsimp only [MB]; positivity
  let M_remA : ℝ := 4 * (m_adj : ℝ) * (3 * Mω ^ 3)
  let M_remB : ℝ := MJ * (n : ℝ) * (2 * MB * (MA + r₀ * MB))
  let M_rem : ℝ := MS * (M_remA + M_remB)
  have hM_rem : 0 ≤ M_rem := by dsimp only [M_rem, M_remA, M_remB]; positivity
  have hrem_bound : ∀ {r : ℝ} {ω : Fin 3 → ℝ}, 0 ≤ r → r < r₀ → dotProduct ω (W *ᵥ ω) = 1 →
      ‖rem r ω‖ ≤ M_rem := fun {r ω} hr0 hrr0 hω => by
    have hωb := hω_norm hω
    have hωi : ∀ i : Fin 3, |ω i| ≤ Mω := fun i =>
      le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ω i) hωb
    have hA_n : ‖remA r ω‖ ≤ M_remA := by
      rw [pi_norm_le_iff_of_nonneg (by dsimp only [M_remA]; positivity)]
      intro k
      simp only [remA, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos (show (0 : ℝ) < 4 * (m_adj : ℝ) by positivity)]
      rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) k with rfl | rfl | rfl
      · simp only [Matrix.cons_val_zero]
        exact mul_le_mul_of_nonneg_left (trigCubicRem_bound (le_of_lt hMω_pos) (hωi 0) (hωi 1) (hωi 2)) (by positivity)
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        exact mul_le_mul_of_nonneg_left (trigCubicRem_bound (le_of_lt hMω_pos) (hωi 1) (hωi 0) (hωi 2)) (by positivity)
      · simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        exact mul_le_mul_of_nonneg_left (trigCubicRem_bound (le_of_lt hMω_pos) (hωi 2) (hωi 0) (hωi 1)) (by positivity)
    have hB_n : ‖remB r ω‖ ≤ M_remB := by
      rw [pi_norm_le_iff_of_nonneg (by dsimp only [M_remB]; positivity)]
      intro k
      simp only [remB, norm_neg, Real.norm_eq_abs]
      have hhq := hh_quad_bound hr0 hrr0 hω
      have hinner : ∀ a : Fin n,
          |∑ b : Fin n, if G.Adj a b then
            sinPerturbRem (θ_star a - θ_star b) r (rigidCentered g ω a - rigidCentered g ω b)
              (h_quad r ω a - h_quad r ω b) else 0| ≤ (n : ℝ) * (2 * MB * (MA + r₀ * MB)) := fun a => by
        calc _ ≤ ∑ b : Fin n, |if G.Adj a b then
              sinPerturbRem (θ_star a - θ_star b) r (rigidCentered g ω a - rigidCentered g ω b)
                (h_quad r ω a - h_quad r ω b) else 0| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _b : Fin n, 2 * MB * (MA + r₀ * MB) := by
              refine Finset.sum_le_sum fun b _ => ?_
              split_ifs
              · refine sinPerturbRem_bound (le_of_lt hr₀) hMA_nn hMB_nn
                  (by rw [abs_of_nonneg hr0]; exact le_of_lt hrr0) ?_ ?_
                · have ha := hJ_coord_le ω a; have hb := hJ_coord_le ω b
                  have htri := abs_sub (rigidCentered g ω a) (rigidCentered g ω b)
                  dsimp only [MA]; nlinarith only [htri, ha, hb, hωb, hMJ_pos]
                · have ha : |h_quad r ω a| ≤ M_h := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (h_quad r ω) a) hhq
                  have hb : |h_quad r ω b| ≤ M_h := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (h_quad r ω) b) hhq
                  have htri := abs_sub (h_quad r ω a) (h_quad r ω b)
                  dsimp only [MB]; linarith
              · rw [abs_zero]; positivity
          _ = (n : ℝ) * (2 * MB * (MA + r₀ * MB)) := by simp
      calc |∑ a : Fin n, rigidMat g a k * ∑ b : Fin n, if G.Adj a b then
              sinPerturbRem (θ_star a - θ_star b) r (rigidCentered g ω a - rigidCentered g ω b)
                (h_quad r ω a - h_quad r ω b) else 0|
          ≤ ∑ a : Fin n, |rigidMat g a k * ∑ b : Fin n, if G.Adj a b then
              sinPerturbRem (θ_star a - θ_star b) r (rigidCentered g ω a - rigidCentered g ω b)
                (h_quad r ω a - h_quad r ω b) else 0| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ a : Fin n, |rigidMat g a k| * |∑ b : Fin n, if G.Adj a b then
              sinPerturbRem (θ_star a - θ_star b) r (rigidCentered g ω a - rigidCentered g ω b)
                (h_quad r ω a - h_quad r ω b) else 0| := Finset.sum_congr rfl fun a _ => abs_mul _ _
        _ ≤ ∑ a : Fin n, |rigidMat g a k| * ((n : ℝ) * (2 * MB * (MA + r₀ * MB))) :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hinner a) (abs_nonneg _)
        _ = (∑ a : Fin n, |rigidMat g a k|) * ((n : ℝ) * (2 * MB * (MA + r₀ * MB))) := (Finset.sum_mul _ _ _).symm
        _ ≤ MJ * ((n : ℝ) * (2 * MB * (MA + r₀ * MB))) := mul_le_mul_of_nonneg_right (by
            have hle : ∑ a : Fin n, |rigidMat g a k| ≤ ∑ a : Fin n, ∑ k' : Fin 3, |rigidMat g a k'| :=
              Finset.sum_le_sum fun a _ => Finset.single_le_sum (f := fun k' => |rigidMat g a k'|)
                (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
            dsimp only [MJ]; linarith) (by positivity)
        _ = M_remB := by dsimp only [M_remB]; ring
    dsimp only [rem]
    calc ‖(c_m • R.S) *ᵥ (remA r ω + remB r ω)‖
        ≤ MS * ‖remA r ω + remB r ω‖ := hS_norm _
      _ ≤ MS * (‖remA r ω‖ + ‖remB r ω‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (le_of_lt hMS_pos)
      _ ≤ MS * (M_remA + M_remB) := mul_le_mul_of_nonneg_left (add_le_add hA_n hB_n) (le_of_lt hMS_pos)
  -- Lipschitz bound on `rem r ω`:
  let LA_c : ℝ := 4 * (m_adj : ℝ) * (9 * Mω ^ 2 + 6 * Mω ^ 3 * (r₀ + Mω)) * 4
  let KB_c : ℝ := MA + r₀ * MB
  let LB_c : ℝ := MJ * (n : ℝ) *
    (2 * KB_c + 2 * MB * (1 + r₀ + MB) + 2 * MB * KB_c * (KB_c + r₀ * (1 + r₀ + MB))) *
    (1 + 2 * MJ + 2 * L_hq)
  let L_rem : ℝ := MS * (LA_c + LB_c)
  have hL_rem : 0 ≤ L_rem := by dsimp only [L_rem, LA_c, LB_c, KB_c]; positivity
  have hrem_lip : ∀ {r₁ r₂ : ℝ} {ω₁ ω₂ : Fin 3 → ℝ},
      0 ≤ r₁ → r₁ < r₀ → 0 ≤ r₂ → r₂ < r₀ →
      dotProduct ω₁ (W *ᵥ ω₁) = 1 → dotProduct ω₂ (W *ᵥ ω₂) = 1 →
      ‖rem r₁ ω₁ - rem r₂ ω₂‖ ≤ L_rem * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
    intro r₁ r₂ ω₁ ω₂ hr10 hr1r hr20 hr2r hω₁ hω₂
    have hω1b := hω_norm hω₁
    have hω2b := hω_norm hω₂
    have hω1i : ∀ i : Fin 3, |ω₁ i| ≤ Mω := fun i =>
      le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ω₁ i) hω1b
    have hω2i : ∀ i : Fin 3, |ω₂ i| ≤ Mω := fun i =>
      le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ω₂ i) hω2b
    have hω_di : ∀ i : Fin 3, |ω₁ i - ω₂ i| ≤ ‖ω₁ - ω₂‖ := fun i => by
      simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (ω₁ - ω₂) i
    have hr1_abs : |r₁| ≤ r₀ := by rw [abs_of_nonneg hr10]; exact le_of_lt hr1r
    have hr2_abs : |r₂| ≤ r₀ := by rw [abs_of_nonneg hr20]; exact le_of_lt hr2r
    have hA_lip : ‖remA r₁ ω₁ - remA r₂ ω₂‖ ≤ LA_c * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by dsimp only [LA_c]; positivity) (add_nonneg (abs_nonneg _) (norm_nonneg _)))]
      intro k
      simp only [remA, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, ← mul_sub,
        abs_mul, abs_neg, abs_of_pos (show (0 : ℝ) < 4 * (m_adj : ℝ) by positivity)]
      have hsum_le : ∀ i₁ i₂ i₃ : Fin 3,
          |r₁ - r₂| + |ω₁ i₁ - ω₂ i₁| + |ω₁ i₂ - ω₂ i₂| + |ω₁ i₃ - ω₂ i₃| ≤
            4 * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := fun i₁ i₂ i₃ => by
        linarith [hω_di i₁, hω_di i₂, hω_di i₃, abs_nonneg (r₁ - r₂), norm_nonneg (ω₁ - ω₂)]
      rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) k with rfl | rfl | rfl
      · simp only [Matrix.cons_val_zero]
        have h1 := trigCubicRem_lip (le_of_lt hr₀) (le_of_lt hMω_pos) hr1_abs hr2_abs
          (hω1i 0) (hω2i 0) (hω1i 1) (hω2i 1) (hω1i 2) (hω2i 2)
        have h2 := hsum_le 0 1 2
        have hc_nn : 0 ≤ 9 * Mω ^ 2 + 6 * Mω ^ 3 * (r₀ + Mω) := by positivity
        have h12 := le_trans h1 (mul_le_mul_of_nonneg_left h2 hc_nn)
        calc 4 * (m_adj : ℝ) * |trigCubicRem r₁ (ω₁ 0) (ω₁ 1) (ω₁ 2) - trigCubicRem r₂ (ω₂ 0) (ω₂ 1) (ω₂ 2)|
            ≤ 4 * (m_adj : ℝ) * ((9 * Mω ^ 2 + 6 * Mω ^ 3 * (r₀ + Mω)) * (4 * (|r₁ - r₂| + ‖ω₁ - ω₂‖))) :=
              mul_le_mul_of_nonneg_left h12 (by positivity)
          _ = LA_c * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by dsimp only [LA_c]; ring
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        have h1 := trigCubicRem_lip (le_of_lt hr₀) (le_of_lt hMω_pos) hr1_abs hr2_abs
          (hω1i 1) (hω2i 1) (hω1i 0) (hω2i 0) (hω1i 2) (hω2i 2)
        have h2 := hsum_le 1 0 2
        have hc_nn : 0 ≤ 9 * Mω ^ 2 + 6 * Mω ^ 3 * (r₀ + Mω) := by positivity
        have h12 := le_trans h1 (mul_le_mul_of_nonneg_left h2 hc_nn)
        calc 4 * (m_adj : ℝ) * |trigCubicRem r₁ (ω₁ 1) (ω₁ 0) (ω₁ 2) - trigCubicRem r₂ (ω₂ 1) (ω₂ 0) (ω₂ 2)|
            ≤ 4 * (m_adj : ℝ) * ((9 * Mω ^ 2 + 6 * Mω ^ 3 * (r₀ + Mω)) * (4 * (|r₁ - r₂| + ‖ω₁ - ω₂‖))) :=
              mul_le_mul_of_nonneg_left h12 (by positivity)
          _ = LA_c * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by dsimp only [LA_c]; ring
      · simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        have h1 := trigCubicRem_lip (le_of_lt hr₀) (le_of_lt hMω_pos) hr1_abs hr2_abs
          (hω1i 2) (hω2i 2) (hω1i 0) (hω2i 0) (hω1i 1) (hω2i 1)
        have h2 := hsum_le 2 0 1
        have hc_nn : 0 ≤ 9 * Mω ^ 2 + 6 * Mω ^ 3 * (r₀ + Mω) := by positivity
        have h12 := le_trans h1 (mul_le_mul_of_nonneg_left h2 hc_nn)
        calc 4 * (m_adj : ℝ) * |trigCubicRem r₁ (ω₁ 2) (ω₁ 0) (ω₁ 1) - trigCubicRem r₂ (ω₂ 2) (ω₂ 0) (ω₂ 1)|
            ≤ 4 * (m_adj : ℝ) * ((9 * Mω ^ 2 + 6 * Mω ^ 3 * (r₀ + Mω)) * (4 * (|r₁ - r₂| + ‖ω₁ - ω₂‖))) :=
              mul_le_mul_of_nonneg_left h12 (by positivity)
          _ = LA_c * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by dsimp only [LA_c]; ring
    have hB_lip : ‖remB r₁ ω₁ - remB r₂ ω₂‖ ≤ LB_c * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by dsimp only [LB_c, KB_c]; positivity) (add_nonneg (abs_nonneg _) (norm_nonneg _)))]
      intro k
      have hhq1 := hh_quad_bound hr10 hr1r hω₁
      have hhq2 := hh_quad_bound hr20 hr2r hω₂
      have hhq_d := hh_quad_lip hr10 hr1r hr20 hr2r hω₁ hω₂
      let C_s := 2 * KB_c + 2 * MB * (1 + r₀ + MB) + 2 * MB * KB_c * (KB_c + r₀ * (1 + r₀ + MB))
      have hCs_nn : 0 ≤ C_s := by dsimp only [C_s, KB_c]; positivity
      have hsub_k : (remB r₁ ω₁ - remB r₂ ω₂) k =
          -(∑ a : Fin n, rigidMat g a k * ∑ b : Fin n,
            if G.Adj a b then
              sinPerturbRem (θ_star a - θ_star b) r₁ (rigidCentered g ω₁ a - rigidCentered g ω₁ b)
                (h_quad r₁ ω₁ a - h_quad r₁ ω₁ b) -
              sinPerturbRem (θ_star a - θ_star b) r₂ (rigidCentered g ω₂ a - rigidCentered g ω₂ b)
                (h_quad r₂ ω₂ a - h_quad r₂ ω₂ b)
            else 0) := by
        simp only [Pi.sub_apply, remB]
        rw [← neg_sub', ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
      rw [hsub_k, norm_neg, Real.norm_eq_abs]
      have hinner : ∀ a : Fin n,
          |∑ b : Fin n, if G.Adj a b then
            sinPerturbRem (θ_star a - θ_star b) r₁ (rigidCentered g ω₁ a - rigidCentered g ω₁ b)
              (h_quad r₁ ω₁ a - h_quad r₁ ω₁ b) -
            sinPerturbRem (θ_star a - θ_star b) r₂ (rigidCentered g ω₂ a - rigidCentered g ω₂ b)
              (h_quad r₂ ω₂ a - h_quad r₂ ω₂ b) else 0| ≤
            (n : ℝ) * (C_s * ((1 + 2 * MJ + 2 * L_hq) * (|r₁ - r₂| + ‖ω₁ - ω₂‖))) := fun a => by
        calc _ ≤ ∑ b : Fin n, |if G.Adj a b then
              sinPerturbRem (θ_star a - θ_star b) r₁ (rigidCentered g ω₁ a - rigidCentered g ω₁ b)
                (h_quad r₁ ω₁ a - h_quad r₁ ω₁ b) -
              sinPerturbRem (θ_star a - θ_star b) r₂ (rigidCentered g ω₂ a - rigidCentered g ω₂ b)
                (h_quad r₂ ω₂ a - h_quad r₂ ω₂ b) else 0| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _b : Fin n, C_s * ((1 + 2 * MJ + 2 * L_hq) * (|r₁ - r₂| + ‖ω₁ - ω₂‖)) := by
              refine Finset.sum_le_sum fun b _ => ?_
              split_ifs
              · have hA1 : |rigidCentered g ω₁ a - rigidCentered g ω₁ b| ≤ MA := by
                  have t := abs_sub (rigidCentered g ω₁ a) (rigidCentered g ω₁ b)
                  dsimp only [MA]; nlinarith only [t, hJ_coord_le ω₁ a, hJ_coord_le ω₁ b, hω1b, hMJ_pos]
                have hA2 : |rigidCentered g ω₂ a - rigidCentered g ω₂ b| ≤ MA := by
                  have t := abs_sub (rigidCentered g ω₂ a) (rigidCentered g ω₂ b)
                  dsimp only [MA]; nlinarith only [t, hJ_coord_le ω₂ a, hJ_coord_le ω₂ b, hω2b, hMJ_pos]
                have hB1 : |h_quad r₁ ω₁ a - h_quad r₁ ω₁ b| ≤ MB := by
                  have ha : |h_quad r₁ ω₁ a| ≤ M_h := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (h_quad r₁ ω₁) a) hhq1
                  have hb : |h_quad r₁ ω₁ b| ≤ M_h := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (h_quad r₁ ω₁) b) hhq1
                  dsimp only [MB]; linarith [abs_sub (h_quad r₁ ω₁ a) (h_quad r₁ ω₁ b)]
                have hB2 : |h_quad r₂ ω₂ a - h_quad r₂ ω₂ b| ≤ MB := by
                  have ha : |h_quad r₂ ω₂ a| ≤ M_h := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (h_quad r₂ ω₂) a) hhq2
                  have hb : |h_quad r₂ ω₂ b| ≤ M_h := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (h_quad r₂ ω₂) b) hhq2
                  dsimp only [MB]; linarith [abs_sub (h_quad r₂ ω₂ a) (h_quad r₂ ω₂ b)]
                have h1 := sinPerturbRem_lip (Δθ := θ_star a - θ_star b) (le_of_lt hr₀) hMA_nn hMB_nn
                  hr1_abs hr2_abs hA1 hA2 hB1 hB2
                have hAd : |(rigidCentered g ω₁ a - rigidCentered g ω₁ b) - (rigidCentered g ω₂ a - rigidCentered g ω₂ b)| ≤
                    2 * MJ * ‖ω₁ - ω₂‖ := by
                  have hrew : (rigidCentered g ω₁ a - rigidCentered g ω₁ b) - (rigidCentered g ω₂ a - rigidCentered g ω₂ b) =
                      rigidCentered g (ω₁ - ω₂) a - rigidCentered g (ω₁ - ω₂) b := by
                    rw [rigidCentered_eq_mulVec, rigidCentered_eq_mulVec, rigidCentered_eq_mulVec, Matrix.mulVec_sub]
                    simp only [Pi.sub_apply]; ring
                  rw [hrew]
                  linarith [abs_sub (rigidCentered g (ω₁ - ω₂) a) (rigidCentered g (ω₁ - ω₂) b),
                    hJ_coord_le (ω₁ - ω₂) a, hJ_coord_le (ω₁ - ω₂) b]
                have hBd : |(h_quad r₁ ω₁ a - h_quad r₁ ω₁ b) - (h_quad r₂ ω₂ a - h_quad r₂ ω₂ b)| ≤
                    2 * L_hq * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
                  have hrew : (h_quad r₁ ω₁ a - h_quad r₁ ω₁ b) - (h_quad r₂ ω₂ a - h_quad r₂ ω₂ b) =
                      (h_quad r₁ ω₁ - h_quad r₂ ω₂) a - (h_quad r₁ ω₁ - h_quad r₂ ω₂) b := by simp; ring
                  rw [hrew]
                  have ha : |(h_quad r₁ ω₁ - h_quad r₂ ω₂) a| ≤ ‖h_quad r₁ ω₁ - h_quad r₂ ω₂‖ := by
                    simpa [Real.norm_eq_abs] using norm_le_pi_norm (h_quad r₁ ω₁ - h_quad r₂ ω₂) a
                  have hb : |(h_quad r₁ ω₁ - h_quad r₂ ω₂) b| ≤ ‖h_quad r₁ ω₁ - h_quad r₂ ω₂‖ := by
                    simpa [Real.norm_eq_abs] using norm_le_pi_norm (h_quad r₁ ω₁ - h_quad r₂ ω₂) b
                  linarith [abs_sub ((h_quad r₁ ω₁ - h_quad r₂ ω₂) a) ((h_quad r₁ ω₁ - h_quad r₂ ω₂) b), hhq_d]
                have hsum_d : |r₁ - r₂| +
                    |(rigidCentered g ω₁ a - rigidCentered g ω₁ b) - (rigidCentered g ω₂ a - rigidCentered g ω₂ b)| +
                    |(h_quad r₁ ω₁ a - h_quad r₁ ω₁ b) - (h_quad r₂ ω₂ a - h_quad r₂ ω₂ b)| ≤
                    (1 + 2 * MJ + 2 * L_hq) * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
                  nlinarith only [hAd, hBd, abs_nonneg (r₁ - r₂), norm_nonneg (ω₁ - ω₂), hMJ_pos, hL_hq]
                exact le_trans h1 (mul_le_mul_of_nonneg_left hsum_d hCs_nn)
              · rw [abs_zero]
                exact mul_nonneg hCs_nn (mul_nonneg (by positivity) (add_nonneg (abs_nonneg _) (norm_nonneg _)))
          _ = (n : ℝ) * (C_s * ((1 + 2 * MJ + 2 * L_hq) * (|r₁ - r₂| + ‖ω₁ - ω₂‖))) := by simp
      calc |∑ a : Fin n, rigidMat g a k * ∑ b : Fin n, if G.Adj a b then
              sinPerturbRem (θ_star a - θ_star b) r₁ (rigidCentered g ω₁ a - rigidCentered g ω₁ b)
                (h_quad r₁ ω₁ a - h_quad r₁ ω₁ b) -
              sinPerturbRem (θ_star a - θ_star b) r₂ (rigidCentered g ω₂ a - rigidCentered g ω₂ b)
                (h_quad r₂ ω₂ a - h_quad r₂ ω₂ b) else 0|
          ≤ ∑ a : Fin n, |rigidMat g a k * ∑ b : Fin n, if G.Adj a b then
              sinPerturbRem (θ_star a - θ_star b) r₁ (rigidCentered g ω₁ a - rigidCentered g ω₁ b)
                (h_quad r₁ ω₁ a - h_quad r₁ ω₁ b) -
              sinPerturbRem (θ_star a - θ_star b) r₂ (rigidCentered g ω₂ a - rigidCentered g ω₂ b)
                (h_quad r₂ ω₂ a - h_quad r₂ ω₂ b) else 0| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ a : Fin n, |rigidMat g a k| * |∑ b : Fin n, if G.Adj a b then
              sinPerturbRem (θ_star a - θ_star b) r₁ (rigidCentered g ω₁ a - rigidCentered g ω₁ b)
                (h_quad r₁ ω₁ a - h_quad r₁ ω₁ b) -
              sinPerturbRem (θ_star a - θ_star b) r₂ (rigidCentered g ω₂ a - rigidCentered g ω₂ b)
                (h_quad r₂ ω₂ a - h_quad r₂ ω₂ b) else 0| := Finset.sum_congr rfl fun a _ => abs_mul _ _
        _ ≤ ∑ a : Fin n, |rigidMat g a k| * ((n : ℝ) * (C_s * ((1 + 2 * MJ + 2 * L_hq) * (|r₁ - r₂| + ‖ω₁ - ω₂‖)))) :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hinner a) (abs_nonneg _)
        _ = (∑ a : Fin n, |rigidMat g a k|) * ((n : ℝ) * (C_s * ((1 + 2 * MJ + 2 * L_hq) * (|r₁ - r₂| + ‖ω₁ - ω₂‖)))) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ MJ * ((n : ℝ) * (C_s * ((1 + 2 * MJ + 2 * L_hq) * (|r₁ - r₂| + ‖ω₁ - ω₂‖)))) :=
            mul_le_mul_of_nonneg_right (by
              have hle : ∑ a : Fin n, |rigidMat g a k| ≤ ∑ a : Fin n, ∑ k' : Fin 3, |rigidMat g a k'| :=
                Finset.sum_le_sum fun a _ => Finset.single_le_sum (f := fun k' => |rigidMat g a k'|)
                  (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
              dsimp only [MJ]; linarith)
              (mul_nonneg (Nat.cast_nonneg n) (mul_nonneg hCs_nn (mul_nonneg (by positivity) (add_nonneg (abs_nonneg _) (norm_nonneg _)))))
        _ = LB_c * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by dsimp only [LB_c, C_s]; ring
    dsimp only [rem]
    rw [← Matrix.mulVec_sub]
    have hsub_ab : (remA r₁ ω₁ + remB r₁ ω₁) - (remA r₂ ω₂ + remB r₂ ω₂) =
        (remA r₁ ω₁ - remA r₂ ω₂) + (remB r₁ ω₁ - remB r₂ ω₂) := by ext k; simp; ring
    rw [hsub_ab]
    calc ‖(c_m • R.S) *ᵥ ((remA r₁ ω₁ - remA r₂ ω₂) + (remB r₁ ω₁ - remB r₂ ω₂))‖
        ≤ MS * ‖(remA r₁ ω₁ - remA r₂ ω₂) + (remB r₁ ω₁ - remB r₂ ω₂)‖ := hS_norm _
      _ ≤ MS * (‖remA r₁ ω₁ - remA r₂ ω₂‖ + ‖remB r₁ ω₁ - remB r₂ ω₂‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (le_of_lt hMS_pos)
      _ ≤ MS * (LA_c * (|r₁ - r₂| + ‖ω₁ - ω₂‖) + LB_c * (|r₁ - r₂| + ‖ω₁ - ω₂‖)) :=
          mul_le_mul_of_nonneg_left (add_le_add hA_lip hB_lip) (le_of_lt hMS_pos)
      _ = L_rem * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by dsimp only [L_rem]; ring
  exact ⟨⟨{
    hW := hW
    r₀ := r₀
    hr₀ := hr₀
    rem := rem
    M_rem := M_rem
    hM_rem := hM_rem
    L_rem := L_rem
    hL_rem := hL_rem
    hF_lip := hF_lip
    hF_eq := hF_eq
    hrem_bound := hrem_bound
    hrem_lip := hrem_lip
  }, rfl⟩⟩

/-! ### Part 4: Fenichel Center-Manifold & Shadowing Pullback to `Fin n → ℝ` -/

/-- Classical **Fenichel (1971)** invariant center-manifold & `C¹` strong-stable fibration data
at a flat square-state equilibrium `θ_star` whose Jacobian `-H(θ_star)` has a 4D center kernel
`ℝ · 1 ⊕ range(rigidMat g)` and a uniform transverse spectral gap `λ_⊥ > 0` on `V_perp`.

Notice what this structure does **not** assume: it makes zero assumptions about the cubic
normal form, the 14 critical directions, or the Lebesgue measure of the basin. All of O'Keeffe's
Appendix C (reduced product-cubic field), Proposition 2 / Appendix D (zero-volume 3D center
basin), and Appendix E (null-set pullback to `ℝ^n`) are formally proved in Lean from this data. -/
structure FenichelCenterManifoldData {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (g : Fin n → Fin 4) (m_adj : ℕ) (θ_star : Fin n → ℝ)
    (hW : IsSymmPosDef3 (squareEllipsoidMat g m_adj)) where
  r₀ : ℝ
  hr₀ : 0 < r₀
  h : (Fin 3 → ℝ) → (Fin n → ℝ)
  hh_perp : ∀ x : Fin 3 → ℝ, ∀ r : Fin 4,
    ∑ a ∈ Finset.univ.filter (fun a => g a = r), h x a = 0
  hh_lip : ∃ L_h : ℝ≥0, LipschitzOnWith L_h h
    { x : Fin 3 → ℝ | dotProduct x (squareEllipsoidMat g m_adj *ᵥ x) < r₀ ^ 2 }
  h_quad : ℝ → (Fin 3 → ℝ) → (Fin n → ℝ)
  M_h : ℝ
  hM_h : 0 ≤ M_h
  L_hq : ℝ
  hL_hq : 0 ≤ L_hq
  hh_quad_eq : ∀ {r : ℝ} {ω : Fin 3 → ℝ}, 0 ≤ r → r < r₀ →
    dotProduct ω (squareEllipsoidMat g m_adj *ᵥ ω) = 1 → h (r • ω) = (r ^ 2) • h_quad r ω
  hh_quad_bound : ∀ {r : ℝ} {ω : Fin 3 → ℝ}, 0 ≤ r → r < r₀ →
    dotProduct ω (squareEllipsoidMat g m_adj *ᵥ ω) = 1 → ‖h_quad r ω‖ ≤ M_h
  hh_quad_lip : ∀ {r₁ r₂ : ℝ} {ω₁ ω₂ : Fin 3 → ℝ},
    0 ≤ r₁ → r₁ < r₀ → 0 ≤ r₂ → r₂ < r₀ →
    dotProduct ω₁ (squareEllipsoidMat g m_adj *ᵥ ω₁) = 1 →
    dotProduct ω₂ (squareEllipsoidMat g m_adj *ᵥ ω₂) = 1 →
    ‖h_quad r₁ ω₁ - h_quad r₂ ω₂‖ ≤ L_hq * (|r₁ - r₂| + ‖ω₁ - ω₂‖)
  ε_s : ℝ
  hε_s : 0 < ε_s
  Ψ : (Fin n → ℝ) → (Fin 3 → ℝ) × (Fin (n - 3) → ℝ)
  K_Ψ : ℝ≥0
  hΨ_exp : ∀ θ₁ ∈ ball θ_star ε_s, ∀ θ₂ ∈ ball θ_star ε_s,
    dist θ₁ θ₂ ≤ (K_Ψ : ℝ) * dist (Ψ θ₁) (Ψ θ₂)
  hshadow : ∀ θ₀ ∈ ball θ_star ε_s,
    (∀ t ≥ 0, kuramotoFlow G t θ₀ ∈ ball θ_star ε_s) →
    (∃ c : ℝ, Tendsto (fun t => kuramotoFlow G t θ₀) atTop (nhds (fun a => θ_star a + c))) →
    ∃ x : ℝ → Fin 3 → ℝ,
      x 0 = (Ψ θ₀).1 ∧
      (∀ t ≥ 0, HasDerivAt x (reducedCenterField G g m_adj θ_star hW h (x t)) t) ∧
      (∀ t ≥ 0, dotProduct (x t) (squareEllipsoidMat g m_adj *ᵥ x t) < r₀ ^ 2) ∧
      Tendsto x atTop (nhds 0)

/-- Coordinate splitting `((Fin 3 → ℝ) × (Fin (n - 3) → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ)` for `3 ≤ n`
pulls back any product null set `S_loc ×ˢ univ` to a Lebesgue-null set in `Fin n → ℝ`. -/
lemma split_prod_null_to_fin {n : ℕ} (hn3 : 3 ≤ n)
    {S_loc : Set (Fin 3 → ℝ)} (hS_null : volume S_loc = 0) :
    ∃ e : ((Fin 3 → ℝ) × (Fin (n - 3) → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ),
      (∀ p₁ p₂, dist (e p₁) (e p₂) ≤ dist p₁ p₂) ∧
      (∀ p₁ p₂, dist p₁ p₂ ≤ dist (e p₁) (e p₂)) ∧
      volume (e '' (S_loc ×ˢ (univ : Set (Fin (n - 3) → ℝ)))) = 0 := by
  let toF : ((Fin 3 → ℝ) × (Fin (n - 3) → ℝ)) → (Fin n → ℝ) := fun p i =>
    if hi : i.1 < 3 then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - 3, by omega⟩
  let invF : (Fin n → ℝ) → ((Fin 3 → ℝ) × (Fin (n - 3) → ℝ)) := fun v =>
    (fun k => v ⟨k.1, by omega⟩, fun j => v ⟨j.1 + 3, by omega⟩)
  have hli : ∀ p, invF (toF p) = p := fun p => by
    ext k
    · simp only [invF, toF, k.2, ↓reduceDIte, Fin.eta]
    · simp only [invF, toF]
      have hnot : ¬(k.1 + 3 < 3) := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
  have hri : ∀ v, toF (invF v) = v := fun v => by
    ext i
    simp only [toF, invF]
    split_ifs with hi
    · rfl
    · congr 1; apply Fin.ext; dsimp only; omega
  let e : ((Fin 3 → ℝ) × (Fin (n - 3) → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := toF
      map_add' := fun p q => by ext i; simp only [toF, Pi.add_apply, Prod.fst_add, Prod.snd_add]; split_ifs <;> rfl
      map_smul' := fun c p => by ext i; simp only [toF, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]; split_ifs <;> rfl
      invFun := invF
      left_inv := hli
      right_inv := hri }
  have hle1 : ∀ p₁ p₂, dist (e p₁) (e p₂) ≤ dist p₁ p₂ := fun p₁ p₂ => by
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg dist_nonneg]
    intro i
    simp only [e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, toF, Pi.sub_apply, Real.norm_eq_abs]
    split_ifs with hi
    · exact le_trans (by simpa [Pi.sub_apply, Real.norm_eq_abs, dist_eq_norm] using norm_le_pi_norm (p₁.1 - p₂.1) ⟨i.1, hi⟩)
        (le_max_left _ _)
    · exact le_trans (by simpa [Pi.sub_apply, Real.norm_eq_abs, dist_eq_norm] using norm_le_pi_norm (p₁.2 - p₂.2) ⟨i.1 - 3, by omega⟩)
        (le_max_right _ _)
  have hle2 : ∀ p₁ p₂, dist p₁ p₂ ≤ dist (e p₁) (e p₂) := fun p₁ p₂ => by
    rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · rw [dist_eq_norm, pi_norm_le_iff_of_nonneg dist_nonneg]
      intro k
      have hk := norm_le_pi_norm (e p₁ - e p₂) ⟨k.1, by omega⟩
      simpa [e, toF, k.2, Pi.sub_apply, Real.norm_eq_abs, dist_eq_norm] using hk
    · rw [dist_eq_norm, pi_norm_le_iff_of_nonneg dist_nonneg]
      intro j
      have hj := norm_le_pi_norm (e p₁ - e p₂) ⟨j.1 + 3, by omega⟩
      have hnot : ¬(j.1 + 3 < 3) := by omega
      simpa [e, toF, hnot, Pi.sub_apply, Real.norm_eq_abs, dist_eq_norm] using hj
  have hprod_null : volume (S_loc ×ˢ (univ : Set (Fin (n - 3) → ℝ))) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, hS_null, zero_mul]
  let eCLE := e.toContinuousLinearEquiv
  let T := toMeasurable volume (S_loc ×ˢ (univ : Set (Fin (n - 3) → ℝ)))
  have hT_meas : MeasurableSet T := measurableSet_toMeasurable volume _
  have hT_null : volume T = 0 := by rw [measure_toMeasurable]; exact hprod_null
  have hsub_T : e '' (S_loc ×ˢ (univ : Set (Fin (n - 3) → ℝ))) ⊆ eCLE.symm ⁻¹' T := by
    rintro _ ⟨p, hp, rfl⟩
    simp only [mem_preimage]
    change eCLE.symm (eCLE p) ∈ T
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact subset_toMeasurable volume _ hp
  have : (Measure.map eCLE.symm (volume : Measure (Fin n → ℝ))).IsAddHaarMeasure :=
    eCLE.symm.isAddHaarMeasure_map volume
  have hvol_prod_haar : (volume : Measure ((Fin 3 → ℝ) × (Fin (n - 3) → ℝ))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hvol_pre : volume (eCLE.symm ⁻¹' T) = 0 := by
    rw [← Measure.map_apply eCLE.symm.continuous.measurable hT_meas]
    exact Measure.absolutelyContinuous_isAddHaarMeasure (Measure.map eCLE.symm volume) volume hT_null
  exact ⟨e, hle1, hle2, measure_mono_null hsub_T hvol_pre⟩

/-- **Global Square-State Basin Null Theorem (O'Keeffe Appendices C, D, E wired in Lean 4):**
For any unsynchronized flat square-state equilibrium `θ_star` at `u > 7/10` (which automatically
satisfies `4 ≤ n` and possesses the structure/gap/rigid-energy data from
`flat_square_state_structure_and_gap`) equipped with classical Fenichel (1971) center-manifold
& `C¹` strong-stable fibration data `FData`, the **entire global basin in `Fin n → ℝ`** of its
rotation/`2π` equivalence class `{ θ_lim | phaseSignature hn θ_lim = phaseSignature hn θ_star }`
under the actual Kuramoto gradient flow `KuramotoODE.kuramotoFlow G` has Lebesgue measure zero. -/
theorem flat_square_class_basin_null {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u : ℝ} (hu : (7 / 10 : ℝ) < u)
    {θ_star : Fin n → ℝ} (hflat : IsFlatEquilibrium G θ_star)
    (g : Fin n → Fin 4) (m_adj : ℕ) (hm_pos : 0 < m_adj)
    (hsizes : ∀ r : Fin 4,
      (u - 1 / 2) * (n : ℝ) ≤ ((Finset.univ.filter (fun a => g a = r)).card : ℝ) ∧
      ((Finset.univ.filter (fun a => g a = r)).card : ℝ) ≤ (1 - u) * (n : ℝ))
    (hker : ∀ v : Fin n → ℝ, (∀ a b : Fin n, g a = g b → v a = v b) → kuramotoHessianQuad G θ_star v = 0)
    (hprod : ∀ x : Fin 3 → ℝ,
      kuramotoEnergy G (fun a => θ_star a + rigidCentered g x a) - kuramotoEnergy G θ_star =
      4 * (m_adj : ℝ) * Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2))
    (hW : IsSymmPosDef3 (squareEllipsoidMat g m_adj))
    (FData : FenichelCenterManifoldData G g m_adj θ_star hW) :
    volume { θ₀ : Fin n → ℝ | ∃ θ_lim : Fin n → ℝ,
      phaseSignature hn θ_lim = phaseSignature hn θ_star ∧
      Tendsto (fun t => kuramotoFlow G t θ₀) atTop (nhds θ_lim) } = 0 := by
  -- 1. Deduce `4 ≤ n` (hence `3 ≤ n`) since all 4 groups `B r` are disjoint and nonempty (`≥ (u - 1/2) n > 0`).
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard_ge1 : ∀ r : Fin 4, 1 ≤ (Finset.univ.filter (fun a => g a = r)).card := fun r => by
    have hlo := (hsizes r).1
    have hpos : (0 : ℝ) < ((Finset.univ.filter (fun a => g a = r)).card : ℝ) := by nlinarith
    exact_mod_cast hpos
  have hsum4 : ∑ r : Fin 4, (Finset.univ.filter (fun a => g a = r)).card = n := by
    let B : Fin 4 → Finset (Fin n) := fun r => Finset.univ.filter (fun a => g a = r)
    have h := Finset.card_biUnion (s := (Finset.univ : Finset (Fin 4))) (t := B) (by
      intro r1 _ r2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro a h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    have hunion : Finset.univ.biUnion B = (Finset.univ : Finset (Fin n)) := by ext a; simp [B]
    rw [hunion, Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  have hn3 : 3 ≤ n := by
    have h4 : 4 ≤ n := by
      rw [← hsum4, Fin.sum_univ_four]
      have h0 := hcard_ge1 0; have h1 := hcard_ge1 1; have h2 := hcard_ge1 2; have h3 := hcard_ge1 3
      omega
    omega
  -- 2. Prove `ProductCubicBlowUp W F_red` (Appendix C) and apply `product_cubic_saddle_null_basin` (Prop 2 / App D)!
  obtain ⟨⟨B_blow, hBr₀⟩⟩ := reduced_center_field_blowUp G g m_adj hm_pos θ_star hflat hker hprod hW
    FData.hr₀ FData.hM_h FData.hL_hq FData.h FData.hh_lip FData.h_quad
    FData.hh_quad_eq FData.hh_quad_bound FData.hh_quad_lip
  let S_loc : Set (Fin 3 → ℝ) := { x₀ | ∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧
    (∀ t ≥ 0, HasDerivAt x (reducedCenterField G g m_adj θ_star hW FData.h (x t)) t) ∧
    (∀ t ≥ 0, dotProduct (x t) (squareEllipsoidMat g m_adj *ᵥ x t) < FData.r₀ ^ 2) ∧
    Tendsto x atTop (nhds 0) }
  have hS_loc_null : volume S_loc = 0 := by
    have h0 := product_cubic_saddle_null_basin B_blow
    rw [hBr₀] at h0
    exact h0
  -- 3. Pull back `volume S_loc = 0` through the `C¹` Fenichel fibration `Ψ` to `S_ball ⊆ ball θ_star ε_s`!
  let S_ball : Set (Fin n → ℝ) := { θ₀ ∈ ball θ_star FData.ε_s |
    (∀ t ≥ 0, kuramotoFlow G t θ₀ ∈ ball θ_star FData.ε_s) ∧
    ∃ c : ℝ, Tendsto (fun t => kuramotoFlow G t θ₀) atTop (nhds (fun a => θ_star a + c)) }
  obtain ⟨e, _, he_ge, he_null⟩ := split_prod_null_to_fin hn3 hS_loc_null
  have hS_ball_null : volume S_ball = 0 := by
    have himg : (fun θ => e (FData.Ψ θ)) '' S_ball ⊆ e '' (S_loc ×ˢ (univ : Set (Fin (n - 3) → ℝ))) := by
      rintro _ ⟨θ₀, ⟨hθ₀_in, hstay, hconv⟩, rfl⟩
      exact ⟨FData.Ψ θ₀, ⟨FData.hshadow θ₀ hθ₀_in hstay hconv, trivial⟩, rfl⟩
    refine KuramotoODE.addHaar_zero_of_expansive_map_to_null volume
      (K := FData.K_Ψ) (h := fun θ => e (FData.Ψ θ)) (S := S_ball) ?_ (measure_mono_null himg he_null)
    intro θ₁ hθ₁ θ₂ hθ₂
    exact le_trans (FData.hΨ_exp θ₁ hθ₁.1 θ₂ hθ₂.1)
      (mul_le_mul_of_nonneg_left (he_ge (FData.Ψ θ₁) (FData.Ψ θ₂)) (NNReal.coe_nonneg _))
  -- 4. Globalize `volume S_ball = 0` over countable `(q, k, m) : ℚ × (Fin n → ℤ) × ℕ`!
  let shiftMap : ℚ → (Fin n → ℤ) → (Fin n → ℝ) → (Fin n → ℝ) :=
    fun q k θ a => θ a + (q : ℝ) + 2 * Real.pi * (k a : ℝ)
  have hshift_lip : ∀ q k, LipschitzWith 1 (shiftMap q k) := fun q k =>
    LipschitzWith.of_dist_le_mul fun θ₁ θ₂ => by
      simp only [NNReal.coe_one, one_mul, dist_eq_norm]
      have hsub : shiftMap q k θ₁ - shiftMap q k θ₂ = θ₁ - θ₂ := by
        ext a; simp [shiftMap]
      rw [hsub]
  have hpiece_null : ∀ p : ℚ × (Fin n → ℤ) × ℕ,
      volume (shiftMap p.1 p.2.1 '' ((kuramotoFlow G (p.2.2 : ℝ)) ⁻¹' S_ball)) = 0 := fun ⟨q, k, m⟩ =>
    KuramotoODE.lipschitzWith_volume_image_zero (hshift_lip q k)
      (KuramotoODE.kuramotoFlow_preimage_null G (m : ℝ) hS_ball_null)
  have hcov : { θ₀ : Fin n → ℝ | ∃ θ_lim : Fin n → ℝ,
      phaseSignature hn θ_lim = phaseSignature hn θ_star ∧
      Tendsto (fun t => kuramotoFlow G t θ₀) atTop (nhds θ_lim) } ⊆
      ⋃ p : ℚ × (Fin n → ℤ) × ℕ, shiftMap p.1 p.2.1 '' ((kuramotoFlow G (p.2.2 : ℝ)) ⁻¹' S_ball) := by
    rintro θ₀ ⟨θ_lim, hsig, htend⟩
    obtain ⟨c, k, hlim_eq⟩ := exists_const_int_of_phaseSignature_eq hn hsig
    obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show c - FData.ε_s / 2 < c + FData.ε_s / 2 by linarith [FData.hε_s])
    let θ₁ : Fin n → ℝ := fun a => θ₀ a + (-(q : ℝ)) + 2 * Real.pi * ((-k a : ℤ) : ℝ)
    have hshift_back : shiftMap q k θ₁ = θ₀ := by
      ext a; simp only [shiftMap, θ₁, Int.cast_neg]; ring
    have hflow1 : ∀ t : ℝ, kuramotoFlow G t θ₁ =
        fun a => kuramotoFlow G t θ₀ a + (-(q : ℝ)) + 2 * Real.pi * ((-k a : ℤ) : ℝ) := fun t =>
      kuramotoFlow_add_const_two_pi G t θ₀ (-(q : ℝ)) (fun a => -k a)
    have htend1 : Tendsto (fun t => kuramotoFlow G t θ₁) atTop (nhds (fun a => θ_star a + (c - (q : ℝ)))) := by
      have hcont : Continuous (fun θ : Fin n → ℝ => fun a => θ a + (-(q : ℝ)) + 2 * Real.pi * ((-k a : ℤ) : ℝ)) := by
        refine continuous_pi fun a => ?_
        exact ((continuous_apply a).add continuous_const).add continuous_const
      have h1 := (hcont.tendsto θ_lim).comp htend
      have hlim1 : (fun a => θ_lim a + (-(q : ℝ)) + 2 * Real.pi * ((-k a : ℤ) : ℝ)) =
          fun a => θ_star a + (c - (q : ℝ)) := by
        ext a; rw [hlim_eq a]; simp only [Int.cast_neg]; ring
      rw [hlim1] at h1
      convert h1 using 1
      ext t a; exact congr_fun (hflow1 t) a
    have hlim_dist : dist (fun a => θ_star a + (c - (q : ℝ))) θ_star < FData.ε_s := by
      rw [dist_eq_norm]
      have hsub : (fun a => θ_star a + (c - (q : ℝ))) - θ_star = fun _ => c - (q : ℝ) := by
        ext a; simp
      rw [hsub]
      have hlt : |c - (q : ℝ)| < FData.ε_s / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hle : ‖(fun _ : Fin n => c - (q : ℝ))‖ ≤ |c - (q : ℝ)| := by
        rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
        intro a; simp [Real.norm_eq_abs]
      linarith [FData.hε_s]
    have hball_mem : ball θ_star FData.ε_s ∈ nhds (fun a => θ_star a + (c - (q : ℝ))) :=
      isOpen_ball.mem_nhds hlim_dist
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (htend1.eventually hball_mem)
    let m : ℕ := Nat.ceil (max T 0)
    have hTm : T ≤ (m : ℝ) := le_trans (le_max_left T 0) (Nat.le_ceil _)
    have hm_in : kuramotoFlow G (m : ℝ) θ₁ ∈ S_ball := by
      refine ⟨hT (m : ℝ) hTm, fun t ht => ?_, c - (q : ℝ), ?_⟩
      · rw [← kuramotoFlow_add]
        exact hT (t + (m : ℝ)) (by linarith)
      · have hshift_t : Tendsto (fun t => kuramotoFlow G (t + (m : ℝ)) θ₁) atTop
            (nhds (fun a => θ_star a + (c - (q : ℝ)))) :=
          htend1.comp (tendsto_atTop_add_const_right atTop (m : ℝ) tendsto_id)
        convert hshift_t using 1
        ext t a; exact congr_fun (kuramotoFlow_add G t (m : ℝ) θ₁).symm a
    exact Set.mem_iUnion.mpr ⟨(q, k, m), θ₁, hm_in, hshift_back⟩
  exact measure_mono_null hcov (measure_iUnion_null hpiece_null)

/-- **End-to-End Dynamical Transfer Theorem (`μ_g ≤ u` from flat-equilibrium exclusion at any `u > 7/10`):**
Wires together on the **actual global Kuramoto gradient flow `KuramotoODE.kuramotoFlow G`**:
1. Our unconditionally Lean-proved `StrictSaddleNull.strict_saddle_basin_measure_zero G`
   (zero Panageas–Piliouras assumption);
2. Our unconditionally Lean-proved `GlobalDynamics.flat_square_state_structure_and_gap`
   and `GlobalDynamics.square_state_signatures_finite`;
3. Our Lean-proved `reduced_center_field_blowUp` (O'Keeffe Appendix C),
   `ProductCubicSaddle.product_cubic_saddle_null_basin` (O'Keeffe Proposition 2 / Appendix D),
   and `flat_square_class_basin_null` (O'Keeffe Appendix E).

The ONLY two external hypotheses are the classical theorems of **Łojasiewicz (1963)**
(convergence of bounded analytic gradient-flow trajectories to equilibria) and
**Fenichel (1971)** (local invariant center manifold and `C¹` strong-stable fibration
at equilibria with a uniform transverse spectral gap `≥ 5 n (u - 7/10) > 0`). -/
theorem kuramoto_almost_global_sync_of_flat_D4_zero {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u : ℝ} (hu : (7 / 10 : ℝ) < u)
    (hdeg : ∀ v : Fin n, u * n ≤ (G.degree v : ℝ) + 1)
    (hflat_D4 : ∀ θ : Fin n → ℝ, IsFlatEquilibrium G θ → (graphMacrostate hn G θ).D4 = 0)
    (hLojasiewicz : ∀ θ₀ : Fin n → ℝ, ∃ θ_lim : Fin n → ℝ,
      IsEquilibrium G θ_lim ∧
      Tendsto (fun t => kuramotoFlow G t θ₀) atTop (nhds θ_lim))
    (hFenichel : ∀ (θ_star : Fin n → ℝ),
      IsFlatEquilibrium G θ_star →
      ¬IsSynchronized θ_star →
      ∀ (g : Fin n → Fin 4) (m_adj : ℕ)
        (hW : IsSymmPosDef3 (squareEllipsoidMat g m_adj)),
        0 < m_adj →
        (∀ v : Fin n → ℝ, (∀ a b : Fin n, g a = g b → v a = v b) →
          kuramotoHessianQuad G θ_star v = 0) →
        (∀ v : Fin n → ℝ, (∀ r : Fin 4, ∑ a ∈ Finset.univ.filter (fun a => g a = r), v a = 0) →
          5 * (n : ℝ) * (u - 7 / 10) * ∑ a : Fin n, (v a) ^ 2 ≤
            kuramotoHessianQuad G θ_star v) →
        Nonempty (FenichelCenterManifoldData G g m_adj θ_star hW)) :
    volume { θ₀ : Fin n → ℝ | ¬∃ θ_lim : Fin n → ℝ,
      IsSynchronized θ_lim ∧
      Tendsto (fun t => kuramotoFlow G t θ₀) atTop (nhds θ_lim) } = 0 := by
  refine kuramoto_almost_global_sync_assembly hn G hu hdeg hflat_D4 (kuramotoFlow G)
    hLojasiewicz (StrictSaddleNull.strict_saddle_basin_measure_zero G) ?_
  rintro s ⟨θ_sq, hflat, hD4, hunsync, rfl, _⟩
  have hne : ∃ a b : Fin n, Real.cos (θ_sq a - θ_sq b) ≠ 1 := by
    unfold IsSynchronized at hunsync; push Not at hunsync; exact hunsync
  obtain ⟨g, m_adj, hm_pos, _, _, hsizes, _, hker, hgap, hprod, hmass⟩ :=
    flat_square_state_structure_and_gap hn G hu hdeg hflat hD4 hne
  have hW : IsSymmPosDef3 (squareEllipsoidMat g m_adj) :=
    squareEllipsoidMat_isSymmPosDef3 g hm_pos hmass
  obtain ⟨FData⟩ := hFenichel θ_sq hflat hunsync g m_adj hW hm_pos hker hgap
  exact flat_square_class_basin_null hn G hu hflat g m_adj hm_pos hsizes hker hprod hW FData

end KuramotoSync.CenterShadowing
