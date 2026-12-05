import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import KuramotoSync.GlobalDynamics
import KuramotoSync.KuramotoODE
import KuramotoSync.StrictSaddleNull

/-!
# Unconditional Lean 4 Proof of Product-Cubic Saddle Zero-Volume Basin (O'Keeffe Prop. 2 / App. D)

This module proves **unconditionally inside Lean 4.36.0** (standard foundational axioms only,
strictly `[propext, Classical.choice, Quot.sound]`) that for any symmetric positive-definite
`3 × 3` matrix `W` (with inverse `S = W⁻¹`) and any vector field `F : (Fin 3 → ℝ) → (Fin 3 → ℝ)`
having the product-cubic blow-up expansion
  `F(r • ω) = r² • (-S *ᵥ gradProdCubic ω + r • E r ω)`
for `r ∈ [0, r₀)` and `ω ∈ E_W = { ω | ω ⬝ᵥ (W *ᵥ ω) = 1 }` with `E` bounded and Lipschitz on
`[0, r₀) × E_W`, the local basin of attraction of `0` under `x'(t) = F(x(t))` has Lebesgue
measure zero (`MeasureTheory.volume = 0` in `Fin 3 → ℝ`).

This completely formalizes Proposition 2 and Appendix D (all 5 steps: ellipsoid blow-up and
slow clock `τ → ∞`, all 14 critical directions, convergence of `ω̃(τ)` to a single critical
direction, rescaled chart cone exclusion around all 14 points including the 6 non-isolated
axis equilibrium curves, and countable integer-time Grönwall pullback + Lipschitz blow-down)
of O'Keeffe (arXiv:2612.02130).
-/

namespace KuramotoSync.ProductCubicSaddle

open MeasureTheory Metric Set Filter Matrix GlobalDynamics
open scoped NNReal Topology

/-! ### Part 1: Symmetric Positive-Definite Square Root `B = W^{1/2}` and Inverse `S = W⁻¹` -/

/-- For any symmetric positive-definite `3 × 3` matrix `W`, all eigenvalues of `W` are strictly positive. -/
lemma symm_pos_def_eigenvalues_pos {W : Matrix (Fin 3) (Fin 3) ℝ} (hW : IsSymmPosDef3 W)
    (i : Fin 3) :
    0 < Matrix.IsHermitian.eigenvalues (hW.1 : W.IsHermitian) i := by
  have hWh : W.IsHermitian := hW.1
  let Q : Matrix (Fin 3) (Fin 3) ℝ := (hWh.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  let v : Fin 3 → ℝ := Q *ᵥ Pi.single i 1
  have hQ_unit : Qᵀ * Q = 1 := by
    have h := Unitary.coe_star_mul_self hWh.eigenvectorUnitary
    simpa [Q, Matrix.star_eq_conjTranspose] using h
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 : Qᵀ *ᵥ v = 0 := by rw [h0, mulVec_zero]
    have h2 : Qᵀ *ᵥ v = Pi.single i (1 : ℝ) := by
      dsimp only [v]; rw [mulVec_mulVec, hQ_unit, one_mulVec]
    rw [h2] at h1
    have := congr_fun h1 i; simp at this
  have hpos := hW.2 v hv_ne
  have hdiag : Qᵀ * W * Q = Matrix.diagonal hWh.eigenvalues := by
    have h := hWh.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Q, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using h
  have hval : dotProduct v (W *ᵥ v) = hWh.eigenvalues i := by
    have h1 : dotProduct (Q *ᵥ Pi.single i (1 : ℝ)) (W *ᵥ (Q *ᵥ Pi.single i 1)) =
        dotProduct (Pi.single i 1) ((Qᵀ * W * Q) *ᵥ Pi.single i 1) := by
      have hqt : dotProduct (Q *ᵥ Pi.single i (1 : ℝ)) (W *ᵥ (Q *ᵥ Pi.single i 1)) =
          dotProduct (Pi.single i 1) (Qᵀ *ᵥ (W *ᵥ (Q *ᵥ Pi.single i 1))) := by
        rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
      rw [hqt, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    change dotProduct (Q *ᵥ Pi.single i 1) (W *ᵥ (Q *ᵥ Pi.single i 1)) = hWh.eigenvalues i
    rw [h1, hdiag, dotProduct_single_left, Matrix.mulVec_diagonal]
    simp
  linarith

/-- Structure packaging the symmetric positive-definite square root `B = W^{1/2}`, its inverse
`Binv = W^{-1/2}`, and `S = W⁻¹` for any `IsSymmPosDef3 W`. -/
structure SPD3Root (W : Matrix (Fin 3) (Fin 3) ℝ) where
  B : Matrix (Fin 3) (Fin 3) ℝ
  Binv : Matrix (Fin 3) (Fin 3) ℝ
  S : Matrix (Fin 3) (Fin 3) ℝ
  hB_symm : B.IsSymm
  hBinv_symm : Binv.IsSymm
  hS_symm : S.IsSymm
  hB_Binv : B * Binv = 1
  hBinv_B : Binv * B = 1
  hB_sq : B * B = W
  hBinv_sq : Binv * Binv = S
  hS_W : S * W = 1
  hW_S : W * S = 1

/-- Construct `SPD3Root W` from `IsSymmPosDef3 W` via spectral diagonalization (packaged as a
`Prop` existence lemma so `mkSPD3Root` stays opaque to kernel/whnf reduction). -/
lemma exists_SPD3Root {W : Matrix (Fin 3) (Fin 3) ℝ} (hW : IsSymmPosDef3 W) :
    Nonempty (SPD3Root W) := by
  have hWh : W.IsHermitian := hW.1
  let Q : Matrix (Fin 3) (Fin 3) ℝ := (hWh.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  let lam := hWh.eigenvalues
  have hlam : ∀ i : Fin 3, 0 < lam i := symm_pos_def_eigenvalues_pos hW
  have hQQ : Q * Qᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hWh.eigenvectorUnitary
    simpa [Q, Matrix.star_eq_conjTranspose] using h
  have hQtQ : Qᵀ * Q = 1 := by
    have h := Unitary.coe_star_mul_self hWh.eigenvectorUnitary
    simpa [Q, Matrix.star_eq_conjTranspose] using h
  have hdiag : Qᵀ * W * Q = Matrix.diagonal lam := by
    have h := hWh.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Q, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using h
  have hW_eq : W = Q * Matrix.diagonal lam * Qᵀ := by
    calc W = 1 * W * 1 := by simp
      _ = (Q * Qᵀ) * W * (Q * Qᵀ) := by rw [hQQ]
      _ = Q * (Qᵀ * W * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal lam * Qᵀ := by rw [hdiag]
  let D_sqrt := Matrix.diagonal (fun i => Real.sqrt (lam i))
  let D_isqrt := Matrix.diagonal (fun i => 1 / Real.sqrt (lam i))
  let D_inv := Matrix.diagonal (fun i => 1 / lam i)
  let B := Q * D_sqrt * Qᵀ
  let Binv := Q * D_isqrt * Qᵀ
  let S := Q * D_inv * Qᵀ
  have hconj_symm : ∀ d : Fin 3 → ℝ, (Q * Matrix.diagonal d * Qᵀ).IsSymm := fun d => by
    show (Q * Matrix.diagonal d * Qᵀ)ᵀ = Q * Matrix.diagonal d * Qᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hmul_diag : ∀ d₁ d₂ : Fin 3 → ℝ,
      (Q * Matrix.diagonal d₁ * Qᵀ) * (Q * Matrix.diagonal d₂ * Qᵀ) =
      Q * Matrix.diagonal (fun i => d₁ i * d₂ i) * Qᵀ := fun d₁ d₂ => by
    calc (Q * Matrix.diagonal d₁ * Qᵀ) * (Q * Matrix.diagonal d₂ * Qᵀ)
        = Q * Matrix.diagonal d₁ * (Qᵀ * Q) * Matrix.diagonal d₂ * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Qᵀ := by rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal (fun i => d₁ i * d₂ i) * Qᵀ := by rw [Matrix.diagonal_mul_diagonal]
  have hB_Binv : B * Binv = 1 := by
    rw [hmul_diag]
    have h1 : (fun i => Real.sqrt (lam i) * (1 / Real.sqrt (lam i))) = fun _ => (1 : ℝ) := by
      funext i; have hp : 0 < Real.sqrt (lam i) := Real.sqrt_pos.mpr (hlam i)
      field_simp [ne_of_gt hp]
    rw [h1, Matrix.diagonal_one, Matrix.mul_one, hQQ]
  have hBinv_B : Binv * B = 1 := by
    rw [hmul_diag]
    have h1 : (fun i => 1 / Real.sqrt (lam i) * Real.sqrt (lam i)) = fun _ => (1 : ℝ) := by
      funext i; have hp : 0 < Real.sqrt (lam i) := Real.sqrt_pos.mpr (hlam i)
      field_simp [ne_of_gt hp]
    rw [h1, Matrix.diagonal_one, Matrix.mul_one, hQQ]
  have hB_sq : B * B = W := by
    rw [hmul_diag, hW_eq]
    have hf : (fun i => Real.sqrt (lam i) * Real.sqrt (lam i)) = lam :=
      funext fun i => Real.mul_self_sqrt (le_of_lt (hlam i))
    rw [hf]
  have hBinv_sq : Binv * Binv = S := by
    rw [hmul_diag]
    have hf : (fun i => 1 / Real.sqrt (lam i) * (1 / Real.sqrt (lam i))) = fun i => 1 / lam i :=
      funext fun i => by rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt (hlam i))]
    rw [hf]
  have hS_W : S * W = 1 := by
    rw [hW_eq, hmul_diag]
    have h1 : (fun i => 1 / lam i * lam i) = fun _ => (1 : ℝ) := by
      funext i; field_simp [ne_of_gt (hlam i)]
    rw [h1, Matrix.diagonal_one, Matrix.mul_one, hQQ]
  have hW_S : W * S = 1 := by
    rw [hW_eq, hmul_diag]
    have h1 : (fun i => lam i * (1 / lam i)) = fun _ => (1 : ℝ) := by
      funext i; field_simp [ne_of_gt (hlam i)]
    rw [h1, Matrix.diagonal_one, Matrix.mul_one, hQQ]
  exact ⟨⟨B, Binv, S, hconj_symm _, hconj_symm _, hconj_symm _,
    hB_Binv, hBinv_B, hB_sq, hBinv_sq, hS_W, hW_S⟩⟩

noncomputable def mkSPD3Root {W : Matrix (Fin 3) (Fin 3) ℝ} (hW : IsSymmPosDef3 W) : SPD3Root W :=
  Classical.choice (exists_SPD3Root hW)

lemma SPD3Root.dot_B {W : Matrix (Fin 3) (Fin 3) ℝ} (R : SPD3Root W) (u v : Fin 3 → ℝ) :
    dotProduct (R.B *ᵥ u) (R.B *ᵥ v) = dotProduct u (W *ᵥ v) := by
  have h : dotProduct (R.B *ᵥ u) (R.B *ᵥ v) = dotProduct u ((R.B * R.B) *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_comm, symm_bilin_comm R.hB_symm]
  conv_rhs => rw [← R.hB_sq]
  exact h

lemma SPD3Root.dot_Binv_W {W : Matrix (Fin 3) (Fin 3) ℝ} (R : SPD3Root W) (u v : Fin 3 → ℝ) :
    dotProduct (R.Binv *ᵥ u) (W *ᵥ (R.Binv *ᵥ v)) = dotProduct u v := by
  rw [← R.dot_B, mulVec_mulVec, R.hB_Binv, one_mulVec, mulVec_mulVec, R.hB_Binv, one_mulVec]

lemma SPD3Root.S_mulVec {W : Matrix (Fin 3) (Fin 3) ℝ} (R : SPD3Root W) (v : Fin 3 → ℝ) :
    R.S *ᵥ v = R.Binv *ᵥ (R.Binv *ᵥ v) := by
  rw [← R.hBinv_sq, mulVec_mulVec]

/-! ### Part 2: Explicit Orthonormal Tangent Frame on `S²` & Rational Orthographic Chart -/

/-- 3D cross product on `Fin 3 → ℝ`. -/
def cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

lemma dot_cross3_left (a b : Fin 3 → ℝ) : dotProduct a (cross3 a b) = 0 := by
  simp [dotProduct, cross3, Fin.sum_univ_three]; ring

lemma dot_cross3_right (a b : Fin 3 → ℝ) : dotProduct b (cross3 a b) = 0 := by
  simp [dotProduct, cross3, Fin.sum_univ_three]; ring

lemma dot_cross3_self (a b : Fin 3 → ℝ) :
    dotProduct (cross3 a b) (cross3 a b) =
      dotProduct a a * dotProduct b b - (dotProduct a b) ^ 2 := by
  simp [dotProduct, cross3, Fin.sum_univ_three]; ring

/-- For any unit vector `u* ∈ S²`, construct an explicit orthonormal tangent frame `(e₁, e₂)`. -/
lemma exists_orthonormal_tangent_frame (u_star : Fin 3 → ℝ) (hu : dotProduct u_star u_star = 1) :
    ∃ e₁ e₂ : Fin 3 → ℝ,
      dotProduct e₁ e₁ = 1 ∧ dotProduct e₂ e₂ = 1 ∧
      dotProduct u_star e₁ = 0 ∧ dotProduct u_star e₂ = 0 ∧ dotProduct e₁ e₂ = 0 := by
  let a : Fin 3 → ℝ := if |u_star 0| ≤ 3 / 4 then ![1, 0, 0] else ![0, 1, 0]
  have ha_unit : dotProduct a a = 1 := by
    simp only [a]; split_ifs <;> simp [dotProduct, Fin.sum_univ_three]
  have hau_sq : (dotProduct a u_star) ^ 2 ≤ 9 / 16 := by
    simp only [a]; split_ifs with h0
    · have hdot : dotProduct ![1, 0, 0] u_star = u_star 0 := by simp [dotProduct, Fin.sum_univ_three]
      rw [hdot, ← sq_abs (u_star 0)]; nlinarith [abs_nonneg (u_star 0)]
    · push Not at h0
      have hdot : dotProduct ![0, 1, 0] u_star = u_star 1 := by simp [dotProduct, Fin.sum_univ_three]
      rw [hdot]
      have hsum : u_star 0 ^ 2 + u_star 1 ^ 2 + u_star 2 ^ 2 = 1 := by
        simpa [dotProduct, Fin.sum_univ_three, sq] using hu
      have h0sq : (3 / 4 : ℝ) ^ 2 < u_star 0 ^ 2 := by
        rw [← sq_abs (u_star 0)]; nlinarith [abs_nonneg (u_star 0)]
      nlinarith [sq_nonneg (u_star 2)]
  let w₁ : Fin 3 → ℝ := a - (dotProduct a u_star) • u_star
  have hw₁_orth : dotProduct u_star w₁ = 0 := by
    simp only [w₁, dotProduct_sub, dotProduct_smul, smul_eq_mul, hu, mul_one, dotProduct_comm u_star a]
    ring
  have hw₁_norm : dotProduct w₁ w₁ = 1 - (dotProduct a u_star) ^ 2 := by
    simp only [w₁, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      ha_unit, hu, dotProduct_comm u_star a]
    ring
  have hw₁_pos : 0 < dotProduct w₁ w₁ := by linarith
  let e₁ : Fin 3 → ℝ := (1 / Real.sqrt (dotProduct w₁ w₁)) • w₁
  have he₁_unit : dotProduct e₁ e₁ = 1 := by
    simp only [e₁, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have hsq : (1 / Real.sqrt (dotProduct w₁ w₁)) ^ 2 = 1 / dotProduct w₁ w₁ := by
      rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hw₁_pos)]
    have hne := ne_of_gt hw₁_pos
    calc 1 / Real.sqrt (dotProduct w₁ w₁) * (1 / Real.sqrt (dotProduct w₁ w₁) * dotProduct w₁ w₁)
        = (1 / Real.sqrt (dotProduct w₁ w₁)) ^ 2 * dotProduct w₁ w₁ := by ring
      _ = 1 / dotProduct w₁ w₁ * dotProduct w₁ w₁ := by rw [hsq]
      _ = 1 := by field_simp [hne]
  have he₁_orth : dotProduct u_star e₁ = 0 := by
    simp only [e₁, dotProduct_smul, hw₁_orth, smul_zero]
  let e₂ : Fin 3 → ℝ := cross3 u_star e₁
  refine ⟨e₁, e₂, he₁_unit, ?_, he₁_orth, dot_cross3_left u_star e₁, dot_cross3_right u_star e₁⟩
  rw [dot_cross3_self, hu, he₁_unit, he₁_orth]; norm_num

/-- Orthonormal basis expansion in `ℝ³`: any `v` equals `(v·u*) u* + (v·e₁) e₁ + (v·e₂) e₂`. -/
lemma orthonormal3_expand {u_star e₁ e₂ : Fin 3 → ℝ}
    (hu : dotProduct u_star u_star = 1) (he₁ : dotProduct e₁ e₁ = 1) (he₂ : dotProduct e₂ e₂ = 1)
    (hu1 : dotProduct u_star e₁ = 0) (hu2 : dotProduct u_star e₂ = 0) (h12 : dotProduct e₁ e₂ = 0)
    (v : Fin 3 → ℝ) :
    v = (dotProduct v u_star) • u_star + (dotProduct v e₁) • e₁ + (dotProduct v e₂) • e₂ := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![u_star, e₁, e₂]
  have hMMt : M * Mᵀ = 1 := by
    have h10 : dotProduct e₁ u_star = 0 := by rw [dotProduct_comm]; exact hu1
    have h20 : dotProduct e₂ u_star = 0 := by rw [dotProduct_comm]; exact hu2
    have h21 : dotProduct e₂ e₁ = 0 := by rw [dotProduct_comm]; exact h12
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_three]
    all_goals
      solve
      | (simpa [dotProduct, Fin.sum_univ_three] using hu)
      | (simpa [dotProduct, Fin.sum_univ_three] using he₁)
      | (simpa [dotProduct, Fin.sum_univ_three] using he₂)
      | (simpa [dotProduct, Fin.sum_univ_three] using hu1)
      | (simpa [dotProduct, Fin.sum_univ_three] using hu2)
      | (simpa [dotProduct, Fin.sum_univ_three] using h12)
      | (simpa [dotProduct, Fin.sum_univ_three] using h10)
      | (simpa [dotProduct, Fin.sum_univ_three] using h20)
      | (simpa [dotProduct, Fin.sum_univ_three] using h21)
  have hMtM : Mᵀ * M = 1 := mul_eq_one_comm.mp hMMt
  have hact : (Mᵀ * M) *ᵥ v = v := by rw [hMtM, one_mulVec]
  conv_lhs => rw [← hact]
  rw [← mulVec_mulVec]
  ext k
  simp [M, mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- Orthographic sphere chart `φ(s₁, s₂) = (u* + s₁ e₁ + s₂ e₂) / √(1 + s₁² + s₂²) ∈ S²`. -/
noncomputable def sphereChart (u_star e₁ e₂ : Fin 3 → ℝ) (s₁ s₂ : ℝ) : Fin 3 → ℝ :=
  (1 / Real.sqrt (1 + s₁ ^ 2 + s₂ ^ 2)) • (u_star + s₁ • e₁ + s₂ • e₂)

lemma sphereChart_unit {u_star e₁ e₂ : Fin 3 → ℝ}
    (hu : dotProduct u_star u_star = 1) (he₁ : dotProduct e₁ e₁ = 1) (he₂ : dotProduct e₂ e₂ = 1)
    (hu1 : dotProduct u_star e₁ = 0) (hu2 : dotProduct u_star e₂ = 0) (h12 : dotProduct e₁ e₂ = 0)
    (s₁ s₂ : ℝ) :
    dotProduct (sphereChart u_star e₁ e₂ s₁ s₂) (sphereChart u_star e₁ e₂ s₁ s₂) = 1 := by
  have hd_pos : 0 < 1 + s₁ ^ 2 + s₂ ^ 2 := by positivity
  have hbase : dotProduct (u_star + s₁ • e₁ + s₂ • e₂) (u_star + s₁ • e₁ + s₂ • e₂) =
      1 + s₁ ^ 2 + s₂ ^ 2 := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hu, he₁, he₂, hu1, hu2, h12, dotProduct_comm e₁ u_star, dotProduct_comm e₂ u_star,
      dotProduct_comm e₂ e₁]
    ring
  simp only [sphereChart, smul_dotProduct, dotProduct_smul, smul_eq_mul, hbase]
  have hsq : (1 / Real.sqrt (1 + s₁ ^ 2 + s₂ ^ 2)) ^ 2 = 1 / (1 + s₁ ^ 2 + s₂ ^ 2) := by
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hd_pos)]
  calc 1 / Real.sqrt (1 + s₁ ^ 2 + s₂ ^ 2) *
        (1 / Real.sqrt (1 + s₁ ^ 2 + s₂ ^ 2) * (1 + s₁ ^ 2 + s₂ ^ 2))
      = (1 / Real.sqrt (1 + s₁ ^ 2 + s₂ ^ 2)) ^ 2 * (1 + s₁ ^ 2 + s₂ ^ 2) := by ring
    _ = 1 / (1 + s₁ ^ 2 + s₂ ^ 2) * (1 + s₁ ^ 2 + s₂ ^ 2) := by rw [hsq]
    _ = 1 := by field_simp [ne_of_gt hd_pos]

/-- Inverse of `sphereChart` on the open hemisphere `{ u ∈ S² | u · u* > 0 }`:
`sphereChart u* e₁ e₂ ((u·e₁)/(u·u*)) ((u·e₂)/(u·u*)) = u`. -/
lemma sphereChart_inv {u_star e₁ e₂ u : Fin 3 → ℝ}
    (hu : dotProduct u_star u_star = 1) (he₁ : dotProduct e₁ e₁ = 1) (he₂ : dotProduct e₂ e₂ = 1)
    (hu1 : dotProduct u_star e₁ = 0) (hu2 : dotProduct u_star e₂ = 0) (h12 : dotProduct e₁ e₂ = 0)
    (hu_unit : dotProduct u u = 1) (hpos : 0 < dotProduct u u_star) :
    sphereChart u_star e₁ e₂ (dotProduct u e₁ / dotProduct u u_star)
      (dotProduct u e₂ / dotProduct u u_star) = u := by
  have hexp := orthonormal3_expand hu he₁ he₂ hu1 hu2 h12 u
  have hparseval : (dotProduct u u_star) ^ 2 + (dotProduct u e₁) ^ 2 + (dotProduct u e₂) ^ 2 = 1 := by
    have h1 := congr_arg (fun x => dotProduct x x) hexp
    rw [hu_unit] at h1
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hu, he₁, he₂, hu1, hu2, h12, dotProduct_comm e₁ u_star, dotProduct_comm e₂ u_star,
      dotProduct_comm e₂ e₁] at h1
    linarith
  have hden : 1 + (dotProduct u e₁ / dotProduct u u_star) ^ 2 +
      (dotProduct u e₂ / dotProduct u u_star) ^ 2 = 1 / (dotProduct u u_star) ^ 2 := by
    field_simp [ne_of_gt hpos]; linarith
  have hsqrt : Real.sqrt (1 + (dotProduct u e₁ / dotProduct u u_star) ^ 2 +
      (dotProduct u e₂ / dotProduct u u_star) ^ 2) = 1 / dotProduct u u_star := by
    rw [hden, Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq (le_of_lt hpos)]
  unfold sphereChart
  rw [hsqrt, one_div_one_div]
  conv_rhs => rw [hexp]
  ext k
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  field_simp [ne_of_gt hpos]

/-- Explicit Lipschitz bound for `sphereChart` on all of `ℝ²` (in fact globally Lipschitz!). -/
lemma sphereChart_lipschitz {u_star e₁ e₂ : Fin 3 → ℝ}
    (hu : dotProduct u_star u_star = 1) (he₁ : dotProduct e₁ e₁ = 1) (he₂ : dotProduct e₂ e₂ = 1)
    (s₁ s₂ t₁ t₂ : ℝ) :
    ‖sphereChart u_star e₁ e₂ s₁ s₂ - sphereChart u_star e₁ e₂ t₁ t₂‖ ≤
      4 * (|s₁ - t₁| + |s₂ - t₂|) := by
  -- Elementary bound: `‖(a / √d₁) - (b / √d₂)‖ ≤ |1/√d₁ - 1/√d₂| ‖a‖ + (1/√d₂) ‖a - b‖`,
  -- and `|1/√(1+p²) - 1/√(1+q²)| ≤ |p - q|`!
  have hnorm_le1 : ∀ v : Fin 3 → ℝ, dotProduct v v = 1 → ‖v‖ ≤ 1 := fun v hv => by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro k
    have hsq : v k ^ 2 ≤ 1 := by
      have h1 : v k ^ 2 ≤ ∑ i : Fin 3, v i ^ 2 :=
        Finset.single_le_sum (f := fun i => v i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      have h2 : ∑ i : Fin 3, v i ^ 2 = 1 := by simpa [dotProduct, sq] using hv
      linarith
    rw [Real.norm_eq_abs]; exact abs_le_of_sq_le_sq (by linarith) (by norm_num)
  have hu_n := hnorm_le1 u_star hu
  have he1_n := hnorm_le1 e₁ he₁
  have he2_n := hnorm_le1 e₂ he₂
  let d₁ := Real.sqrt (1 + s₁ ^ 2 + s₂ ^ 2)
  let d₂ := Real.sqrt (1 + t₁ ^ 2 + t₂ ^ 2)
  have hd1_ge : 1 ≤ d₁ := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s₁, sq_nonneg s₂])
  have hd2_ge : 1 ≤ d₂ := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t₁, sq_nonneg t₂])
  have hd1_pos : 0 < d₁ := by linarith
  have hd2_pos : 0 < d₂ := by linarith
  let a := u_star + s₁ • e₁ + s₂ • e₂
  let b := u_star + t₁ • e₁ + t₂ • e₂
  have hsplit : sphereChart u_star e₁ e₂ s₁ s₂ - sphereChart u_star e₁ e₂ t₁ t₂ =
      ((d₂ - d₁) / (d₁ * d₂)) • a + (1 / d₂) • (a - b) := by
    unfold sphereChart
    ext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b]
    field_simp [ne_of_gt hd1_pos, ne_of_gt hd2_pos]; ring
  rw [hsplit]
  have ha_le : ‖a‖ ≤ 3 * d₁ := by
    have h1 : |s₁| ≤ d₁ := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s₂])
    have h2 : |s₂| ≤ d₁ := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s₁])
    calc ‖a‖ ≤ ‖u_star + s₁ • e₁‖ + ‖s₂ • e₂‖ := norm_add_le _ _
      _ ≤ ‖u_star‖ + ‖s₁ • e₁‖ + ‖s₂ • e₂‖ := by linarith [norm_add_le u_star (s₁ • e₁)]
      _ = ‖u_star‖ + |s₁| * ‖e₁‖ + |s₂| * ‖e₂‖ := by simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 + |s₁| * 1 + |s₂| * 1 := by
          nlinarith [abs_nonneg s₁, abs_nonneg s₂, hu_n, he1_n, he2_n]
      _ ≤ 3 * d₁ := by linarith
  have hab_le : ‖a - b‖ ≤ |s₁ - t₁| + |s₂ - t₂| := by
    have heq : a - b = (s₁ - t₁) • e₁ + (s₂ - t₂) • e₂ := by
      ext k; simp only [a, b, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq]
    calc ‖(s₁ - t₁) • e₁ + (s₂ - t₂) • e₂‖
        ≤ ‖(s₁ - t₁) • e₁‖ + ‖(s₂ - t₂) • e₂‖ := norm_add_le _ _
      _ = |s₁ - t₁| * ‖e₁‖ + |s₂ - t₂| * ‖e₂‖ := by simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ |s₁ - t₁| * 1 + |s₂ - t₂| * 1 := by nlinarith [abs_nonneg (s₁ - t₁), abs_nonneg (s₂ - t₂), he1_n, he2_n]
      _ = |s₁ - t₁| + |s₂ - t₂| := by ring
  have hdiff_d : |d₂ - d₁| ≤ d₂ * (|s₁ - t₁| + |s₂ - t₂|) := by
    have hsq : d₂ ^ 2 - d₁ ^ 2 = (t₁ - s₁) * (t₁ + s₁) + (t₂ - s₂) * (t₂ + s₂) := by
      simp only [d₁, d₂]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    have hfac : (d₂ - d₁) * (d₂ + d₁) = (t₁ - s₁) * (t₁ + s₁) + (t₂ - s₂) * (t₂ + s₂) := by linarith
    have hs1 : |s₁| ≤ d₁ := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s₂])
    have hs2 : |s₂| ≤ d₁ := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s₁])
    have ht1 : |t₁| ≤ d₂ := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t₂])
    have ht2 : |t₂| ≤ d₂ := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t₁])
    have hsum1 : |t₁ + s₁| ≤ d₂ + d₁ := le_trans (abs_add_le _ _) (by linarith)
    have hsum2 : |t₂ + s₂| ≤ d₂ + d₁ := le_trans (abs_add_le _ _) (by linarith)
    have hprod_le : |(d₂ - d₁) * (d₂ + d₁)| ≤ (d₂ + d₁) * (|s₁ - t₁| + |s₂ - t₂|) := by
      rw [hfac]
      calc |(t₁ - s₁) * (t₁ + s₁) + (t₂ - s₂) * (t₂ + s₂)|
          ≤ |(t₁ - s₁) * (t₁ + s₁)| + |(t₂ - s₂) * (t₂ + s₂)| := abs_add_le _ _
        _ = |s₁ - t₁| * |t₁ + s₁| + |s₂ - t₂| * |t₂ + s₂| := by rw [abs_mul, abs_mul, abs_sub_comm t₁, abs_sub_comm t₂]
        _ ≤ |s₁ - t₁| * (d₂ + d₁) + |s₂ - t₂| * (d₂ + d₁) := by
            nlinarith [abs_nonneg (s₁ - t₁), abs_nonneg (s₂ - t₂), hsum1, hsum2]
        _ = (d₂ + d₁) * (|s₁ - t₁| + |s₂ - t₂|) := by ring
    rw [abs_mul, abs_of_pos (by linarith : 0 < d₂ + d₁)] at hprod_le
    have hcancel : |d₂ - d₁| ≤ |s₁ - t₁| + |s₂ - t₂| := by nlinarith
    nlinarith [abs_nonneg (s₁ - t₁), abs_nonneg (s₂ - t₂)]
  have ht1_bound : ‖((d₂ - d₁) / (d₁ * d₂)) • a‖ ≤ 3 * (|s₁ - t₁| + |s₂ - t₂|) := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hd1_pos hd2_pos)]
    have hmul : |d₂ - d₁| * ‖a‖ ≤ (d₂ * (|s₁ - t₁| + |s₂ - t₂|)) * (3 * d₁) :=
      mul_le_mul hdiff_d ha_le (norm_nonneg a) (by positivity)
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hd1_pos hd2_pos)]
    linarith
  have ht2_bound : ‖(1 / d₂) • (a - b)‖ ≤ |s₁ - t₁| + |s₂ - t₂| := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hinv : 1 / d₂ ≤ 1 := by rw [div_le_one hd2_pos]; exact hd2_ge
    calc 1 / d₂ * ‖a - b‖ ≤ 1 * ‖a - b‖ := mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
      _ = ‖a - b‖ := one_mul _
      _ ≤ |s₁ - t₁| + |s₂ - t₂| := hab_le
  calc ‖((d₂ - d₁) / (d₁ * d₂)) • a + (1 / d₂) • (a - b)‖
      ≤ ‖((d₂ - d₁) / (d₁ * d₂)) • a‖ + ‖(1 / d₂) • (a - b)‖ := norm_add_le _ _
    _ ≤ 3 * (|s₁ - t₁| + |s₂ - t₂|) + (|s₁ - t₁| + |s₂ - t₂|) := by linarith
    _ = 4 * (|s₁ - t₁| + |s₂ - t₂|) := by ring

/-- Blow-down map `(r, s̃₁, s̃₂) ↦ Binv *ᵥ (r • sphereChart u* e₁ e₂ (s̃₁ / κ) (s̃₂ / κ))` is
Lipschitz on `ball 0 (κ * ρ)` for any `κ > 0, ρ > 0`. -/
noncomputable def blowDownMap (Binv : Matrix (Fin 3) (Fin 3) ℝ) (u_star e₁ e₂ : Fin 3 → ℝ)
    (κ : ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  Binv *ᵥ (q 0 • sphereChart u_star e₁ e₂ (q 1 / κ) (q 2 / κ))

lemma blowDownMap_lipschitzOn {Binv : Matrix (Fin 3) (Fin 3) ℝ} {u_star e₁ e₂ : Fin 3 → ℝ}
    (hu : dotProduct u_star u_star = 1) (he₁ : dotProduct e₁ e₁ = 1) (he₂ : dotProduct e₂ e₂ = 1)
    (hu1 : dotProduct u_star e₁ = 0) (hu2 : dotProduct u_star e₂ = 0) (h12 : dotProduct e₁ e₂ = 0)
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (blowDownMap Binv u_star e₁ e₂ κ) (ball 0 (κ * ρ)) := by
  let M_B : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, |Binv i j| + 1
  let K_r : ℝ := M_B * (1 + 8 * ρ)
  refine ⟨Real.toNNReal K_r, LipschitzOnWith.of_dist_le_mul fun q₁ hq₁ q₂ hq₂ => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
  unfold blowDownMap
  rw [← mulVec_sub]
  have hB_bound : ∀ v : Fin 3 → ℝ, ‖Binv *ᵥ v‖ ≤ M_B * ‖v‖ := fun v => by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; simp only [mulVec, dotProduct, Real.norm_eq_abs]
    calc |∑ j : Fin 3, Binv i j * v j|
        ≤ ∑ j : Fin 3, |Binv i j| * |v j| := by
          simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun j => Binv i j * v j) Finset.univ
      _ ≤ ∑ j : Fin 3, |Binv i j| * ‖v‖ := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j) (abs_nonneg _)
      _ = (∑ j : Fin 3, |Binv i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ M_B * ‖v‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
          have hle : ∑ j : Fin 3, |Binv i j| ≤ ∑ i' : Fin 3, ∑ j : Fin 3, |Binv i' j| :=
            Finset.single_le_sum (f := fun i' => ∑ j : Fin 3, |Binv i' j|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
          simp only [M_B]; linarith
  let φ₁ := sphereChart u_star e₁ e₂ (q₁ 1 / κ) (q₁ 2 / κ)
  let φ₂ := sphereChart u_star e₁ e₂ (q₂ 1 / κ) (q₂ 2 / κ)
  have hφ₂_norm : ‖φ₂‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro k
    have hu2' := sphereChart_unit hu he₁ he₂ hu1 hu2 h12 (q₂ 1 / κ) (q₂ 2 / κ)
    have hsq : φ₂ k ^ 2 ≤ 1 := by
      have h1 : φ₂ k ^ 2 ≤ ∑ i : Fin 3, φ₂ i ^ 2 :=
        Finset.single_le_sum (f := fun i => φ₂ i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      have h2 : ∑ i : Fin 3, φ₂ i ^ 2 = 1 := by simpa [dotProduct, sq] using hu2'
      linarith
    rw [Real.norm_eq_abs]; exact abs_le_of_sq_le_sq (by linarith) (by norm_num)
  have hq1_0 : |q₁ 0| ≤ κ * ρ := by
    have h1 : ‖q₁‖ < κ * ρ := by simpa [Metric.mem_ball, dist_zero_right] using hq₁
    have h2 : |q₁ 0| ≤ ‖q₁‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm q₁ 0
    linarith
  have hd0 : |q₁ 0 - q₂ 0| ≤ ‖q₁ - q₂‖ := by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (q₁ - q₂) 0
  have hd1 : |q₁ 1 - q₂ 1| ≤ ‖q₁ - q₂‖ := by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (q₁ - q₂) 1
  have hd2 : |q₁ 2 - q₂ 2| ≤ ‖q₁ - q₂‖ := by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (q₁ - q₂) 2
  have hdiff_φ : ‖φ₁ - φ₂‖ ≤ (8 / κ) * ‖q₁ - q₂‖ := by
    have hlip := sphereChart_lipschitz hu he₁ he₂ (q₁ 1 / κ) (q₁ 2 / κ) (q₂ 1 / κ) (q₂ 2 / κ)
    have hs1 : |q₁ 1 / κ - q₂ 1 / κ| ≤ ‖q₁ - q₂‖ / κ := by
      rw [← sub_div, abs_div, abs_of_pos hκ]; exact div_le_div_of_nonneg_right hd1 (le_of_lt hκ)
    have hs2 : |q₁ 2 / κ - q₂ 2 / κ| ≤ ‖q₁ - q₂‖ / κ := by
      rw [← sub_div, abs_div, abs_of_pos hκ]; exact div_le_div_of_nonneg_right hd2 (le_of_lt hκ)
    have hsum : 4 * (|q₁ 1 / κ - q₂ 1 / κ| + |q₁ 2 / κ - q₂ 2 / κ|) ≤ (8 / κ) * ‖q₁ - q₂‖ := by
      have : 4 * (‖q₁ - q₂‖ / κ + ‖q₁ - q₂‖ / κ) = (8 / κ) * ‖q₁ - q₂‖ := by ring
      linarith
    exact le_trans hlip hsum
  have hinner : ‖q₁ 0 • φ₁ - q₂ 0 • φ₂‖ ≤ (1 + 8 * ρ) * ‖q₁ - q₂‖ := by
    have hrew : q₁ 0 • φ₁ - q₂ 0 • φ₂ = (q₁ 0 - q₂ 0) • φ₂ + q₁ 0 • (φ₁ - φ₂) := by
      ext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hrew]
    have h1 : ‖(q₁ 0 - q₂ 0) • φ₂‖ ≤ ‖q₁ - q₂‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |q₁ 0 - q₂ 0| * ‖φ₂‖ ≤ |q₁ 0 - q₂ 0| * 1 := mul_le_mul_of_nonneg_left hφ₂_norm (abs_nonneg _)
        _ = |q₁ 0 - q₂ 0| := mul_one _
        _ ≤ ‖q₁ - q₂‖ := hd0
    have h2 : ‖q₁ 0 • (φ₁ - φ₂)‖ ≤ 8 * ρ * ‖q₁ - q₂‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hmul : |q₁ 0| * ‖φ₁ - φ₂‖ ≤ (κ * ρ) * ((8 / κ) * ‖q₁ - q₂‖) :=
        mul_le_mul hq1_0 hdiff_φ (norm_nonneg _) (by positivity)
      have hsimp : (κ * ρ) * ((8 / κ) * ‖q₁ - q₂‖) = 8 * ρ * ‖q₁ - q₂‖ := by
        field_simp [ne_of_gt hκ]
      linarith
    linarith [norm_add_le ((q₁ 0 - q₂ 0) • φ₂) (q₁ 0 • (φ₁ - φ₂))]
  calc ‖Binv *ᵥ (q₁ 0 • φ₁ - q₂ 0 • φ₂)‖
      ≤ M_B * ‖q₁ 0 • φ₁ - q₂ 0 • φ₂‖ := hB_bound _
    _ ≤ M_B * ((1 + 8 * ρ) * ‖q₁ - q₂‖) := mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = K_r * ‖q₁ - q₂‖ := by simp only [K_r]; ring

/-! ### Part 3: Product-Cubic Blow-Up Structure & Local Rescaled Chart Exclusion Around All 14 Critical Directions -/

/-- Matrix operator norm helper on `Fin 3 → ℝ` (sup-norm). -/
lemma mulVec_norm_le_sum_abs (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    ‖M *ᵥ v‖ ≤ (∑ i : Fin 3, ∑ j : Fin 3, |M i j|) * ‖v‖ := by
  have hnn : 0 ≤ (∑ i : Fin 3, ∑ j : Fin 3, |M i j|) * ‖v‖ :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (norm_nonneg v)
  rw [pi_norm_le_iff_of_nonneg hnn]
  intro i
  simp only [mulVec, dotProduct, Real.norm_eq_abs]
  calc |∑ j : Fin 3, M i j * v j|
      ≤ ∑ j : Fin 3, |M i j| * |v j| := by
        simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun j => M i j * v j) Finset.univ
    _ ≤ ∑ j : Fin 3, |M i j| * ‖v‖ := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ j : Fin 3, |M i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i' : Fin 3, ∑ j : Fin 3, |M i' j|) * ‖v‖ :=
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun i' => ∑ j : Fin 3, |M i' j|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
          (norm_nonneg v)

lemma dotProduct_abs_le_three_mul_norm (a b : Fin 3 → ℝ) :
    |dotProduct a b| ≤ 3 * ‖a‖ * ‖b‖ := by
  simp only [dotProduct, Fin.sum_univ_three]
  have ha0 : |a 0| ≤ ‖a‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm a 0
  have ha1 : |a 1| ≤ ‖a‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm a 1
  have ha2 : |a 2| ≤ ‖a‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm a 2
  have hb0 : |b 0| ≤ ‖b‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm b 0
  have hb1 : |b 1| ≤ ‖b‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm b 1
  have hb2 : |b 2| ≤ ‖b‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm b 2
  calc |a 0 * b 0 + a 1 * b 1 + a 2 * b 2|
      ≤ |a 0 * b 0 + a 1 * b 1| + |a 2 * b 2| := abs_add_le _ _
    _ ≤ |a 0 * b 0| + |a 1 * b 1| + |a 2 * b 2| := by linarith [abs_add_le (a 0 * b 0) (a 1 * b 1)]
    _ = |a 0| * |b 0| + |a 1| * |b 1| + |a 2| * |b 2| := by rw [abs_mul, abs_mul, abs_mul]
    _ ≤ ‖a‖ * ‖b‖ + ‖a‖ * ‖b‖ + ‖a‖ * ‖b‖ := by
        nlinarith [abs_nonneg (a 0), abs_nonneg (a 1), abs_nonneg (a 2),
          abs_nonneg (b 0), abs_nonneg (b 1), abs_nonneg (b 2), norm_nonneg a, norm_nonneg b]
    _ = 3 * ‖a‖ * ‖b‖ := by ring

/-- Exact symmetric Hessian matrix of `prodCubic(ω) = ω₀ ω₁ ω₂`. -/
def hessProdCubicMat (ω : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, ω 2, ω 1], ![ω 2, 0, ω 0], ![ω 1, ω 0, 0]]

lemma hessProdCubicMat_isSymm (ω : Fin 3 → ℝ) : (hessProdCubicMat ω).IsSymm := by
  ext i j
  rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl <;>
  rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j with rfl | rfl | rfl <;>
  rfl

lemma hessProdCubicMat_quad (ω v : Fin 3 → ℝ) :
    dotProduct v (hessProdCubicMat ω *ᵥ v) = hessProdCubicQuad ω v := by
  simp [dotProduct, mulVec, hessProdCubicMat, hessProdCubicQuad, Fin.sum_univ_three]; ring

lemma gradProdCubic_add (ω h : Fin 3 → ℝ) :
    gradProdCubic (ω + h) = gradProdCubic ω + hessProdCubicMat ω *ᵥ h + gradProdCubic h := by
  ext i
  rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl <;>
    (simp only [Pi.add_apply, gradProdCubic, hessProdCubicMat, mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons];
     ring)

lemma gradProdCubic_smul (c : ℝ) (ω : Fin 3 → ℝ) :
    gradProdCubic (c • ω) = (c ^ 2) • gradProdCubic ω := by
  ext i; fin_cases i <;> simp [gradProdCubic] <;> ring

lemma prodCubic_smul (c : ℝ) (ω : Fin 3 → ℝ) :
    prodCubic (c • ω) = c ^ 3 * prodCubic ω := by
  simp [prodCubic]; ring

lemma dot_gradProdCubic_self (ω : Fin 3 → ℝ) :
    dotProduct ω (gradProdCubic ω) = 3 * prodCubic ω := by
  simp [dotProduct, gradProdCubic, prodCubic, Fin.sum_univ_three]; ring

lemma inv_sqrt_one_add_sq_lip {ρ s₁ s₂ t₁ t₂ : ℝ} (hρ : 0 ≤ ρ)
    (hs1 : |s₁| ≤ ρ) (hs2 : |s₂| ≤ ρ) (ht1 : |t₁| ≤ ρ) (ht2 : |t₂| ≤ ρ) :
    |1 / Real.sqrt (1 + s₁ ^ 2 + s₂ ^ 2) - 1 / Real.sqrt (1 + t₁ ^ 2 + t₂ ^ 2)| ≤
      ρ * (|s₁ - t₁| + |s₂ - t₂|) := by
  let d₁ := Real.sqrt (1 + s₁ ^ 2 + s₂ ^ 2)
  let d₂ := Real.sqrt (1 + t₁ ^ 2 + t₂ ^ 2)
  have hd1 : 1 ≤ d₁ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s₁, sq_nonneg s₂])
  have hd2 : 1 ≤ d₂ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t₁, sq_nonneg t₂])
  have hden_pos : 0 < d₁ * d₂ * (d₁ + d₂) := by positivity
  have h12 : 1 ≤ d₁ * d₂ := by nlinarith
  have hden_ge2 : 2 ≤ d₁ * d₂ * (d₁ + d₂) := by nlinarith
  have hsq : d₂ ^ 2 - d₁ ^ 2 = (t₁ - s₁) * (t₁ + s₁) + (t₂ - s₂) * (t₂ + s₂) := by
    simp only [d₁, d₂]; rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
  have hid : 1 / d₁ - 1 / d₂ = ((t₁ - s₁) * (t₁ + s₁) + (t₂ - s₂) * (t₂ + s₂)) / (d₁ * d₂ * (d₁ + d₂)) := by
    have h1 : d₁ ≠ 0 := by linarith
    have h2 : d₂ ≠ 0 := by linarith
    have h3 : d₁ + d₂ ≠ 0 := by linarith
    field_simp [h1, h2, h3]; linarith
  change |1 / d₁ - 1 / d₂| ≤ ρ * (|s₁ - t₁| + |s₂ - t₂|)
  rw [hid, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  have hnum : |(t₁ - s₁) * (t₁ + s₁) + (t₂ - s₂) * (t₂ + s₂)| ≤ 2 * ρ * (|s₁ - t₁| + |s₂ - t₂|) := by
    have hsum1 : |t₁ + s₁| ≤ 2 * ρ := le_trans (abs_add_le _ _) (by linarith)
    have hsum2 : |t₂ + s₂| ≤ 2 * ρ := le_trans (abs_add_le _ _) (by linarith)
    calc |(t₁ - s₁) * (t₁ + s₁) + (t₂ - s₂) * (t₂ + s₂)|
        ≤ |(t₁ - s₁) * (t₁ + s₁)| + |(t₂ - s₂) * (t₂ + s₂)| := abs_add_le _ _
      _ = |s₁ - t₁| * |t₁ + s₁| + |s₂ - t₂| * |t₂ + s₂| := by
          rw [abs_mul, abs_mul, abs_sub_comm t₁, abs_sub_comm t₂]
      _ ≤ |s₁ - t₁| * (2 * ρ) + |s₂ - t₂| * (2 * ρ) := by
          nlinarith [abs_nonneg (s₁ - t₁), abs_nonneg (s₂ - t₂), hsum1, hsum2]
      _ = 2 * ρ * (|s₁ - t₁| + |s₂ - t₂|) := by ring
  have hnonneg : 0 ≤ ρ * (|s₁ - t₁| + |s₂ - t₂|) := mul_nonneg hρ (add_nonneg (abs_nonneg _) (abs_nonneg _))
  nlinarith

lemma inv_sqrt_cube_lip {ρ s₁ s₂ t₁ t₂ : ℝ} (hρ : 0 ≤ ρ)
    (hs1 : |s₁| ≤ ρ) (hs2 : |s₂| ≤ ρ) (ht1 : |t₁| ≤ ρ) (ht2 : |t₂| ≤ ρ) :
    |(1 / Real.sqrt (1 + s₁ ^ 2 + s₂ ^ 2)) ^ 3 - (1 / Real.sqrt (1 + t₁ ^ 2 + t₂ ^ 2)) ^ 3| ≤
      3 * ρ * (|s₁ - t₁| + |s₂ - t₂|) := by
  let a := 1 / Real.sqrt (1 + s₁ ^ 2 + s₂ ^ 2)
  let b := 1 / Real.sqrt (1 + t₁ ^ 2 + t₂ ^ 2)
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have ha1 : a ≤ 1 := by
    dsimp only [a]; rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
    have : (1 : ℝ) ≤ 1 + s₁ ^ 2 + s₂ ^ 2 := by linarith [sq_nonneg s₁, sq_nonneg s₂]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + s₁ ^ 2 + s₂ ^ 2) := Real.sqrt_le_sqrt this
  have hb1 : b ≤ 1 := by
    dsimp only [b]; rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
    have : (1 : ℝ) ≤ 1 + t₁ ^ 2 + t₂ ^ 2 := by linarith [sq_nonneg t₁, sq_nonneg t₂]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + t₁ ^ 2 + t₂ ^ 2) := Real.sqrt_le_sqrt this
  have hfac : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  change |a ^ 3 - b ^ 3| ≤ 3 * ρ * (|s₁ - t₁| + |s₂ - t₂|)
  rw [hfac, abs_mul, abs_of_nonneg (by nlinarith : 0 ≤ a ^ 2 + a * b + b ^ 2)]
  have h1 := inv_sqrt_one_add_sq_lip hρ hs1 hs2 ht1 ht2
  have hsum : a ^ 2 + a * b + b ^ 2 ≤ 3 := by nlinarith
  have hmul := mul_le_mul h1 hsum (by nlinarith) (mul_nonneg hρ (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  linarith [show ρ * (|s₁ - t₁| + |s₂ - t₂|) * 3 = 3 * ρ * (|s₁ - t₁| + |s₂ - t₂|) by ring]

lemma quad2_lip_bound (a b c : ℝ) {ρ s₁ s₂ t₁ t₂ : ℝ}
    (hs1 : |s₁| ≤ ρ) (hs2 : |s₂| ≤ ρ) (ht1 : |t₁| ≤ ρ) (ht2 : |t₂| ≤ ρ) :
    |(a * s₁ ^ 2 + b * s₁ * s₂ + c * s₂ ^ 2) - (a * t₁ ^ 2 + b * t₁ * t₂ + c * t₂ ^ 2)| ≤
      (2 * |a| + |b| + 2 * |c|) * ρ * (|s₁ - t₁| + |s₂ - t₂|) := by
  have hρ : 0 ≤ ρ := le_trans (abs_nonneg s₁) hs1
  have hrew : (a * s₁ ^ 2 + b * s₁ * s₂ + c * s₂ ^ 2) - (a * t₁ ^ 2 + b * t₁ * t₂ + c * t₂ ^ 2) =
      a * (s₁ - t₁) * (s₁ + t₁) + b * (s₁ - t₁) * s₂ + b * t₁ * (s₂ - t₂) + c * (s₂ - t₂) * (s₂ + t₂) := by ring
  rw [hrew]
  have h1 : |a * (s₁ - t₁) * (s₁ + t₁)| ≤ 2 * |a| * ρ * |s₁ - t₁| := by
    rw [abs_mul, abs_mul]
    have hs : |s₁ + t₁| ≤ 2 * ρ := le_trans (abs_add_le _ _) (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hs (mul_nonneg (abs_nonneg a) (abs_nonneg (s₁ - t₁)))
    linarith [show |a| * |s₁ - t₁| * (2 * ρ) = 2 * |a| * ρ * |s₁ - t₁| by ring]
  have h2 : |b * (s₁ - t₁) * s₂| ≤ |b| * ρ * |s₁ - t₁| := by
    rw [abs_mul, abs_mul]
    have hmul := mul_le_mul_of_nonneg_left hs2 (mul_nonneg (abs_nonneg b) (abs_nonneg (s₁ - t₁)))
    linarith [show |b| * |s₁ - t₁| * ρ = |b| * ρ * |s₁ - t₁| by ring]
  have h3 : |b * t₁ * (s₂ - t₂)| ≤ |b| * ρ * |s₂ - t₂| := by
    rw [abs_mul, abs_mul]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht1 (abs_nonneg b)) (abs_nonneg (s₂ - t₂))
    exact hmul
  have h4 : |c * (s₂ - t₂) * (s₂ + t₂)| ≤ 2 * |c| * ρ * |s₂ - t₂| := by
    rw [abs_mul, abs_mul]
    have hs : |s₂ + t₂| ≤ 2 * ρ := le_trans (abs_add_le _ _) (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hs (mul_nonneg (abs_nonneg c) (abs_nonneg (s₂ - t₂)))
    linarith [show |c| * |s₂ - t₂| * (2 * ρ) = 2 * |c| * ρ * |s₂ - t₂| by ring]
  have htri : |a * (s₁ - t₁) * (s₁ + t₁) + b * (s₁ - t₁) * s₂ + b * t₁ * (s₂ - t₂) + c * (s₂ - t₂) * (s₂ + t₂)| ≤
      |a * (s₁ - t₁) * (s₁ + t₁)| + |b * (s₁ - t₁) * s₂| + |b * t₁ * (s₂ - t₂)| + |c * (s₂ - t₂) * (s₂ + t₂)| := by
    linarith [abs_add_le (a * (s₁ - t₁) * (s₁ + t₁) + b * (s₁ - t₁) * s₂ + b * t₁ * (s₂ - t₂)) (c * (s₂ - t₂) * (s₂ + t₂)),
      abs_add_le (a * (s₁ - t₁) * (s₁ + t₁) + b * (s₁ - t₁) * s₂) (b * t₁ * (s₂ - t₂)),
      abs_add_le (a * (s₁ - t₁) * (s₁ + t₁)) (b * (s₁ - t₁) * s₂)]
  have h_nn1 : 0 ≤ |a| * ρ * |s₂ - t₂| := by positivity
  have h_nn2 : 0 ≤ |c| * ρ * |s₁ - t₁| := by positivity
  linarith [show (2 * |a| + |b| + 2 * |c|) * ρ * (|s₁ - t₁| + |s₂ - t₂|) =
    (2 * |a| * ρ * |s₁ - t₁| + |b| * ρ * |s₁ - t₁| + |b| * ρ * |s₂ - t₂| + 2 * |c| * ρ * |s₂ - t₂|) +
    2 * (|a| * ρ * |s₂ - t₂|) + 2 * (|c| * ρ * |s₁ - t₁|) by ring]

lemma cubic2_lip_bound (a b c d : ℝ) {ρ s₁ s₂ t₁ t₂ : ℝ}
    (hs1 : |s₁| ≤ ρ) (hs2 : |s₂| ≤ ρ) (ht1 : |t₁| ≤ ρ) (ht2 : |t₂| ≤ ρ) :
    |(a * s₁ ^ 3 + b * s₁ ^ 2 * s₂ + c * s₁ * s₂ ^ 2 + d * s₂ ^ 3) -
      (a * t₁ ^ 3 + b * t₁ ^ 2 * t₂ + c * t₁ * t₂ ^ 2 + d * t₂ ^ 3)| ≤
      (3 * |a| + 3 * |b| + 3 * |c| + 3 * |d|) * ρ ^ 2 * (|s₁ - t₁| + |s₂ - t₂|) := by
  have hρ : 0 ≤ ρ := le_trans (abs_nonneg s₁) hs1
  have hrew : (a * s₁ ^ 3 + b * s₁ ^ 2 * s₂ + c * s₁ * s₂ ^ 2 + d * s₂ ^ 3) -
      (a * t₁ ^ 3 + b * t₁ ^ 2 * t₂ + c * t₁ * t₂ ^ 2 + d * t₂ ^ 3) =
      a * (s₁ - t₁) * (s₁ ^ 2 + s₁ * t₁ + t₁ ^ 2) +
      b * (s₁ - t₁) * (s₁ + t₁) * s₂ + b * t₁ ^ 2 * (s₂ - t₂) +
      c * (s₁ - t₁) * s₂ ^ 2 + c * t₁ * (s₂ - t₂) * (s₂ + t₂) +
      d * (s₂ - t₂) * (s₂ ^ 2 + s₂ * t₂ + t₂ ^ 2) := by ring
  rw [hrew]
  have hs1sq : |s₁ ^ 2| ≤ ρ ^ 2 := by rw [abs_pow]; nlinarith [abs_nonneg s₁]
  have ht1sq : |t₁ ^ 2| ≤ ρ ^ 2 := by rw [abs_pow]; nlinarith [abs_nonneg t₁]
  have hs2sq : |s₂ ^ 2| ≤ ρ ^ 2 := by rw [abs_pow]; nlinarith [abs_nonneg s₂]
  have ht2sq : |t₂ ^ 2| ≤ ρ ^ 2 := by rw [abs_pow]; nlinarith [abs_nonneg t₂]
  have hst1 : |s₁ * t₁| ≤ ρ ^ 2 := by rw [abs_mul]; nlinarith [abs_nonneg s₁, abs_nonneg t₁]
  have hst2 : |s₂ * t₂| ≤ ρ ^ 2 := by rw [abs_mul]; nlinarith [abs_nonneg s₂, abs_nonneg t₂]
  have h1 : |a * (s₁ - t₁) * (s₁ ^ 2 + s₁ * t₁ + t₁ ^ 2)| ≤ 3 * |a| * ρ ^ 2 * |s₁ - t₁| := by
    rw [abs_mul, abs_mul]
    have hq : |s₁ ^ 2 + s₁ * t₁ + t₁ ^ 2| ≤ 3 * ρ ^ 2 := by
      linarith [abs_add_le (s₁ ^ 2 + s₁ * t₁) (t₁ ^ 2), abs_add_le (s₁ ^ 2) (s₁ * t₁)]
    have hmul := mul_le_mul_of_nonneg_left hq (mul_nonneg (abs_nonneg a) (abs_nonneg (s₁ - t₁)))
    linarith [show |a| * |s₁ - t₁| * (3 * ρ ^ 2) = 3 * |a| * ρ ^ 2 * |s₁ - t₁| by ring]
  have h2 : |b * (s₁ - t₁) * (s₁ + t₁) * s₂| ≤ 2 * |b| * ρ ^ 2 * |s₁ - t₁| := by
    rw [abs_mul, abs_mul, abs_mul]
    have hq : |s₁ + t₁| * |s₂| ≤ 2 * ρ ^ 2 := by
      have hs : |s₁ + t₁| ≤ 2 * ρ := le_trans (abs_add_le _ _) (by linarith)
      nlinarith [abs_nonneg (s₁ + t₁), abs_nonneg s₂]
    have hmul := mul_le_mul_of_nonneg_left hq (mul_nonneg (abs_nonneg b) (abs_nonneg (s₁ - t₁)))
    linarith [show |b| * |s₁ - t₁| * |s₁ + t₁| * |s₂| = |b| * |s₁ - t₁| * (|s₁ + t₁| * |s₂|) by ring,
      show |b| * |s₁ - t₁| * (2 * ρ ^ 2) = 2 * |b| * ρ ^ 2 * |s₁ - t₁| by ring]
  have h3 : |b * t₁ ^ 2 * (s₂ - t₂)| ≤ |b| * ρ ^ 2 * |s₂ - t₂| := by
    rw [abs_mul, abs_mul]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht1sq (abs_nonneg b)) (abs_nonneg (s₂ - t₂))
    exact hmul
  have h4 : |c * (s₁ - t₁) * s₂ ^ 2| ≤ |c| * ρ ^ 2 * |s₁ - t₁| := by
    rw [abs_mul, abs_mul]
    have hmul := mul_le_mul_of_nonneg_left hs2sq (mul_nonneg (abs_nonneg c) (abs_nonneg (s₁ - t₁)))
    linarith [show |c| * |s₁ - t₁| * ρ ^ 2 = |c| * ρ ^ 2 * |s₁ - t₁| by ring]
  have h5 : |c * t₁ * (s₂ - t₂) * (s₂ + t₂)| ≤ 2 * |c| * ρ ^ 2 * |s₂ - t₂| := by
    rw [abs_mul, abs_mul, abs_mul]
    have hq : |t₁| * |s₂ + t₂| ≤ 2 * ρ ^ 2 := by
      have hs : |s₂ + t₂| ≤ 2 * ρ := le_trans (abs_add_le _ _) (by linarith)
      nlinarith [abs_nonneg t₁, abs_nonneg (s₂ + t₂)]
    have hmul := mul_le_mul_of_nonneg_left hq (mul_nonneg (abs_nonneg c) (abs_nonneg (s₂ - t₂)))
    linarith [show |c| * |t₁| * |s₂ - t₂| * |s₂ + t₂| = |c| * |s₂ - t₂| * (|t₁| * |s₂ + t₂|) by ring,
      show |c| * |s₂ - t₂| * (2 * ρ ^ 2) = 2 * |c| * ρ ^ 2 * |s₂ - t₂| by ring]
  have h6 : |d * (s₂ - t₂) * (s₂ ^ 2 + s₂ * t₂ + t₂ ^ 2)| ≤ 3 * |d| * ρ ^ 2 * |s₂ - t₂| := by
    rw [abs_mul, abs_mul]
    have hq : |s₂ ^ 2 + s₂ * t₂ + t₂ ^ 2| ≤ 3 * ρ ^ 2 := by
      linarith [abs_add_le (s₂ ^ 2 + s₂ * t₂) (t₂ ^ 2), abs_add_le (s₂ ^ 2) (s₂ * t₂)]
    have hmul := mul_le_mul_of_nonneg_left hq (mul_nonneg (abs_nonneg d) (abs_nonneg (s₂ - t₂)))
    linarith [show |d| * |s₂ - t₂| * (3 * ρ ^ 2) = 3 * |d| * ρ ^ 2 * |s₂ - t₂| by ring]
  have htri : ∀ x₁ x₂ x₃ x₄ x₅ x₆ : ℝ,
      |x₁ + x₂ + x₃ + x₄ + x₅ + x₆| ≤ |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| := fun x₁ x₂ x₃ x₄ x₅ x₆ => by
    linarith [abs_add_le (x₁ + x₂ + x₃ + x₄ + x₅) x₆, abs_add_le (x₁ + x₂ + x₃ + x₄) x₅,
      abs_add_le (x₁ + x₂ + x₃) x₄, abs_add_le (x₁ + x₂) x₃, abs_add_le x₁ x₂]
  have hsum := htri
    (a * (s₁ - t₁) * (s₁ ^ 2 + s₁ * t₁ + t₁ ^ 2))
    (b * (s₁ - t₁) * (s₁ + t₁) * s₂)
    (b * t₁ ^ 2 * (s₂ - t₂))
    (c * (s₁ - t₁) * s₂ ^ 2)
    (c * t₁ * (s₂ - t₂) * (s₂ + t₂))
    (d * (s₂ - t₂) * (s₂ ^ 2 + s₂ * t₂ + t₂ ^ 2))
  have hnn1 : 0 ≤ |a| * ρ ^ 2 * |s₂ - t₂| := by positivity
  have hnn2 : 0 ≤ |b| * ρ ^ 2 * |s₁ - t₁| := by positivity
  have hnn3 : 0 ≤ |b| * ρ ^ 2 * |s₂ - t₂| := by positivity
  have hnn4 : 0 ≤ |c| * ρ ^ 2 * |s₁ - t₁| := by positivity
  have hnn5 : 0 ≤ |c| * ρ ^ 2 * |s₂ - t₂| := by positivity
  have hnn6 : 0 ≤ |d| * ρ ^ 2 * |s₁ - t₁| := by positivity
  linarith [show (3 * |a| + 3 * |b| + 3 * |c| + 3 * |d|) * ρ ^ 2 * (|s₁ - t₁| + |s₂ - t₂|) =
    (3 * |a| * ρ ^ 2 * |s₁ - t₁| + 2 * |b| * ρ ^ 2 * |s₁ - t₁| + |b| * ρ ^ 2 * |s₂ - t₂| +
     |c| * ρ ^ 2 * |s₁ - t₁| + 2 * |c| * ρ ^ 2 * |s₂ - t₂| + 3 * |d| * ρ ^ 2 * |s₂ - t₂|) +
    3 * (|a| * ρ ^ 2 * |s₂ - t₂|) + (|b| * ρ ^ 2 * |s₁ - t₁|) + 2 * (|b| * ρ ^ 2 * |s₂ - t₂|) +
    2 * (|c| * ρ ^ 2 * |s₁ - t₁|) + (|c| * ρ ^ 2 * |s₂ - t₂|) + 3 * (|d| * ρ ^ 2 * |s₁ - t₁|) by ring]

/-- A 3D vector field `F : (Fin 3 → ℝ) → (Fin 3 → ℝ)` having the product-cubic blow-up expansion
at `0` with respect to a symmetric positive-definite `3 × 3` matrix `W` (`S = W⁻¹`):
  `F (r • ω) = (r ^ 2) • (-S *ᵥ gradProdCubic ω + r • rem r ω)`
for `0 ≤ r < r₀` and `ω ∈ E_W = { ω | ω ⬝ᵥ (W *ᵥ ω) = 1 }`, with `rem` bounded and Lipschitz
on `[0, r₀) × E_W`, and `F` Lipschitz on the ellipsoid ball `{ x | x ⬝ᵥ (W *ᵥ x) < r₀ ^ 2 }`. -/
structure ProductCubicBlowUp (W : Matrix (Fin 3) (Fin 3) ℝ) (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) where
  hW : IsSymmPosDef3 W
  r₀ : ℝ
  hr₀ : 0 < r₀
  rem : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)
  M_rem : ℝ
  hM_rem : 0 ≤ M_rem
  L_rem : ℝ
  hL_rem : 0 ≤ L_rem
  hF_lip : ∃ L : ℝ≥0, LipschitzOnWith L F { x : Fin 3 → ℝ | dotProduct x (W *ᵥ x) < r₀ ^ 2 }
  hF_eq : ∀ {r : ℝ} {ω : Fin 3 → ℝ}, 0 ≤ r → r < r₀ → dotProduct ω (W *ᵥ ω) = 1 →
    F (r • ω) = (r ^ 2) • (-(mkSPD3Root hW).S *ᵥ gradProdCubic ω + r • rem r ω)
  hrem_bound : ∀ {r : ℝ} {ω : Fin 3 → ℝ}, 0 ≤ r → r < r₀ → dotProduct ω (W *ᵥ ω) = 1 →
    ‖rem r ω‖ ≤ M_rem
  hrem_lip : ∀ {r₁ r₂ : ℝ} {ω₁ ω₂ : Fin 3 → ℝ},
    0 ≤ r₁ → r₁ < r₀ → 0 ≤ r₂ → r₂ < r₀ →
    dotProduct ω₁ (W *ᵥ ω₁) = 1 → dotProduct ω₂ (W *ᵥ ω₂) = 1 →
    ‖rem r₁ ω₁ - rem r₂ ω₂‖ ≤ L_rem * (|r₁ - r₂| + ‖ω₁ - ω₂‖)

/-- Symmetric `3 × 3` linearization matrix `A_crit` of the blown-up flow in chart coordinates
`(r, s̃₁, s̃₂)` at a critical direction `ω*` with `W`-orthonormal tangent frame `(v₁, v₂)`. -/
def critLinMat (ω_star v₁ v₂ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let H := hessProdCubicMat ω_star
  let P := prodCubic ω_star
  ![![-3 * P, 0, 0],
    ![0, -(dotProduct v₁ (H *ᵥ v₁)) + 3 * P, -(dotProduct v₁ (H *ᵥ v₂))],
    ![0, -(dotProduct v₂ (H *ᵥ v₁)), -(dotProduct v₂ (H *ᵥ v₂)) + 3 * P]]

lemma critLinMat_isSymm (ω_star v₁ v₂ : Fin 3 → ℝ) : (critLinMat ω_star v₁ v₂).IsSymm := by
  have h12 : dotProduct v₁ (hessProdCubicMat ω_star *ᵥ v₂) =
      dotProduct v₂ (hessProdCubicMat ω_star *ᵥ v₁) :=
    symm_bilin_comm (hessProdCubicMat_isSymm ω_star) v₁ v₂
  ext i j
  rw [Matrix.transpose_apply]
  rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl <;>
  rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j with rfl | rfl | rfl <;>
  simp only [critLinMat, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h12]

/-- At EVERY one of the 14 critical directions `ω*` of `P` on `E_W`, the symmetric `3 × 3`
linearization matrix `critLinMat ω* v₁ v₂` has a strictly positive quadratic direction! -/
lemma critLinMat_has_pos_dir {W : Matrix (Fin 3) (Fin 3) ℝ} (hW : IsSymmPosDef3 W)
    {ω_star u_star e₁ e₂ : Fin 3 → ℝ} (hcrit : IsEllipsoidCrit W ω_star)
    (hu_eq : u_star = (mkSPD3Root hW).B *ᵥ ω_star)
    (hu : dotProduct u_star u_star = 1) (he₁ : dotProduct e₁ e₁ = 1) (he₂ : dotProduct e₂ e₂ = 1)
    (hu1 : dotProduct u_star e₁ = 0) (hu2 : dotProduct u_star e₂ = 0) (h12 : dotProduct e₁ e₂ = 0) :
    ∃ z : Fin 3 → ℝ,
      0 < dotProduct z (critLinMat ω_star ((mkSPD3Root hW).Binv *ᵥ e₁) ((mkSPD3Root hW).Binv *ᵥ e₂) *ᵥ z) := by
  let R := mkSPD3Root hW
  let v₁ := R.Binv *ᵥ e₁
  let v₂ := R.Binv *ᵥ e₂
  rcases (ellipsoid_crit_finite_14 hW).2 ω_star hcrit with ⟨v, hv_ne, htan, hneg⟩ | hrad_pos
  · -- Angular instability: expand `R.B *ᵥ v` in the orthonormal basis `(u*, e₁, e₂)`.
    let y := R.B *ᵥ v
    have hy_orth : dotProduct y u_star = 0 := by
      rw [hu_eq]; dsimp only [y]; rw [R.dot_B, symm_bilin_comm hW.1 v ω_star]; exact htan
    have hy_exp := orthonormal3_expand hu he₁ he₂ hu1 hu2 h12 y
    rw [hy_orth, zero_smul, zero_add] at hy_exp
    let a₁ := dotProduct y e₁
    let a₂ := dotProduct y e₂
    have hv_exp : v = a₁ • v₁ + a₂ • v₂ := by
      calc v = R.Binv *ᵥ y := by dsimp only [y]; rw [mulVec_mulVec, R.hBinv_B, one_mulVec]
        _ = R.Binv *ᵥ (a₁ • e₁ + a₂ • e₂) := by rw [← hy_exp]
        _ = a₁ • v₁ + a₂ • v₂ := by rw [mulVec_add, mulVec_smul, mulVec_smul]
    have hvWv : dotProduct v (W *ᵥ v) = a₁ ^ 2 + a₂ ^ 2 := by
      rw [← R.dot_B]
      change dotProduct y y = a₁ ^ 2 + a₂ ^ 2
      conv_lhs => rw [hy_exp]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        he₁, he₂, h12, dotProduct_comm e₂ e₁]
      ring
    let z : Fin 3 → ℝ := ![0, a₁, a₂]
    refine ⟨z, ?_⟩
    have hH_symm := hessProdCubicMat_isSymm ω_star
    have hquad_v : hessProdCubicQuad ω_star v =
        a₁ ^ 2 * dotProduct v₁ (hessProdCubicMat ω_star *ᵥ v₁) +
        2 * a₁ * a₂ * dotProduct v₁ (hessProdCubicMat ω_star *ᵥ v₂) +
        a₂ ^ 2 * dotProduct v₂ (hessProdCubicMat ω_star *ᵥ v₂) := by
      rw [← hessProdCubicMat_quad, hv_exp]
      rw [mulVec_add, mulVec_smul, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        symm_bilin_comm hH_symm v₂ v₁]
      simp only [smul_eq_mul]; ring
    have hz_val : dotProduct z (critLinMat ω_star v₁ v₂ *ᵥ z) =
        -(hessProdCubicQuad ω_star v - 3 * prodCubic ω_star * dotProduct v (W *ᵥ v)) := by
      have hcomm := symm_bilin_comm hH_symm v₁ v₂
      have hlhs : dotProduct z (critLinMat ω_star v₁ v₂ *ᵥ z) =
          a₁ ^ 2 * (-(dotProduct v₁ (hessProdCubicMat ω_star *ᵥ v₁)) + 3 * prodCubic ω_star) -
          2 * a₁ * a₂ * dotProduct v₁ (hessProdCubicMat ω_star *ᵥ v₂) +
          a₂ ^ 2 * (-(dotProduct v₂ (hessProdCubicMat ω_star *ᵥ v₂)) + 3 * prodCubic ω_star) := by
        simp only [z, critLinMat, dotProduct, mulVec, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        have hc : v₂ 0 * (hessProdCubicMat ω_star 0 0 * v₁ 0 + hessProdCubicMat ω_star 0 1 * v₁ 1 +
            hessProdCubicMat ω_star 0 2 * v₁ 2) +
            v₂ 1 * (hessProdCubicMat ω_star 1 0 * v₁ 0 + hessProdCubicMat ω_star 1 1 * v₁ 1 +
            hessProdCubicMat ω_star 1 2 * v₁ 2) +
            v₂ 2 * (hessProdCubicMat ω_star 2 0 * v₁ 0 + hessProdCubicMat ω_star 2 1 * v₁ 1 +
            hessProdCubicMat ω_star 2 2 * v₁ 2) =
            v₁ 0 * (hessProdCubicMat ω_star 0 0 * v₂ 0 + hessProdCubicMat ω_star 0 1 * v₂ 1 +
            hessProdCubicMat ω_star 0 2 * v₂ 2) +
            v₁ 1 * (hessProdCubicMat ω_star 1 0 * v₂ 0 + hessProdCubicMat ω_star 1 1 * v₂ 1 +
            hessProdCubicMat ω_star 1 2 * v₂ 2) +
            v₁ 2 * (hessProdCubicMat ω_star 2 0 * v₂ 0 + hessProdCubicMat ω_star 2 1 * v₂ 1 +
            hessProdCubicMat ω_star 2 2 * v₂ 2) := by
          simpa [dotProduct, mulVec, Fin.sum_univ_three] using hcomm.symm
        rw [hc]; ring
      rw [hlhs, hquad_v, hvWv]; ring
    linarith
  · -- Radial instability: `0 < -3 * prodCubic ω*`, pick `z = ![1, 0, 0]`.
    refine ⟨![1, 0, 0], ?_⟩
    simp [critLinMat, dotProduct, mulVec, Fin.sum_univ_three]
    linarith

/-- Rescaled chart vector field `chartField` on `Fin 3 → ℝ` for coordinates `q = (r, s̃₁, s̃₂)`
where `s_k = s̃_k / κ` (`κ > 0`), using `rem (max r 0) (ω(s))` so it is well-defined and
uniformly Lipschitz-close to `critLinMat` on the full symmetric ball `ball 0 (κ * ρ)`! -/
noncomputable def chartField {W : Matrix (Fin 3) (Fin 3) ℝ} {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (B : ProductCubicBlowUp W F) (u_star e₁ e₂ : Fin 3 → ℝ) (κ : ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let R := mkSPD3Root B.hW
  let r := q 0
  let s₁ := q 1 / κ
  let s₂ := q 2 / κ
  let D := Real.sqrt (1 + s₁ ^ 2 + s₂ ^ 2)
  let u := sphereChart u_star e₁ e₂ s₁ s₂
  let ω := R.Binv *ᵥ u
  let g := -R.Binv *ᵥ gradProdCubic ω + r • (R.B *ᵥ B.rem (max r 0) ω)
  ![r * dotProduct u g,
    κ * D * (dotProduct g e₁ - s₁ * dotProduct g u_star),
    κ * D * (dotProduct g e₂ - s₂ * dotProduct g u_star)]


lemma unit_norm_le_one {v : Fin 3 → ℝ} (hv : dotProduct v v = 1) : ‖v‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro k
  have hsq : v k ^ 2 ≤ 1 := by
    have h1 : v k ^ 2 ≤ ∑ i : Fin 3, v i ^ 2 :=
      Finset.single_le_sum (f := fun i => v i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    have h2 : ∑ i : Fin 3, v i ^ 2 = 1 := by simpa [dotProduct, sq] using hv
    linarith
  rw [Real.norm_eq_abs]; exact abs_le_of_sq_le_sq (by linarith) (by norm_num)

lemma sphereChart_swap (u_star e₁ e₂ : Fin 3 → ℝ) (s₁ s₂ : ℝ) :
    sphereChart u_star e₁ e₂ s₁ s₂ = sphereChart u_star e₂ e₁ s₂ s₁ := by
  unfold sphereChart
  have h1 : 1 + s₁ ^ 2 + s₂ ^ 2 = 1 + s₂ ^ 2 + s₁ ^ 2 := by ring
  have h2 : u_star + s₁ • e₁ + s₂ • e₂ = u_star + s₂ • e₂ + s₁ • e₁ := by abel
  rw [h1, h2]

/-- Shared bounds on the blow-up remainder vector `E(r, s) = R.B *ᵥ B.rem (max r 0) (R.Binv *ᵥ sphereChart s)`
on `ball 0 (κ * ρ)` (`0 < κ ≤ 1`, `0 < ρ ≤ 1/2`, `κ * ρ < B.r₀`). -/
lemma chartRem_bounds {W : Matrix (Fin 3) (Fin 3) ℝ} {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (B : ProductCubicBlowUp W F) {u_star e₁ e₂ : Fin 3 → ℝ}
    (hu : dotProduct u_star u_star = 1) (he₁ : dotProduct e₁ e₁ = 1) (he₂ : dotProduct e₂ e₂ = 1)
    (hu1 : dotProduct u_star e₁ = 0) (hu2 : dotProduct u_star e₂ = 0) (h12 : dotProduct e₁ e₂ = 0) :
    ∃ M_E L_E : ℝ, 0 < M_E ∧ 0 < L_E ∧
      ∀ {κ ρ : ℝ}, 0 < κ → κ ≤ 1 → 0 < ρ → ρ ≤ 1 / 2 → κ * ρ < B.r₀ →
        ∀ q₁ ∈ ball (0 : Fin 3 → ℝ) (κ * ρ), ∀ q₂ ∈ ball (0 : Fin 3 → ℝ) (κ * ρ),
          let R := mkSPD3Root B.hW
          let u₁ := sphereChart u_star e₁ e₂ (q₁ 1 / κ) (q₁ 2 / κ)
          let u₂ := sphereChart u_star e₁ e₂ (q₂ 1 / κ) (q₂ 2 / κ)
          let E₁ := R.B *ᵥ B.rem (max (q₁ 0) 0) (R.Binv *ᵥ u₁)
          let E₂ := R.B *ᵥ B.rem (max (q₂ 0) 0) (R.Binv *ᵥ u₂)
          ‖E₁‖ ≤ M_E ∧ ‖E₂‖ ≤ M_E ∧ ‖u₁ - u₂‖ ≤ 8 * ‖q₁ - q₂‖ / κ ∧
          ‖E₁ - E₂‖ ≤ L_E * ‖q₁ - q₂‖ / κ := by
  let R := mkSPD3Root B.hW
  let MB : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, |R.B i j| + 1
  let MBi : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, |R.Binv i j| + 1
  have hMB_pos : 0 < MB := by positivity
  have hMBi_pos : 0 < MBi := by positivity
  let M_E : ℝ := MB * B.M_rem + 1
  let L_E : ℝ := MB * B.L_rem * (1 + 8 * MBi) + 1
  have hME_pos : 0 < M_E := by dsimp only [M_E]; have := B.hM_rem; positivity
  have hLE_pos : 0 < L_E := by dsimp only [L_E]; have := B.hL_rem; positivity
  refine ⟨M_E, L_E, hME_pos, hLE_pos, ?_⟩
  intro κ ρ hκ_pos hκ_le1 hρ_pos _ hκρ_lt q₁ hq₁ q₂ hq₂ R' u₁ u₂ E₁ E₂
  have hB_norm : ∀ z : Fin 3 → ℝ, ‖R.B *ᵥ z‖ ≤ MB * ‖z‖ := fun z => by
    have := mulVec_norm_le_sum_abs R.B z; dsimp only [MB]; nlinarith [norm_nonneg z]
  have hBi_norm : ∀ z : Fin 3 → ℝ, ‖R.Binv *ᵥ z‖ ≤ MBi * ‖z‖ := fun z => by
    have := mulVec_norm_le_sum_abs R.Binv z; dsimp only [MBi]; nlinarith [norm_nonneg z]
  have hq1_n : ‖q₁‖ < κ * ρ := by simpa [Metric.mem_ball, dist_zero_right] using hq₁
  have hq2_n : ‖q₂‖ < κ * ρ := by simpa [Metric.mem_ball, dist_zero_right] using hq₂
  have hr1 : |q₁ 0| ≤ κ * ρ := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm q₁ 0) (le_of_lt hq1_n)
  have hr2 : |q₂ 0| ≤ κ * ρ := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm q₂ 0) (le_of_lt hq2_n)
  have hdr : |q₁ 0 - q₂ 0| ≤ ‖q₁ - q₂‖ := by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (q₁ - q₂) 0
  have hds1 : |q₁ 1 / κ - q₂ 1 / κ| ≤ ‖q₁ - q₂‖ / κ := by
    rw [← sub_div, abs_div, abs_of_pos hκ_pos]
    exact div_le_div_of_nonneg_right (by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (q₁ - q₂) 1) (le_of_lt hκ_pos)
  have hds2 : |q₁ 2 / κ - q₂ 2 / κ| ≤ ‖q₁ - q₂‖ / κ := by
    rw [← sub_div, abs_div, abs_of_pos hκ_pos]
    exact div_le_div_of_nonneg_right (by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (q₁ - q₂) 2) (le_of_lt hκ_pos)
  have hu1_unit : dotProduct u₁ u₁ = 1 := sphereChart_unit hu he₁ he₂ hu1 hu2 h12 _ _
  have hu2_unit : dotProduct u₂ u₂ = 1 := sphereChart_unit hu he₁ he₂ hu1 hu2 h12 _ _
  have hω1_ell : dotProduct (R.Binv *ᵥ u₁) (W *ᵥ (R.Binv *ᵥ u₁)) = 1 := by rw [R.dot_Binv_W]; exact hu1_unit
  have hω2_ell : dotProduct (R.Binv *ᵥ u₂) (W *ᵥ (R.Binv *ᵥ u₂)) = 1 := by rw [R.dot_Binv_W]; exact hu2_unit
  have hmr1_0 : 0 ≤ max (q₁ 0) 0 := le_max_right _ _
  have hmr2_0 : 0 ≤ max (q₂ 0) 0 := le_max_right _ _
  have hmr1_lt : max (q₁ 0) 0 < B.r₀ := max_lt (lt_of_le_of_lt (le_trans (le_abs_self _) hr1) hκρ_lt) B.hr₀
  have hmr2_lt : max (q₂ 0) 0 < B.r₀ := max_lt (lt_of_le_of_lt (le_trans (le_abs_self _) hr2) hκρ_lt) B.hr₀
  have hu_diff : ‖u₁ - u₂‖ ≤ 8 * ‖q₁ - q₂‖ / κ := by
    have h1 := sphereChart_lipschitz hu he₁ he₂ (q₁ 1 / κ) (q₁ 2 / κ) (q₂ 1 / κ) (q₂ 2 / κ)
    linarith [show 4 * (‖q₁ - q₂‖ / κ + ‖q₁ - q₂‖ / κ) = 8 * ‖q₁ - q₂‖ / κ by ring]
  have hE1_n : ‖E₁‖ ≤ M_E := by
    have h1 := le_trans (hB_norm _) (mul_le_mul_of_nonneg_left (B.hrem_bound hmr1_0 hmr1_lt hω1_ell) (le_of_lt hMB_pos))
    dsimp only [M_E, E₁, R'] at *; linarith
  have hE2_n : ‖E₂‖ ≤ M_E := by
    have h1 := le_trans (hB_norm _) (mul_le_mul_of_nonneg_left (B.hrem_bound hmr2_0 hmr2_lt hω2_ell) (le_of_lt hMB_pos))
    dsimp only [M_E, E₂, R'] at *; linarith
  have hmr_lip : |max (q₁ 0) 0 - max (q₂ 0) 0| ≤ ‖q₁ - q₂‖ := by
    have h1 : |max (q₁ 0) 0 - max (q₂ 0) 0| ≤ |q₁ 0 - q₂ 0| := by
      rcases le_total (q₁ 0) 0 with h1 | h1 <;> rcases le_total (q₂ 0) 0 with h2 | h2
      · simp [max_eq_right h1, max_eq_right h2]
      · rw [max_eq_right h1, max_eq_left h2, zero_sub, abs_neg, abs_of_nonneg h2,
          abs_of_nonpos (by linarith : q₁ 0 - q₂ 0 ≤ 0)]; linarith
      · rw [max_eq_left h1, max_eq_right h2, sub_zero, abs_of_nonneg h1,
          abs_of_nonneg (by linarith : 0 ≤ q₁ 0 - q₂ 0)]; linarith
      · rw [max_eq_left h1, max_eq_left h2]
    exact le_trans h1 hdr
  have hω_diff : ‖R.Binv *ᵥ u₁ - R.Binv *ᵥ u₂‖ ≤ 8 * MBi * ‖q₁ - q₂‖ / κ := by
    rw [← mulVec_sub]
    calc ‖R.Binv *ᵥ (u₁ - u₂)‖ ≤ MBi * ‖u₁ - u₂‖ := hBi_norm _
      _ ≤ MBi * (8 * ‖q₁ - q₂‖ / κ) := mul_le_mul_of_nonneg_left hu_diff (le_of_lt hMBi_pos)
      _ = 8 * MBi * ‖q₁ - q₂‖ / κ := by ring
  have hE_diff : ‖E₁ - E₂‖ ≤ L_E * ‖q₁ - q₂‖ / κ := by
    have hsub : E₁ - E₂ = R.B *ᵥ (B.rem (max (q₁ 0) 0) (R.Binv *ᵥ u₁) - B.rem (max (q₂ 0) 0) (R.Binv *ᵥ u₂)) :=
      (mulVec_sub _ _ _).symm
    rw [hsub]
    have hrem_d := B.hrem_lip hmr1_0 hmr1_lt hmr2_0 hmr2_lt hω1_ell hω2_ell
    have hsum_d : |max (q₁ 0) 0 - max (q₂ 0) 0| + ‖R.Binv *ᵥ u₁ - R.Binv *ᵥ u₂‖ ≤ (1 + 8 * MBi) * ‖q₁ - q₂‖ / κ := by
      have hκ_ge : ‖q₁ - q₂‖ ≤ ‖q₁ - q₂‖ / κ := by rw [le_div_iff₀ hκ_pos]; nlinarith [norm_nonneg (q₁ - q₂)]
      linarith [show ‖q₁ - q₂‖ / κ + 8 * MBi * ‖q₁ - q₂‖ / κ = (1 + 8 * MBi) * ‖q₁ - q₂‖ / κ by ring]
    have h1 : ‖R.B *ᵥ (B.rem (max (q₁ 0) 0) (R.Binv *ᵥ u₁) - B.rem (max (q₂ 0) 0) (R.Binv *ᵥ u₂))‖ ≤
        MB * B.L_rem * (1 + 8 * MBi) * ‖q₁ - q₂‖ / κ := by
      calc _ ≤ MB * ‖B.rem (max (q₁ 0) 0) (R.Binv *ᵥ u₁) - B.rem (max (q₂ 0) 0) (R.Binv *ᵥ u₂)‖ := hB_norm _
        _ ≤ MB * (B.L_rem * ((1 + 8 * MBi) * ‖q₁ - q₂‖ / κ)) :=
            mul_le_mul_of_nonneg_left (le_trans hrem_d (mul_le_mul_of_nonneg_left hsum_d B.hL_rem)) (le_of_lt hMB_pos)
        _ = MB * B.L_rem * (1 + 8 * MBi) * ‖q₁ - q₂‖ / κ := by ring
    have hdk : 0 ≤ ‖q₁ - q₂‖ / κ := div_nonneg (norm_nonneg _) (le_of_lt hκ_pos)
    dsimp only [L_E]; linarith [show (MB * B.L_rem * (1 + 8 * MBi) + 1) * ‖q₁ - q₂‖ / κ =
      MB * B.L_rem * (1 + 8 * MBi) * ‖q₁ - q₂‖ / κ + ‖q₁ - q₂‖ / κ by ring]
  exact ⟨hE1_n, hE2_n, hu_diff, hE_diff⟩

/-- Elementary Lipschitz bound for the radial nonlinearity
`Φ(s₁, s₂) = -3 * ((1 / √(1 + s₁² + s₂²))³ * prodCubic (ω* + s₁ v₁ + s₂ v₂) - prodCubic ω*)`
when `gradProdCubic ω* · v_k = 0`. -/
lemma radialPhi_lip (ω_star v₁ v₂ : Fin 3 → ℝ)
    (hgrad_v1 : dotProduct (gradProdCubic ω_star) v₁ = 0)
    (hgrad_v2 : dotProduct (gradProdCubic ω_star) v₂ = 0) :
    ∃ C_0 : ℝ, 0 < C_0 ∧
      ∀ {ρ a₁ a₂ b₁ b₂ : ℝ}, 0 < ρ → ρ ≤ 1 / 2 →
        |a₁| ≤ ρ → |a₂| ≤ ρ → |b₁| ≤ ρ → |b₂| ≤ ρ →
        |-3 * ((1 / Real.sqrt (1 + a₁ ^ 2 + a₂ ^ 2)) ^ 3 * prodCubic (ω_star + a₁ • v₁ + a₂ • v₂) - prodCubic ω_star) -
         -3 * ((1 / Real.sqrt (1 + b₁ ^ 2 + b₂ ^ 2)) ^ 3 * prodCubic (ω_star + b₁ • v₁ + b₂ • v₂) - prodCubic ω_star)| ≤
          C_0 * ρ * (|a₁ - b₁| + |a₂ - b₂|) := by
  let w := fun s₁ s₂ : ℝ => ω_star + s₁ • v₁ + s₂ • v₂
  let p20 := (1 / 2 : ℝ) * dotProduct v₁ (hessProdCubicMat ω_star *ᵥ v₁)
  let p11 := dotProduct v₁ (hessProdCubicMat ω_star *ᵥ v₂)
  let p02 := (1 / 2 : ℝ) * dotProduct v₂ (hessProdCubicMat ω_star *ᵥ v₂)
  let p30 := prodCubic v₁
  let p21 := dotProduct (gradProdCubic v₁) v₂
  let p12 := dotProduct (gradProdCubic v₂) v₁
  let p03 := prodCubic v₂
  have hP_exp : ∀ s₁ s₂ : ℝ, prodCubic (w s₁ s₂) =
      prodCubic ω_star + (p20 * s₁ ^ 2 + p11 * s₁ * s₂ + p02 * s₂ ^ 2) +
      (p30 * s₁ ^ 3 + p21 * s₁ ^ 2 * s₂ + p12 * s₁ * s₂ ^ 2 + p03 * s₂ ^ 3) := by
    intro s₁ s₂
    have hlin : dotProduct (gradProdCubic ω_star) v₁ * s₁ + dotProduct (gradProdCubic ω_star) v₂ * s₂ = 0 := by
      rw [hgrad_v1, hgrad_v2]; ring
    have hfull : prodCubic (w s₁ s₂) =
        prodCubic ω_star + (dotProduct (gradProdCubic ω_star) v₁ * s₁ + dotProduct (gradProdCubic ω_star) v₂ * s₂) +
        (p20 * s₁ ^ 2 + p11 * s₁ * s₂ + p02 * s₂ ^ 2) +
        (p30 * s₁ ^ 3 + p21 * s₁ ^ 2 * s₂ + p12 * s₁ * s₂ ^ 2 + p03 * s₂ ^ 3) := by
      simp only [w, prodCubic, p20, p11, p02, p30, p21, p12, p03, gradProdCubic, hessProdCubicMat,
        dotProduct, mulVec, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    linarith only [hlin, hfull]
  let C_P_q := 2 * |p20| + |p11| + 2 * |p02|
  let C_P_c := 3 * |p30| + 3 * |p21| + 3 * |p12| + 3 * |p03|
  let C_P_val := |prodCubic ω_star| + |p20| + |p11| + |p02| + |p30| + |p21| + |p12| + |p03|
  let C_0 := 3 * (3 * C_P_val + C_P_q + C_P_c) + 1
  have hC0_pos : 0 < C_0 := by dsimp only [C_0, C_P_val, C_P_q, C_P_c]; positivity
  refine ⟨C_0, hC0_pos, ?_⟩
  intro ρ a₁ a₂ b₁ b₂ hρ_pos hρ_half ha1 ha2 hb1 hb2
  let da := 1 / Real.sqrt (1 + a₁ ^ 2 + a₂ ^ 2); let db := 1 / Real.sqrt (1 + b₁ ^ 2 + b₂ ^ 2)
  have hP_val : |prodCubic (w a₁ a₂)| ≤ C_P_val := by
    rw [hP_exp a₁ a₂]
    have ha1' : |a₁| ≤ 1 := by linarith only [ha1, hρ_half]
    have ha2' : |a₂| ≤ 1 := by linarith only [ha2, hρ_half]
    have h1sq : |a₁ ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg a₁) ha1'
    have h2sq : |a₂ ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg a₂) ha2'
    have h12' : |a₁ * a₂| ≤ 1 := by
      rw [abs_mul]; exact le_trans (mul_le_mul_of_nonneg_right ha1' (abs_nonneg a₂)) (by rw [one_mul]; exact ha2')
    have h1cb : |a₁ ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg a₁) ha1'
    have h2cb : |a₂ ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg a₂) ha2'
    have h21 : |a₁ ^ 2 * a₂| ≤ 1 := by
      rw [abs_mul, abs_pow]
      exact le_trans (mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg a₁) ha1') (abs_nonneg a₂)) (by rw [one_mul]; exact ha2')
    have h12b : |a₁ * a₂ ^ 2| ≤ 1 := by
      rw [abs_mul, abs_pow]
      exact le_trans (mul_le_mul_of_nonneg_right ha1' (pow_nonneg (abs_nonneg a₂) 2)) (by rw [one_mul]; exact pow_le_one₀ (abs_nonneg a₂) ha2')
    have htri : |prodCubic ω_star + (p20 * a₁ ^ 2 + p11 * a₁ * a₂ + p02 * a₂ ^ 2) +
        (p30 * a₁ ^ 3 + p21 * a₁ ^ 2 * a₂ + p12 * a₁ * a₂ ^ 2 + p03 * a₂ ^ 3)| ≤
        |prodCubic ω_star| + |p20| * |a₁ ^ 2| + |p11| * |a₁ * a₂| + |p02| * |a₂ ^ 2| +
        |p30| * |a₁ ^ 3| + |p21| * |a₁ ^ 2 * a₂| + |p12| * |a₁ * a₂ ^ 2| + |p03| * |a₂ ^ 3| := by
      have t1 := abs_add_le (prodCubic ω_star + (p20 * a₁ ^ 2 + p11 * a₁ * a₂ + p02 * a₂ ^ 2)) (p30 * a₁ ^ 3 + p21 * a₁ ^ 2 * a₂ + p12 * a₁ * a₂ ^ 2 + p03 * a₂ ^ 3)
      have t2 := abs_add_le (prodCubic ω_star) (p20 * a₁ ^ 2 + p11 * a₁ * a₂ + p02 * a₂ ^ 2)
      have t3 := abs_add_le (p20 * a₁ ^ 2 + p11 * a₁ * a₂) (p02 * a₂ ^ 2)
      have t4 := abs_add_le (p20 * a₁ ^ 2) (p11 * a₁ * a₂)
      have t5 := abs_add_le (p30 * a₁ ^ 3 + p21 * a₁ ^ 2 * a₂ + p12 * a₁ * a₂ ^ 2) (p03 * a₂ ^ 3)
      have t6 := abs_add_le (p30 * a₁ ^ 3 + p21 * a₁ ^ 2 * a₂) (p12 * a₁ * a₂ ^ 2)
      have t7 := abs_add_le (p30 * a₁ ^ 3) (p21 * a₁ ^ 2 * a₂)
      simp only [abs_mul, mul_assoc] at t1 t2 t3 t4 t5 t6 t7 ⊢; linarith only [t1, t2, t3, t4, t5, t6, t7]
    dsimp only [C_P_val]
    nlinarith only [htri, h1sq, h2sq, h12', h1cb, h2cb, h21, h12b, abs_nonneg p20, abs_nonneg p11, abs_nonneg p02,
      abs_nonneg p30, abs_nonneg p21, abs_nonneg p12, abs_nonneg p03]
  have hP_lip : |prodCubic (w a₁ a₂) - prodCubic (w b₁ b₂)| ≤ (C_P_q + C_P_c) * ρ * (|a₁ - b₁| + |a₂ - b₂|) := by
    rw [hP_exp a₁ a₂, hP_exp b₁ b₂]
    have hrew : (prodCubic ω_star + (p20 * a₁ ^ 2 + p11 * a₁ * a₂ + p02 * a₂ ^ 2) +
        (p30 * a₁ ^ 3 + p21 * a₁ ^ 2 * a₂ + p12 * a₁ * a₂ ^ 2 + p03 * a₂ ^ 3)) -
        (prodCubic ω_star + (p20 * b₁ ^ 2 + p11 * b₁ * b₂ + p02 * b₂ ^ 2) +
        (p30 * b₁ ^ 3 + p21 * b₁ ^ 2 * b₂ + p12 * b₁ * b₂ ^ 2 + p03 * b₂ ^ 3)) =
        ((p20 * a₁ ^ 2 + p11 * a₁ * a₂ + p02 * a₂ ^ 2) - (p20 * b₁ ^ 2 + p11 * b₁ * b₂ + p02 * b₂ ^ 2)) +
        ((p30 * a₁ ^ 3 + p21 * a₁ ^ 2 * a₂ + p12 * a₁ * a₂ ^ 2 + p03 * a₂ ^ 3) -
         (p30 * b₁ ^ 3 + p21 * b₁ ^ 2 * b₂ + p12 * b₁ * b₂ ^ 2 + p03 * b₂ ^ 3)) := by ring
    rw [hrew]
    have hq := quad2_lip_bound p20 p11 p02 ha1 ha2 hb1 hb2
    have hc := cubic2_lip_bound p30 p21 p12 p03 ha1 ha2 hb1 hb2
    have hρ2 : ρ ^ 2 ≤ ρ := by nlinarith only [hρ_pos, hρ_half]
    have htri := abs_add_le
      ((p20 * a₁ ^ 2 + p11 * a₁ * a₂ + p02 * a₂ ^ 2) - (p20 * b₁ ^ 2 + p11 * b₁ * b₂ + p02 * b₂ ^ 2))
      ((p30 * a₁ ^ 3 + p21 * a₁ ^ 2 * a₂ + p12 * a₁ * a₂ ^ 2 + p03 * a₂ ^ 3) -
       (p30 * b₁ ^ 3 + p21 * b₁ ^ 2 * b₂ + p12 * b₁ * b₂ ^ 2 + p03 * b₂ ^ 3))
    have hC_nn : 0 ≤ C_P_c * (|a₁ - b₁| + |a₂ - b₂|) := by dsimp only [C_P_c]; positivity
    have hc' : C_P_c * ρ ^ 2 * (|a₁ - b₁| + |a₂ - b₂|) ≤ C_P_c * ρ * (|a₁ - b₁| + |a₂ - b₂|) := by
      have := mul_le_mul_of_nonneg_left hρ2 hC_nn
      linarith only [this, show C_P_c * (|a₁ - b₁| + |a₂ - b₂|) * ρ ^ 2 = C_P_c * ρ ^ 2 * (|a₁ - b₁| + |a₂ - b₂|) by ring,
        show C_P_c * (|a₁ - b₁| + |a₂ - b₂|) * ρ = C_P_c * ρ * (|a₁ - b₁| + |a₂ - b₂|) by ring]
    dsimp only [C_P_q, C_P_c] at hq hc hc' ⊢
    linarith only [htri, hq, hc, hc']
  have hrew : -3 * (da ^ 3 * prodCubic (w a₁ a₂) - prodCubic ω_star) -
      -3 * (db ^ 3 * prodCubic (w b₁ b₂) - prodCubic ω_star) =
      -3 * ((da ^ 3 - db ^ 3) * prodCubic (w a₁ a₂) + db ^ 3 * (prodCubic (w a₁ a₂) - prodCubic (w b₁ b₂))) := by ring
  change |-3 * (da ^ 3 * prodCubic (w a₁ a₂) - prodCubic ω_star) -
      -3 * (db ^ 3 * prodCubic (w b₁ b₂) - prodCubic ω_star)| ≤ _
  rw [hrew, abs_mul, show |(-3 : ℝ)| = 3 by norm_num]
  have hdb_le1 : |db ^ 3| ≤ 1 := by
    have hdb0 : 0 ≤ db := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have hdb1 : db ≤ 1 := by
      dsimp only [db]
      rw [div_le_one (Real.sqrt_pos.mpr (by linarith only [sq_nonneg b₁, sq_nonneg b₂]))]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + b₁ ^ 2 + b₂ ^ 2) := Real.sqrt_le_sqrt (by linarith only [sq_nonneg b₁, sq_nonneg b₂])
    rw [abs_of_nonneg (pow_nonneg hdb0 3)]; exact pow_le_one₀ hdb0 hdb1
  have h1 := inv_sqrt_cube_lip (le_of_lt hρ_pos) ha1 ha2 hb1 hb2
  have htri := abs_add_le ((da ^ 3 - db ^ 3) * prodCubic (w a₁ a₂)) (db ^ 3 * (prodCubic (w a₁ a₂) - prodCubic (w b₁ b₂)))
  rw [abs_mul, abs_mul] at htri
  have h3ρ_nn : 0 ≤ 3 * ρ * (|a₁ - b₁| + |a₂ - b₂|) :=
    mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hρ_pos)) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have ht1' : |da ^ 3 - db ^ 3| * |prodCubic (w a₁ a₂)| ≤ 3 * C_P_val * ρ * (|a₁ - b₁| + |a₂ - b₂|) := by
    have hmul := mul_le_mul h1 hP_val (abs_nonneg _) h3ρ_nn
    linarith only [hmul, show 3 * ρ * (|a₁ - b₁| + |a₂ - b₂|) * C_P_val = 3 * C_P_val * ρ * (|a₁ - b₁| + |a₂ - b₂|) by ring]
  have ht2' : |db ^ 3| * |prodCubic (w a₁ a₂) - prodCubic (w b₁ b₂)| ≤ (C_P_q + C_P_c) * ρ * (|a₁ - b₁| + |a₂ - b₂|) :=
    le_trans (mul_le_mul_of_nonneg_right hdb_le1 (abs_nonneg _)) (by rw [one_mul]; exact hP_lip)
  have hnn : 0 ≤ ρ * (|a₁ - b₁| + |a₂ - b₂|) := mul_nonneg (le_of_lt hρ_pos) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  dsimp only [C_0]
  linarith only [htri, ht1', ht2', hnn]

/-- Component 0 (radial) Lipschitz remainder bound for `chartField`. -/
lemma chartField_radial_lip {W : Matrix (Fin 3) (Fin 3) ℝ} {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (B : ProductCubicBlowUp W F) {ω_star u_star e₁ e₂ : Fin 3 → ℝ}
    (hcrit : IsEllipsoidCrit W ω_star)
    (hu_eq : u_star = (mkSPD3Root B.hW).B *ᵥ ω_star)
    (hu : dotProduct u_star u_star = 1) (he₁ : dotProduct e₁ e₁ = 1) (he₂ : dotProduct e₂ e₂ = 1)
    (hu1 : dotProduct u_star e₁ = 0) (hu2 : dotProduct u_star e₂ = 0) (h12 : dotProduct e₁ e₂ = 0)
    {δ_lip : ℝ} (hδ : 0 < δ_lip) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 / 2 ∧ ρ₀ < B.r₀ ∧
      ∀ {κ ρ : ℝ}, 0 < κ → κ ≤ 1 → 0 < ρ → ρ ≤ ρ₀ →
        ∀ q₁ ∈ ball (0 : Fin 3 → ℝ) (κ * ρ), ∀ q₂ ∈ ball (0 : Fin 3 → ℝ) (κ * ρ),
          |(chartField B u_star e₁ e₂ κ q₁ - chartField B u_star e₁ e₂ κ q₂ -
            critLinMat ω_star ((mkSPD3Root B.hW).Binv *ᵥ e₁) ((mkSPD3Root B.hW).Binv *ᵥ e₂) *ᵥ (q₁ - q₂)) 0| ≤
            δ_lip * ‖q₁ - q₂‖ := by
  let R := mkSPD3Root B.hW
  let v₁ := R.Binv *ᵥ e₁
  let v₂ := R.Binv *ᵥ e₂
  have hω_eq : R.Binv *ᵥ u_star = ω_star := by rw [hu_eq, mulVec_mulVec, R.hBinv_B, one_mulVec]
  have hgrad_v1 : dotProduct (gradProdCubic ω_star) v₁ = 0 := by
    have h0 : dotProduct ω_star (W *ᵥ v₁) = 0 := by
      rw [← R.dot_B, ← hu_eq]; dsimp only [v₁]; rw [mulVec_mulVec, R.hB_Binv, one_mulVec]; exact hu1
    rw [hcrit.2, smul_dotProduct, dotProduct_comm, symm_bilin_comm B.hW.1 v₁ ω_star, h0, smul_zero]
  have hgrad_v2 : dotProduct (gradProdCubic ω_star) v₂ = 0 := by
    have h0 : dotProduct ω_star (W *ᵥ v₂) = 0 := by
      rw [← R.dot_B, ← hu_eq]; dsimp only [v₂]; rw [mulVec_mulVec, R.hB_Binv, one_mulVec]; exact hu2
    rw [hcrit.2, smul_dotProduct, dotProduct_comm, symm_bilin_comm B.hW.1 v₂ ω_star, h0, smul_zero]
  obtain ⟨M_E, L_E, hME_pos, hLE_pos, hrem_b⟩ := chartRem_bounds B hu he₁ he₂ hu1 hu2 h12
  obtain ⟨C_0, hC0_pos, hΦ_lip⟩ := radialPhi_lip ω_star v₁ v₂ hgrad_v1 hgrad_v2
  let K_0 := 4 * C_0 + 30 * M_E + 3 * L_E + 1
  have hK0_pos : 0 < K_0 := by dsimp only [K_0]; positivity
  let ρ₀ := min (1 / 2) (min (B.r₀ / 2) (δ_lip / K_0))
  have hρ0_pos : 0 < ρ₀ := lt_min (by norm_num) (lt_min (div_pos B.hr₀ (by norm_num)) (div_pos hδ hK0_pos))
  refine ⟨ρ₀, hρ0_pos, min_le_left _ _, lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self B.hr₀), ?_⟩
  intro κ ρ hκ_pos hκ_le1 hρ_pos hρ_le q₁ hq₁ q₂ hq₂
  have hρ_half : ρ ≤ 1 / 2 := le_trans hρ_le (min_le_left _ _)
  have hκρ_lt : κ * ρ < B.r₀ := by
    have h1 : ρ ≤ B.r₀ / 2 := le_trans hρ_le (le_trans (min_le_right _ _) (min_le_left _ _))
    nlinarith only [h1, hκ_pos, hκ_le1, hρ_pos, B.hr₀]
  have hρK0 : ρ * K_0 ≤ δ_lip := by
    have h1 : ρ ≤ δ_lip / K_0 := le_trans hρ_le (le_trans (min_le_right _ _) (min_le_right _ _))
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hK0_pos)
    have h3 : δ_lip / K_0 * K_0 = δ_lip := by field_simp [ne_of_gt hK0_pos]
    linarith only [h2, h3]
  obtain ⟨hE1_n, hE2_n, hu_diff, hE_diff⟩ := hrem_b hκ_pos hκ_le1 hρ_pos hρ_half hκρ_lt q₁ hq₁ q₂ hq₂
  let r₁ := q₁ 0; let r₂ := q₂ 0
  let s₁ := q₁ 1 / κ; let s₂ := q₁ 2 / κ; let t₁ := q₂ 1 / κ; let t₂ := q₂ 2 / κ
  let Δ := ‖q₁ - q₂‖
  have hq1_n : ‖q₁‖ < κ * ρ := by simpa [Metric.mem_ball, dist_zero_right] using hq₁
  have hq2_n : ‖q₂‖ < κ * ρ := by simpa [Metric.mem_ball, dist_zero_right] using hq₂
  have hr1 : |r₁| ≤ κ * ρ := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm q₁ 0) (le_of_lt hq1_n)
  have hr2 : |r₂| ≤ κ * ρ := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm q₂ 0) (le_of_lt hq2_n)
  have hs1 : |s₁| ≤ ρ := by dsimp only [s₁]; rw [abs_div, abs_of_pos hκ_pos, div_le_iff₀ hκ_pos]; linarith only [hq1_n, show |q₁ 1| ≤ ‖q₁‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm q₁ 1]
  have hs2 : |s₂| ≤ ρ := by dsimp only [s₂]; rw [abs_div, abs_of_pos hκ_pos, div_le_iff₀ hκ_pos]; linarith only [hq1_n, show |q₁ 2| ≤ ‖q₁‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm q₁ 2]
  have ht1 : |t₁| ≤ ρ := by dsimp only [t₁]; rw [abs_div, abs_of_pos hκ_pos, div_le_iff₀ hκ_pos]; linarith only [hq2_n, show |q₂ 1| ≤ ‖q₂‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm q₂ 1]
  have ht2 : |t₂| ≤ ρ := by dsimp only [t₂]; rw [abs_div, abs_of_pos hκ_pos, div_le_iff₀ hκ_pos]; linarith only [hq2_n, show |q₂ 2| ≤ ‖q₂‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm q₂ 2]
  have hdr : |r₁ - r₂| ≤ Δ := by simpa [r₁, r₂, Δ, Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (q₁ - q₂) 0
  have hds_sum : |s₁ - t₁| + |s₂ - t₂| ≤ 2 * Δ / κ := by
    have h1 : |s₁ - t₁| ≤ Δ / κ := by dsimp only [s₁, t₁]; rw [← sub_div, abs_div, abs_of_pos hκ_pos]; exact div_le_div_of_nonneg_right (by simpa [Δ, Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (q₁ - q₂) 1) (le_of_lt hκ_pos)
    have h2 : |s₂ - t₂| ≤ Δ / κ := by dsimp only [s₂, t₂]; rw [← sub_div, abs_div, abs_of_pos hκ_pos]; exact div_le_div_of_nonneg_right (by simpa [Δ, Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (q₁ - q₂) 2) (le_of_lt hκ_pos)
    linarith only [h1, h2, show Δ / κ + Δ / κ = 2 * Δ / κ by ring]
  let u₁ := sphereChart u_star e₁ e₂ s₁ s₂; let u₂ := sphereChart u_star e₁ e₂ t₁ t₂
  let E₁ := R.B *ᵥ B.rem (max r₁ 0) (R.Binv *ᵥ u₁); let E₂ := R.B *ᵥ B.rem (max r₂ 0) (R.Binv *ᵥ u₂)
  let Φ := fun a₁ a₂ : ℝ => -3 * ((1 / Real.sqrt (1 + a₁ ^ 2 + a₂ ^ 2)) ^ 3 * prodCubic (ω_star + a₁ • v₁ + a₂ • v₂) - prodCubic ω_star)
  have hcomp0 : ∀ (r a₁ a₂ : ℝ),
      let u := sphereChart u_star e₁ e₂ a₁ a₂
      let ω := R.Binv *ᵥ u
      let g := -R.Binv *ᵥ gradProdCubic ω + r • (R.B *ᵥ B.rem (max r 0) ω)
      r * dotProduct u g - (-3 * prodCubic ω_star) * r =
        r * Φ a₁ a₂ + r ^ 2 * dotProduct u (R.B *ᵥ B.rem (max r 0) ω) := fun r a₁ a₂ => by
    intro u ω g
    have hω_w : ω = (1 / Real.sqrt (1 + a₁ ^ 2 + a₂ ^ 2)) • (ω_star + a₁ • v₁ + a₂ • v₂) := by
      dsimp only [ω, u, sphereChart]; rw [mulVec_smul, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, hω_eq]
    have hdot0 : dotProduct u (-R.Binv *ᵥ gradProdCubic ω) = -3 * (1 / Real.sqrt (1 + a₁ ^ 2 + a₂ ^ 2)) ^ 3 * prodCubic (ω_star + a₁ • v₁ + a₂ • v₂) := by
      have h1 : dotProduct u (-R.Binv *ᵥ gradProdCubic ω) = -(dotProduct ω (gradProdCubic ω)) := by
        rw [neg_mulVec, dotProduct_neg, symm_bilin_comm R.hBinv_symm u (gradProdCubic ω), dotProduct_comm]
      rw [h1, dot_gradProdCubic_self, hω_w, prodCubic_smul]; ring
    dsimp only [g, Φ]; rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hdot0]; ring
  have hΦ1_val : |Φ s₁ s₂| ≤ 2 * C_0 * ρ := by
    have h0ρ : |(0 : ℝ)| ≤ ρ := by rw [abs_zero]; exact le_of_lt hρ_pos
    have h : |Φ s₁ s₂ - Φ 0 0| ≤ C_0 * ρ * (|s₁ - 0| + |s₂ - 0|) := hΦ_lip hρ_pos hρ_half hs1 hs2 h0ρ h0ρ
    have h0 : Φ 0 0 = 0 := by simp [Φ]
    rw [h0, sub_zero, sub_zero, sub_zero] at h
    have hmul := mul_le_mul_of_nonneg_left (by linarith only [hs1, hs2] : |s₁| + |s₂| ≤ 2 * ρ) (mul_nonneg (le_of_lt hC0_pos) (le_of_lt hρ_pos))
    have h2 : C_0 * ρ * (2 * ρ) ≤ 2 * C_0 * ρ := by
      have hcr : 0 ≤ C_0 * ρ := mul_nonneg (le_of_lt hC0_pos) (le_of_lt hρ_pos)
      have h2ρ : 2 * ρ ≤ 2 := by linarith only [hρ_half]
      nlinarith only [hcr, h2ρ]
    exact le_trans h (le_trans hmul h2)
  have hΦ_diff : |Φ s₁ s₂ - Φ t₁ t₂| ≤ 2 * C_0 * ρ * Δ / κ := by
    have h : |Φ s₁ s₂ - Φ t₁ t₂| ≤ C_0 * ρ * (|s₁ - t₁| + |s₂ - t₂|) := hΦ_lip hρ_pos hρ_half hs1 hs2 ht1 ht2
    have hmul := mul_le_mul_of_nonneg_left hds_sum (mul_nonneg (le_of_lt hC0_pos) (le_of_lt hρ_pos))
    linarith only [h, hmul, show C_0 * ρ * (2 * Δ / κ) = 2 * C_0 * ρ * Δ / κ by ring]
  have hmain0 : |r₁ * Φ s₁ s₂ - r₂ * Φ t₁ t₂| ≤ 4 * C_0 * ρ * Δ := by
    have hrew : r₁ * Φ s₁ s₂ - r₂ * Φ t₁ t₂ = (r₁ - r₂) * Φ s₁ s₂ + r₂ * (Φ s₁ s₂ - Φ t₁ t₂) := by ring
    rw [hrew]
    have h1 : |(r₁ - r₂) * Φ s₁ s₂| ≤ 2 * C_0 * ρ * Δ := by
      rw [abs_mul]; have hmul := mul_le_mul hdr hΦ1_val (abs_nonneg _) (norm_nonneg _)
      linarith only [hmul, show Δ * (2 * C_0 * ρ) = 2 * C_0 * ρ * Δ by ring]
    have h2 : |r₂ * (Φ s₁ s₂ - Φ t₁ t₂)| ≤ 2 * C_0 * ρ * Δ := by
      rw [abs_mul]; have hmul := mul_le_mul hr2 hΦ_diff (abs_nonneg _) (mul_nonneg (le_of_lt hκ_pos) (le_of_lt hρ_pos))
      have hsimp : κ * ρ * (2 * C_0 * ρ * Δ / κ) = 2 * C_0 * ρ ^ 2 * Δ := by field_simp [ne_of_gt hκ_pos]
      have hρ2 : ρ ^ 2 ≤ ρ := by nlinarith only [hρ_pos, hρ_half]
      have hnn : 0 ≤ 2 * C_0 * Δ := mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hC0_pos)) (norm_nonneg _)
      nlinarith only [hmul, hsimp, hρ2, hnn]
    linarith only [h1, h2, abs_add_le ((r₁ - r₂) * Φ s₁ s₂) (r₂ * (Φ s₁ s₂ - Φ t₁ t₂))]
  have hu1_n : ‖u₁‖ ≤ 1 := unit_norm_le_one (sphereChart_unit hu he₁ he₂ hu1 hu2 h12 s₁ s₂)
  have hu2_n : ‖u₂‖ ≤ 1 := unit_norm_le_one (sphereChart_unit hu he₁ he₂ hu1 hu2 h12 t₁ t₂)
  have hh1 : |dotProduct u₁ E₁| ≤ 3 * M_E := by
    have ha := dotProduct_abs_le_three_mul_norm u₁ E₁
    have hb := mul_le_mul hu1_n hE1_n (norm_nonneg E₁) (by norm_num)
    linarith only [ha, hb]
  have hhd : |dotProduct u₁ E₁ - dotProduct u₂ E₂| ≤ (24 * M_E + 3 * L_E) * Δ / κ := by
    have hrew : dotProduct u₁ E₁ - dotProduct u₂ E₂ = dotProduct (u₁ - u₂) E₁ + dotProduct u₂ (E₁ - E₂) := by
      rw [sub_dotProduct, dotProduct_sub]; ring
    rw [hrew]
    have h1 : |dotProduct (u₁ - u₂) E₁| ≤ 24 * M_E * Δ / κ := by
      have ha := dotProduct_abs_le_three_mul_norm (u₁ - u₂) E₁
      have h8_nn : 0 ≤ 8 * Δ / κ := div_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (le_of_lt hκ_pos)
      have hb := mul_le_mul hu_diff hE1_n (norm_nonneg E₁) h8_nn
      linarith only [ha, hb, show 3 * (8 * Δ / κ * M_E) = 24 * M_E * Δ / κ by ring]
    have h2 : |dotProduct u₂ (E₁ - E₂)| ≤ 3 * L_E * Δ / κ := by
      have ha := dotProduct_abs_le_three_mul_norm u₂ (E₁ - E₂)
      have hb := mul_le_mul hu2_n hE_diff (norm_nonneg _) (by norm_num)
      linarith only [ha, hb, show 3 * (1 * (L_E * Δ / κ)) = 3 * L_E * Δ / κ by ring]
    linarith only [h1, h2, abs_add_le (dotProduct (u₁ - u₂) E₁) (dotProduct u₂ (E₁ - E₂)),
      show 24 * M_E * Δ / κ + 3 * L_E * Δ / κ = (24 * M_E + 3 * L_E) * Δ / κ by ring]
  have hrem0 : |r₁ ^ 2 * dotProduct u₁ E₁ - r₂ ^ 2 * dotProduct u₂ E₂| ≤ (30 * M_E + 3 * L_E) * ρ * Δ := by
    have hrew : r₁ ^ 2 * dotProduct u₁ E₁ - r₂ ^ 2 * dotProduct u₂ E₂ =
        (r₁ - r₂) * (r₁ + r₂) * dotProduct u₁ E₁ + r₂ ^ 2 * (dotProduct u₁ E₁ - dotProduct u₂ E₂) := by ring
    rw [hrew]
    have h1 : |(r₁ - r₂) * (r₁ + r₂) * dotProduct u₁ E₁| ≤ 6 * M_E * ρ * Δ := by
      rw [abs_mul, abs_mul]
      have hsum : |r₁ + r₂| ≤ 2 * ρ := le_trans (abs_add_le _ _) (by nlinarith only [hr1, hr2, hκ_le1, hρ_pos])
      have h2ρ_nn : 0 ≤ Δ * (2 * ρ) := mul_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (le_of_lt hρ_pos))
      have hmul := mul_le_mul (mul_le_mul hdr hsum (abs_nonneg _) (norm_nonneg _)) hh1 (abs_nonneg _) h2ρ_nn
      linarith only [hmul, show Δ * (2 * ρ) * (3 * M_E) = 6 * M_E * ρ * Δ by ring]
    have h2 : |r₂ ^ 2 * (dotProduct u₁ E₁ - dotProduct u₂ E₂)| ≤ (24 * M_E + 3 * L_E) * ρ * Δ := by
      rw [abs_mul, abs_pow]
      have hr2sq : |r₂| ^ 2 ≤ κ * ρ := by
        have hle1 : |r₂| ≤ 1 := by nlinarith only [hr2, hκ_le1, hρ_half, hρ_pos]
        nlinarith only [hr2, hle1, abs_nonneg r₂]
      have hmul := mul_le_mul hr2sq hhd (abs_nonneg _) (mul_nonneg (le_of_lt hκ_pos) (le_of_lt hρ_pos))
      have hsimp : κ * ρ * ((24 * M_E + 3 * L_E) * Δ / κ) = (24 * M_E + 3 * L_E) * ρ * Δ := by field_simp [ne_of_gt hκ_pos]
      linarith only [hmul, hsimp]
    linarith only [h1, h2, abs_add_le ((r₁ - r₂) * (r₁ + r₂) * dotProduct u₁ E₁) (r₂ ^ 2 * (dotProduct u₁ E₁ - dotProduct u₂ E₂))]
  have hA0 : (critLinMat ω_star v₁ v₂ *ᵥ (q₁ - q₂)) 0 = (-3 * prodCubic ω_star) * r₁ - (-3 * prodCubic ω_star) * r₂ := by
    simp only [critLinMat, mulVec, dotProduct, Fin.sum_univ_three, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, r₁, r₂]; ring
  rw [Pi.sub_apply, Pi.sub_apply, hA0]
  have hrew : chartField B u_star e₁ e₂ κ q₁ 0 - chartField B u_star e₁ e₂ κ q₂ 0 -
      ((-3 * prodCubic ω_star) * r₁ - (-3 * prodCubic ω_star) * r₂) =
      (r₁ * Φ s₁ s₂ - r₂ * Φ t₁ t₂) + (r₁ ^ 2 * dotProduct u₁ E₁ - r₂ ^ 2 * dotProduct u₂ E₂) := by
    have hc1 := hcomp0 r₁ s₁ s₂; have hc2 := hcomp0 r₂ t₁ t₂
    dsimp only [chartField]; simp only [Matrix.cons_val_zero]; linarith only [hc1, hc2]
  rw [hrew]
  have hle : |r₁ * Φ s₁ s₂ - r₂ * Φ t₁ t₂| + |r₁ ^ 2 * dotProduct u₁ E₁ - r₂ ^ 2 * dotProduct u₂ E₂| ≤ ρ * K_0 * Δ := by
    have hnn : 0 ≤ ρ * Δ := mul_nonneg (le_of_lt hρ_pos) (norm_nonneg _)
    dsimp only [K_0]; linarith only [hmain0, hrem0, hnn]
  exact le_trans (abs_add_le _ _) (le_trans hle (mul_le_mul_of_nonneg_right hρK0 (norm_nonneg _)))

/-- Elementary Lipschitz bound for the angular nonlinearity
`Ψ(s₁, s₂) = (1 / √(1 + s₁² + s₂²)) * N1(s₁, s₂) - L1(s₁, s₂)` when `gradProdCubic ω* · v₁ = 0`. -/
lemma ang1Psi_lip (ω_star v₁ v₂ : Fin 3 → ℝ)
    (hgrad_v1 : dotProduct (gradProdCubic ω_star) v₁ = 0) :
    ∃ C_ang : ℝ, 0 < C_ang ∧
      ∀ {ρ s₁ s₂ t₁ t₂ : ℝ}, 0 < ρ → ρ ≤ 1 / 2 →
        |s₁| ≤ ρ → |s₂| ≤ ρ → |t₁| ≤ ρ → |t₂| ≤ ρ →
        let w := fun a₁ a₂ : ℝ => ω_star + a₁ • v₁ + a₂ • v₂
        let N1 := fun a₁ a₂ : ℝ => -(dotProduct (gradProdCubic (w a₁ a₂)) v₁) + a₁ * dotProduct (gradProdCubic (w a₁ a₂)) ω_star
        let L1 := fun a₁ a₂ : ℝ => -(dotProduct (hessProdCubicMat ω_star *ᵥ v₁) v₁) * a₁ -
          (dotProduct (hessProdCubicMat ω_star *ᵥ v₂) v₁) * a₂ + 3 * prodCubic ω_star * a₁
        |((1 / Real.sqrt (1 + s₁ ^ 2 + s₂ ^ 2)) * N1 s₁ s₂ - L1 s₁ s₂) -
         ((1 / Real.sqrt (1 + t₁ ^ 2 + t₂ ^ 2)) * N1 t₁ t₂ - L1 t₁ t₂)| ≤
          C_ang * ρ * (|s₁ - t₁| + |s₂ - t₂|) := by
  have hgrad_ω : dotProduct (gradProdCubic ω_star) ω_star = 3 * prodCubic ω_star := by
    rw [dotProduct_comm]; exact dot_gradProdCubic_self ω_star
  let w := fun a₁ a₂ : ℝ => ω_star + a₁ • v₁ + a₂ • v₂
  let N1 := fun a₁ a₂ : ℝ => -(dotProduct (gradProdCubic (w a₁ a₂)) v₁) + a₁ * dotProduct (gradProdCubic (w a₁ a₂)) ω_star
  let L1 := fun a₁ a₂ : ℝ => -(dotProduct (hessProdCubicMat ω_star *ᵥ v₁) v₁) * a₁ -
    (dotProduct (hessProdCubicMat ω_star *ᵥ v₂) v₁) * a₂ + 3 * prodCubic ω_star * a₁
  let q20 := -(dotProduct (gradProdCubic v₁) v₁) + dotProduct (hessProdCubicMat ω_star *ᵥ v₁) ω_star
  let q11 := -(dotProduct (hessProdCubicMat v₁ *ᵥ v₂) v₁) + dotProduct (hessProdCubicMat ω_star *ᵥ v₂) ω_star
  let q02 := -(dotProduct (gradProdCubic v₂) v₁)
  let c30 := dotProduct (gradProdCubic v₁) ω_star
  let c21 := dotProduct (hessProdCubicMat v₁ *ᵥ v₂) ω_star
  let c12 := dotProduct (gradProdCubic v₂) ω_star
  have hN1_exp : ∀ a₁ a₂ : ℝ, N1 a₁ a₂ = L1 a₁ a₂ + (q20 * a₁ ^ 2 + q11 * a₁ * a₂ + q02 * a₂ ^ 2) +
      (c30 * a₁ ^ 3 + c21 * a₁ ^ 2 * a₂ + c12 * a₁ * a₂ ^ 2 + 0 * a₂ ^ 3) := by
    intro a₁ a₂
    have hgw := gradProdCubic_add ω_star (a₁ • v₁ + a₂ • v₂)
    have hgh := gradProdCubic_add (a₁ • v₁) (a₂ • v₂)
    have hhess_smul : hessProdCubicMat (a₁ • v₁) *ᵥ v₂ = a₁ • (hessProdCubicMat v₁ *ᵥ v₂) := by
      ext i
      rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl <;>
        (simp only [Pi.smul_apply, smul_eq_mul, hessProdCubicMat, mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
    dsimp only [N1, L1, w, q20, q11, q02, c30, c21, c12]
    have h_eq : ω_star + a₁ • v₁ + a₂ • v₂ = ω_star + (a₁ • v₁ + a₂ • v₂) := by abel
    rw [h_eq, hgw, hgh, gradProdCubic_smul, gradProdCubic_smul]
    simp only [add_dotProduct, mulVec_add, mulVec_smul, smul_dotProduct, smul_eq_mul, hgrad_v1, hgrad_ω]
    rw [hhess_smul, smul_dotProduct, smul_dotProduct]; simp only [smul_eq_mul]; ring
  let C_L := |dotProduct (hessProdCubicMat ω_star *ᵥ v₁) v₁| + |dotProduct (hessProdCubicMat ω_star *ᵥ v₂) v₁| + 3 * |prodCubic ω_star|
  let C_Q := 2 * |q20| + |q11| + 2 * |q02|
  let C_C := 3 * |c30| + 3 * |c21| + 3 * |c12| + 3 * |(0 : ℝ)|
  let C_ang := 4 * C_L + 2 * C_Q + 2 * C_C + 1
  have hCang_pos : 0 < C_ang := by dsimp only [C_ang, C_L, C_Q, C_C]; positivity
  refine ⟨C_ang, hCang_pos, ?_⟩
  intro ρ s₁ s₂ t₁ t₂ hρ_pos hρ_half hs1 hs2 ht1 ht2 _ _ _
  let D₁ := Real.sqrt (1 + s₁ ^ 2 + s₂ ^ 2); let D₂ := Real.sqrt (1 + t₁ ^ 2 + t₂ ^ 2)
  have hD2_ge : 1 ≤ D₂ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg t₁, sq_nonneg t₂])
  let Qs := q20 * s₁ ^ 2 + q11 * s₁ * s₂ + q02 * s₂ ^ 2
  let Qt := q20 * t₁ ^ 2 + q11 * t₁ * t₂ + q02 * t₂ ^ 2
  let Cs := c30 * s₁ ^ 3 + c21 * s₁ ^ 2 * s₂ + c12 * s₁ * s₂ ^ 2 + 0 * s₂ ^ 3
  let Ct := c30 * t₁ ^ 3 + c21 * t₁ ^ 2 * t₂ + c12 * t₁ * t₂ ^ 2 + 0 * t₂ ^ 3
  have hrew3 : ((1 / D₁) * N1 s₁ s₂ - L1 s₁ s₂) - ((1 / D₂) * N1 t₁ t₂ - L1 t₁ t₂) =
      (1 / D₁ - 1 / D₂) * L1 s₁ s₂ + (1 / D₂ - 1) * (L1 s₁ s₂ - L1 t₁ t₂) +
      (1 / D₁ - 1 / D₂) * (Qs + Cs) + (1 / D₂) * ((Qs - Qt) + (Cs - Ct)) := by
    dsimp only [Qs, Qt, Cs, Ct]; rw [hN1_exp s₁ s₂, hN1_exp t₁ t₂]; ring
  change |((1 / D₁) * N1 s₁ s₂ - L1 s₁ s₂) - ((1 / D₂) * N1 t₁ t₂ - L1 t₁ t₂)| ≤ _
  rw [hrew3]
  have h1D_lip := inv_sqrt_one_add_sq_lip (le_of_lt hρ_pos) hs1 hs2 ht1 ht2
  have h0ρ : |(0 : ℝ)| ≤ ρ := by rw [abs_zero]; exact le_of_lt hρ_pos
  have h1D2_sub1 : |1 / D₂ - 1| ≤ 2 * ρ ^ 2 := by
    have h := inv_sqrt_one_add_sq_lip (le_of_lt hρ_pos) ht1 ht2 h0ρ h0ρ
    simp only [zero_pow two_ne_zero, add_zero, Real.sqrt_one, div_one, sub_zero] at h
    change |1 / D₂ - 1| ≤ ρ * (|t₁| + |t₂|) at h
    nlinarith only [h, ht1, ht2, hρ_pos]
  have h1D2_le1 : |1 / D₂| ≤ 1 := by
    rw [abs_of_pos (div_pos one_pos (by linarith only [hD2_ge])), div_le_one (by linarith only [hD2_ge])]; exact hD2_ge
  have hLs_le : |L1 s₁ s₂| ≤ C_L * ρ := by
    dsimp only [L1, C_L]
    have h1 := abs_add_le (-(dotProduct (hessProdCubicMat ω_star *ᵥ v₁) v₁) * s₁ -
      (dotProduct (hessProdCubicMat ω_star *ᵥ v₂) v₁) * s₂) (3 * prodCubic ω_star * s₁)
    have h2 := abs_sub (-(dotProduct (hessProdCubicMat ω_star *ᵥ v₁) v₁) * s₁)
      ((dotProduct (hessProdCubicMat ω_star *ᵥ v₂) v₁) * s₂)
    simp only [abs_mul, abs_neg, show |(3 : ℝ)| = 3 by norm_num] at h1 h2
    nlinarith only [h1, h2, hs1, hs2, abs_nonneg (dotProduct (hessProdCubicMat ω_star *ᵥ v₁) v₁),
      abs_nonneg (dotProduct (hessProdCubicMat ω_star *ᵥ v₂) v₁), abs_nonneg (prodCubic ω_star)]
  have hL_diff : |L1 s₁ s₂ - L1 t₁ t₂| ≤ C_L * (|s₁ - t₁| + |s₂ - t₂|) := by
    have hrew2 : L1 s₁ s₂ - L1 t₁ t₂ = -(dotProduct (hessProdCubicMat ω_star *ᵥ v₁) v₁) * (s₁ - t₁) -
        (dotProduct (hessProdCubicMat ω_star *ᵥ v₂) v₁) * (s₂ - t₂) + 3 * prodCubic ω_star * (s₁ - t₁) := by
      dsimp only [L1]; ring
    rw [hrew2]
    have h1 := abs_add_le (-(dotProduct (hessProdCubicMat ω_star *ᵥ v₁) v₁) * (s₁ - t₁) -
      (dotProduct (hessProdCubicMat ω_star *ᵥ v₂) v₁) * (s₂ - t₂)) (3 * prodCubic ω_star * (s₁ - t₁))
    have h2 := abs_sub (-(dotProduct (hessProdCubicMat ω_star *ᵥ v₁) v₁) * (s₁ - t₁))
      ((dotProduct (hessProdCubicMat ω_star *ᵥ v₂) v₁) * (s₂ - t₂))
    simp only [abs_mul, abs_neg, show |(3 : ℝ)| = 3 by norm_num] at h1 h2
    dsimp only [C_L]
    nlinarith only [h1, h2, abs_nonneg (s₁ - t₁), abs_nonneg (s₂ - t₂),
      abs_nonneg (dotProduct (hessProdCubicMat ω_star *ᵥ v₁) v₁),
      abs_nonneg (dotProduct (hessProdCubicMat ω_star *ᵥ v₂) v₁), abs_nonneg (prodCubic ω_star)]
  have hQ_diff : |Qs - Qt| ≤ C_Q * ρ * (|s₁ - t₁| + |s₂ - t₂|) := quad2_lip_bound q20 q11 q02 hs1 hs2 ht1 ht2
  have hC_diff : |Cs - Ct| ≤ C_C * ρ ^ 2 * (|s₁ - t₁| + |s₂ - t₂|) := cubic2_lip_bound c30 c21 c12 0 hs1 hs2 ht1 ht2
  have hQC_le : |Qs + Cs| ≤ C_Q + C_C := by
    have hs1' : |s₁| ≤ 1 := by linarith only [hs1, hρ_half]
    have hs2' : |s₂| ≤ 1 := by linarith only [hs2, hρ_half]
    have h1 : |Qs| ≤ C_Q := by
      dsimp only [Qs, C_Q]
      have ha := abs_add_le (q20 * s₁ ^ 2 + q11 * s₁ * s₂) (q02 * s₂ ^ 2)
      have hb := abs_add_le (q20 * s₁ ^ 2) (q11 * s₁ * s₂)
      simp only [abs_mul, abs_pow] at ha hb
      have hs1sq : |s₁| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg s₁) hs1'
      have hs2sq : |s₂| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg s₂) hs2'
      have hs12 : |s₁| * |s₂| ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hs1' (abs_nonneg s₂)) (by rw [one_mul]; exact hs2')
      nlinarith only [ha, hb, hs1sq, hs2sq, hs12, abs_nonneg q20, abs_nonneg q11, abs_nonneg q02]
    have h2 : |Cs| ≤ C_C := by
      dsimp only [Cs, C_C]
      simp only [zero_mul, add_zero, abs_zero, mul_zero]
      have hb := abs_add_le (c30 * s₁ ^ 3 + c21 * s₁ ^ 2 * s₂) (c12 * s₁ * s₂ ^ 2)
      have hc := abs_add_le (c30 * s₁ ^ 3) (c21 * s₁ ^ 2 * s₂)
      simp only [abs_mul, abs_pow] at hb hc
      have hs1_3 : |s₁| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg s₁) hs1'
      have hs21 : |s₁| ^ 2 * |s₂| ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg s₁) hs1') (abs_nonneg s₂)) (by rw [one_mul]; exact hs2')
      have hs12 : |s₁| * |s₂| ^ 2 ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_right hs1' (pow_nonneg (abs_nonneg s₂) 2)) (by rw [one_mul]; exact pow_le_one₀ (abs_nonneg s₂) hs2')
      nlinarith only [hb, hc, hs1_3, hs21, hs12, abs_nonneg c30, abs_nonneg c21, abs_nonneg c12]
    linarith only [h1, h2, abs_add_le Qs Cs]
  have hρ2 : ρ ^ 2 ≤ ρ := by nlinarith only [hρ_pos, hρ_half]
  have hρds_nn : 0 ≤ ρ * (|s₁ - t₁| + |s₂ - t₂|) :=
    mul_nonneg (le_of_lt hρ_pos) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have h2ρ2_nn : 0 ≤ 2 * ρ ^ 2 := mul_nonneg (by norm_num) (sq_nonneg ρ)
  have hCL0 : 0 ≤ C_L := by
    dsimp only [C_L]
    linarith only [abs_nonneg (dotProduct (hessProdCubicMat ω_star *ᵥ v₁) v₁),
      abs_nonneg (dotProduct (hessProdCubicMat ω_star *ᵥ v₂) v₁), abs_nonneg (prodCubic ω_star)]
  have hCC0 : 0 ≤ C_C := by
    dsimp only [C_C]
    linarith only [abs_nonneg c30, abs_nonneg c21, abs_nonneg c12, abs_nonneg (0 : ℝ)]
  have hCL_nn : 0 ≤ C_L * (|s₁ - t₁| + |s₂ - t₂|) := mul_nonneg hCL0 (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hCC_nn : 0 ≤ C_C * (|s₁ - t₁| + |s₂ - t₂|) := mul_nonneg hCC0 (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have ht1' : |(1 / D₁ - 1 / D₂) * L1 s₁ s₂| ≤ C_L * ρ * (|s₁ - t₁| + |s₂ - t₂|) := by
    rw [abs_mul]; have hmul := mul_le_mul h1D_lip hLs_le (abs_nonneg _) hρds_nn
    have h1 : ρ * (|s₁ - t₁| + |s₂ - t₂|) * (C_L * ρ) = C_L * (|s₁ - t₁| + |s₂ - t₂|) * ρ ^ 2 := by ring
    have h2 := mul_le_mul_of_nonneg_left hρ2 hCL_nn
    linarith only [hmul, h1, h2, show C_L * (|s₁ - t₁| + |s₂ - t₂|) * ρ = C_L * ρ * (|s₁ - t₁| + |s₂ - t₂|) by ring]
  have ht2' : |(1 / D₂ - 1) * (L1 s₁ s₂ - L1 t₁ t₂)| ≤ 2 * C_L * ρ * (|s₁ - t₁| + |s₂ - t₂|) := by
    rw [abs_mul]; have hmul := mul_le_mul h1D2_sub1 hL_diff (abs_nonneg _) h2ρ2_nn
    have h1 : 2 * ρ ^ 2 * (C_L * (|s₁ - t₁| + |s₂ - t₂|)) = 2 * (C_L * (|s₁ - t₁| + |s₂ - t₂|) * ρ ^ 2) := by ring
    have h2 := mul_le_mul_of_nonneg_left hρ2 hCL_nn
    linarith only [hmul, h1, h2, show 2 * (C_L * (|s₁ - t₁| + |s₂ - t₂|) * ρ) = 2 * C_L * ρ * (|s₁ - t₁| + |s₂ - t₂|) by ring]
  have ht3' : |(1 / D₁ - 1 / D₂) * (Qs + Cs)| ≤ (C_Q + C_C) * ρ * (|s₁ - t₁| + |s₂ - t₂|) := by
    rw [abs_mul]; have hmul := mul_le_mul h1D_lip hQC_le (abs_nonneg _) hρds_nn
    linarith only [hmul, show ρ * (|s₁ - t₁| + |s₂ - t₂|) * (C_Q + C_C) = (C_Q + C_C) * ρ * (|s₁ - t₁| + |s₂ - t₂|) by ring]
  have ht4' : |(1 / D₂) * ((Qs - Qt) + (Cs - Ct))| ≤ (C_Q + C_C) * ρ * (|s₁ - t₁| + |s₂ - t₂|) := by
    rw [abs_mul]
    have hsum : |(Qs - Qt) + (Cs - Ct)| ≤ (C_Q + C_C) * ρ * (|s₁ - t₁| + |s₂ - t₂|) := by
      have ha := abs_add_le (Qs - Qt) (Cs - Ct)
      have h2 := mul_le_mul_of_nonneg_left hρ2 hCC_nn
      linarith only [ha, hQ_diff, hC_diff, h2,
        show C_C * (|s₁ - t₁| + |s₂ - t₂|) * ρ ^ 2 = C_C * ρ ^ 2 * (|s₁ - t₁| + |s₂ - t₂|) by ring,
        show C_C * (|s₁ - t₁| + |s₂ - t₂|) * ρ = C_C * ρ * (|s₁ - t₁| + |s₂ - t₂|) by ring]
    exact le_trans (mul_le_mul_of_nonneg_right h1D2_le1 (abs_nonneg _)) (by rw [one_mul]; exact hsum)
  have ha := abs_add_le ((1 / D₁ - 1 / D₂) * L1 s₁ s₂ + (1 / D₂ - 1) * (L1 s₁ s₂ - L1 t₁ t₂) +
    (1 / D₁ - 1 / D₂) * (Qs + Cs)) (1 / D₂ * (Qs - Qt + (Cs - Ct)))
  have hb := abs_add_le ((1 / D₁ - 1 / D₂) * L1 s₁ s₂ + (1 / D₂ - 1) * (L1 s₁ s₂ - L1 t₁ t₂))
    ((1 / D₁ - 1 / D₂) * (Qs + Cs))
  have hc := abs_add_le ((1 / D₁ - 1 / D₂) * L1 s₁ s₂) ((1 / D₂ - 1) * (L1 s₁ s₂ - L1 t₁ t₂))
  have hcl_nn : 0 ≤ C_L * ρ * (|s₁ - t₁| + |s₂ - t₂|) := by
    have := mul_nonneg (le_of_lt hρ_pos) hCL_nn
    linarith only [this, show ρ * (C_L * (|s₁ - t₁| + |s₂ - t₂|)) = C_L * ρ * (|s₁ - t₁| + |s₂ - t₂|) by ring]
  dsimp only [C_ang]
  linarith only [ha, hb, hc, ht1', ht2', ht3', ht4', hρds_nn, hcl_nn]

/-- Component 1 (first angular coordinate) Lipschitz remainder bound for `chartField`.
Component 2 follows immediately by swapping `(e₁, e₂)` via `sphereChart_swap`! -/
lemma chartField_ang1_lip {W : Matrix (Fin 3) (Fin 3) ℝ} {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (B : ProductCubicBlowUp W F) {ω_star u_star e₁ e₂ : Fin 3 → ℝ}
    (hcrit : IsEllipsoidCrit W ω_star)
    (hu_eq : u_star = (mkSPD3Root B.hW).B *ᵥ ω_star)
    (hu : dotProduct u_star u_star = 1) (he₁ : dotProduct e₁ e₁ = 1) (he₂ : dotProduct e₂ e₂ = 1)
    (hu1 : dotProduct u_star e₁ = 0) (hu2 : dotProduct u_star e₂ = 0) (h12 : dotProduct e₁ e₂ = 0)
    {δ_lip : ℝ} (hδ : 0 < δ_lip) :
    ∃ κ₁ ρ₁ : ℝ, 0 < κ₁ ∧ κ₁ ≤ 1 ∧ 0 < ρ₁ ∧ ρ₁ ≤ 1 / 2 ∧ ρ₁ < B.r₀ ∧
      ∀ {κ ρ : ℝ}, 0 < κ → κ ≤ κ₁ → 0 < ρ → ρ ≤ ρ₁ →
        ∀ q₁ ∈ ball (0 : Fin 3 → ℝ) (κ * ρ), ∀ q₂ ∈ ball (0 : Fin 3 → ℝ) (κ * ρ),
          |(chartField B u_star e₁ e₂ κ q₁ - chartField B u_star e₁ e₂ κ q₂ -
            critLinMat ω_star ((mkSPD3Root B.hW).Binv *ᵥ e₁) ((mkSPD3Root B.hW).Binv *ᵥ e₂) *ᵥ (q₁ - q₂)) 1| ≤
            δ_lip * ‖q₁ - q₂‖ := by
  let R := mkSPD3Root B.hW
  let v₁ := R.Binv *ᵥ e₁
  let v₂ := R.Binv *ᵥ e₂
  have hω_eq : R.Binv *ᵥ u_star = ω_star := by rw [hu_eq, mulVec_mulVec, R.hBinv_B, one_mulVec]
  have hgrad_v1 : dotProduct (gradProdCubic ω_star) v₁ = 0 := by
    have h0 : dotProduct ω_star (W *ᵥ v₁) = 0 := by
      rw [← R.dot_B, ← hu_eq]; dsimp only [v₁]; rw [mulVec_mulVec, R.hB_Binv, one_mulVec]; exact hu1
    rw [hcrit.2, smul_dotProduct, dotProduct_comm, symm_bilin_comm B.hW.1 v₁ ω_star, h0, smul_zero]
  obtain ⟨M_E, L_E, hME_pos, hLE_pos, hrem_b⟩ := chartRem_bounds B hu he₁ he₂ hu1 hu2 h12
  obtain ⟨C_ang, hCang_pos, hΨ_lip⟩ := ang1Psi_lip ω_star v₁ v₂ hgrad_v1
  let w := fun s₁ s₂ : ℝ => ω_star + s₁ • v₁ + s₂ • v₂
  let N1 := fun s₁ s₂ : ℝ => -(dotProduct (gradProdCubic (w s₁ s₂)) v₁) + s₁ * dotProduct (gradProdCubic (w s₁ s₂)) ω_star
  let L1 := fun s₁ s₂ : ℝ => -(dotProduct (hessProdCubicMat ω_star *ᵥ v₁) v₁) * s₁ -
    (dotProduct (hessProdCubicMat ω_star *ᵥ v₂) v₁) * s₂ + 3 * prodCubic ω_star * s₁
  let M_off := 12 * M_E + 1
  have hMoff_pos : 0 < M_off := by dsimp only [M_off]; positivity
  let κ₁ := min 1 (δ_lip / (2 * M_off))
  have hκ1_pos : 0 < κ₁ := lt_min one_pos (div_pos hδ (by positivity))
  let K_1 := 2 * C_ang + 24 * M_E + 12 * L_E + 1
  have hK1_pos : 0 < K_1 := by dsimp only [K_1]; positivity
  let ρ₁ := min (1 / 2) (min (B.r₀ / 2) (δ_lip / (2 * K_1)))
  have hρ1_pos : 0 < ρ₁ := lt_min (by norm_num) (lt_min (div_pos B.hr₀ (by norm_num)) (div_pos hδ (by positivity)))
  refine ⟨κ₁, ρ₁, hκ1_pos, min_le_left _ _, hρ1_pos, min_le_left _ _,
    lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self B.hr₀), ?_⟩
  intro κ ρ hκ_pos hκ_le hρ_pos hρ_le q₁ hq₁ q₂ hq₂
  have hκ_le1 : κ ≤ 1 := le_trans hκ_le (min_le_left _ _)
  have hρ_half : ρ ≤ 1 / 2 := le_trans hρ_le (min_le_left _ _)
  have hκρ_lt : κ * ρ < B.r₀ := by
    have h1 : ρ ≤ B.r₀ / 2 := le_trans hρ_le (le_trans (min_le_right _ _) (min_le_left _ _))
    nlinarith only [h1, hκ_pos, hκ_le1, hρ_pos, B.hr₀]
  have hκ_off : κ * M_off ≤ δ_lip / 2 := by
    have h1 : κ ≤ δ_lip / (2 * M_off) := le_trans hκ_le (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hMoff_pos)
    have h3 : δ_lip / (2 * M_off) * M_off = δ_lip / 2 := by field_simp [ne_of_gt hMoff_pos]
    linarith only [h2, h3]
  have hρ_K1 : ρ * K_1 ≤ δ_lip / 2 := by
    have h1 : ρ ≤ δ_lip / (2 * K_1) := le_trans hρ_le (le_trans (min_le_right _ _) (min_le_right _ _))
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hK1_pos)
    have h3 : δ_lip / (2 * K_1) * K_1 = δ_lip / 2 := by field_simp [ne_of_gt hK1_pos]
    linarith only [h2, h3]
  obtain ⟨hE1_n, _, _, hE_diff⟩ := hrem_b hκ_pos hκ_le1 hρ_pos hρ_half hκρ_lt q₁ hq₁ q₂ hq₂
  let r₁ := q₁ 0; let r₂ := q₂ 0
  let s₁ := q₁ 1 / κ; let s₂ := q₁ 2 / κ; let t₁ := q₂ 1 / κ; let t₂ := q₂ 2 / κ
  let Δ := ‖q₁ - q₂‖
  have hq1_n : ‖q₁‖ < κ * ρ := by simpa [Metric.mem_ball, dist_zero_right] using hq₁
  have hq2_n : ‖q₂‖ < κ * ρ := by simpa [Metric.mem_ball, dist_zero_right] using hq₂
  have hr2 : |r₂| ≤ κ * ρ := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm q₂ 0) (le_of_lt hq2_n)
  have hs1 : |s₁| ≤ ρ := by dsimp only [s₁]; rw [abs_div, abs_of_pos hκ_pos, div_le_iff₀ hκ_pos]; linarith only [hq1_n, show |q₁ 1| ≤ ‖q₁‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm q₁ 1]
  have hs2 : |s₂| ≤ ρ := by dsimp only [s₂]; rw [abs_div, abs_of_pos hκ_pos, div_le_iff₀ hκ_pos]; linarith only [hq1_n, show |q₁ 2| ≤ ‖q₁‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm q₁ 2]
  have ht1 : |t₁| ≤ ρ := by dsimp only [t₁]; rw [abs_div, abs_of_pos hκ_pos, div_le_iff₀ hκ_pos]; linarith only [hq2_n, show |q₂ 1| ≤ ‖q₂‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm q₂ 1]
  have ht2 : |t₂| ≤ ρ := by dsimp only [t₂]; rw [abs_div, abs_of_pos hκ_pos, div_le_iff₀ hκ_pos]; linarith only [hq2_n, show |q₂ 2| ≤ ‖q₂‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm q₂ 2]
  have hdr : |r₁ - r₂| ≤ Δ := by simpa [r₁, r₂, Δ, Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (q₁ - q₂) 0
  have hds1 : |s₁ - t₁| ≤ Δ / κ := by dsimp only [s₁, t₁]; rw [← sub_div, abs_div, abs_of_pos hκ_pos]; exact div_le_div_of_nonneg_right (by simpa [Δ, Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (q₁ - q₂) 1) (le_of_lt hκ_pos)
  have hds2 : |s₂ - t₂| ≤ Δ / κ := by dsimp only [s₂, t₂]; rw [← sub_div, abs_div, abs_of_pos hκ_pos]; exact div_le_div_of_nonneg_right (by simpa [Δ, Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (q₁ - q₂) 2) (le_of_lt hκ_pos)
  have hds_sum : |s₁ - t₁| + |s₂ - t₂| ≤ 2 * Δ / κ := by linarith only [hds1, hds2, show Δ / κ + Δ / κ = 2 * Δ / κ by ring]
  let D₁ := Real.sqrt (1 + s₁ ^ 2 + s₂ ^ 2); let D₂ := Real.sqrt (1 + t₁ ^ 2 + t₂ ^ 2)
  let u₁ := sphereChart u_star e₁ e₂ s₁ s₂; let u₂ := sphereChart u_star e₁ e₂ t₁ t₂
  let E₁ := R.B *ᵥ B.rem (max r₁ 0) (R.Binv *ᵥ u₁); let E₂ := R.B *ᵥ B.rem (max r₂ 0) (R.Binv *ᵥ u₂)
  have hD1_ge : 1 ≤ D₁ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg s₁, sq_nonneg s₂])
  have hD2_ge : 1 ≤ D₂ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg t₁, sq_nonneg t₂])
  have hD1_le : D₁ ≤ 2 := by
    calc D₁ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by have h1 : s₁ ^ 2 ≤ (1/2)^2 := by rw [← sq_abs]; nlinarith only [hs1, hρ_half, abs_nonneg s₁]
                                                   have h2 : s₂ ^ 2 ≤ (1/2)^2 := by rw [← sq_abs]; nlinarith only [hs2, hρ_half, abs_nonneg s₂]
                                                   linarith only [h1, h2])
      _ = 2 := by norm_num
  have hD2_le : D₂ ≤ 2 := by
    calc D₂ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by have h1 : t₁ ^ 2 ≤ (1/2)^2 := by rw [← sq_abs]; nlinarith only [ht1, hρ_half, abs_nonneg t₁]
                                                   have h2 : t₂ ^ 2 ≤ (1/2)^2 := by rw [← sq_abs]; nlinarith only [ht2, hρ_half, abs_nonneg t₂]
                                                   linarith only [h1, h2])
      _ = 2 := by norm_num
  have hD_diff : |D₁ - D₂| ≤ 2 * ρ * Δ / κ := by
    have hsq : (D₁ - D₂) * (D₁ + D₂) = (s₁ - t₁) * (s₁ + t₁) + (s₂ - t₂) * (s₂ + t₂) := by
      have h1 : D₁ ^ 2 - D₂ ^ 2 = (s₁ - t₁) * (s₁ + t₁) + (s₂ - t₂) * (s₂ + t₂) := by
        simp only [D₁, D₂]; rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
      linarith only [h1]
    have hnum : |(D₁ - D₂) * (D₁ + D₂)| ≤ 2 * ρ * (|s₁ - t₁| + |s₂ - t₂|) := by
      rw [hsq]
      have ha1 : |s₁ + t₁| ≤ 2 * ρ := le_trans (abs_add_le _ _) (by linarith only [hs1, ht1])
      have ha2 : |s₂ + t₂| ≤ 2 * ρ := le_trans (abs_add_le _ _) (by linarith only [hs2, ht2])
      have htri := abs_add_le ((s₁ - t₁) * (s₁ + t₁)) ((s₂ - t₂) * (s₂ + t₂))
      rw [abs_mul, abs_mul] at htri
      nlinarith only [htri, ha1, ha2, abs_nonneg (s₁ - t₁), abs_nonneg (s₂ - t₂)]
    rw [abs_mul, abs_of_pos (by linarith only [hD1_ge, hD2_ge] : 0 < D₁ + D₂)] at hnum
    have hle : |D₁ - D₂| ≤ ρ * (|s₁ - t₁| + |s₂ - t₂|) := by nlinarith only [hnum, hD1_ge, hD2_ge, abs_nonneg (D₁ - D₂)]
    have hmul := mul_le_mul_of_nonneg_left hds_sum (le_of_lt hρ_pos)
    linarith only [hle, hmul, show ρ * (2 * Δ / κ) = 2 * ρ * Δ / κ by ring]
  -- Exact rewrite of Component 1 minus its linear part.
  have hcomp1 : ∀ (r a₁ a₂ : ℝ),
      let D := Real.sqrt (1 + a₁ ^ 2 + a₂ ^ 2)
      let u := sphereChart u_star e₁ e₂ a₁ a₂
      let ω := R.Binv *ᵥ u
      let g := -R.Binv *ᵥ gradProdCubic ω + r • (R.B *ᵥ B.rem (max r 0) ω)
      D * (dotProduct g e₁ - a₁ * dotProduct g u_star) =
        (1 / D) * N1 a₁ a₂ + r * (D * (dotProduct (R.B *ᵥ B.rem (max r 0) ω) e₁ -
          a₁ * dotProduct (R.B *ᵥ B.rem (max r 0) ω) u_star)) := fun r a₁ a₂ => by
    intro D u ω g
    have hD_pos : 0 < D := Real.sqrt_pos.mpr (by linarith only [sq_nonneg a₁, sq_nonneg a₂])
    have hω_w : ω = (1 / D) • w a₁ a₂ := by
      dsimp only [ω, u, sphereChart, w]; rw [mulVec_smul, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, hω_eq]
    have h_e1 : dotProduct (-R.Binv *ᵥ gradProdCubic ω) e₁ = -((1 / D) ^ 2 * dotProduct (gradProdCubic (w a₁ a₂)) v₁) := by
      rw [neg_mulVec, neg_dotProduct, dotProduct_comm (R.Binv *ᵥ gradProdCubic ω) e₁,
        symm_bilin_comm R.hBinv_symm e₁ (gradProdCubic ω), hω_w, gradProdCubic_smul,
        smul_dotProduct, smul_eq_mul]
    have h_us : dotProduct (-R.Binv *ᵥ gradProdCubic ω) u_star = -((1 / D) ^ 2 * dotProduct (gradProdCubic (w a₁ a₂)) ω_star) := by
      rw [neg_mulVec, neg_dotProduct, dotProduct_comm (R.Binv *ᵥ gradProdCubic ω) u_star,
        symm_bilin_comm R.hBinv_symm u_star (gradProdCubic ω), hω_eq, hω_w,
        gradProdCubic_smul, smul_dotProduct, smul_eq_mul]
    dsimp only [g, N1]
    rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, h_e1, h_us]
    field_simp [ne_of_gt hD_pos]; ring
  let Ψ₁ := (1 / D₁) * N1 s₁ s₂ - L1 s₁ s₂
  let Ψ₂ := (1 / D₂) * N1 t₁ t₂ - L1 t₁ t₂
  have hΨ_diff : |κ * Ψ₁ - κ * Ψ₂| ≤ 2 * C_ang * ρ * Δ := by
    rw [← mul_sub, abs_mul, abs_of_pos hκ_pos]
    have htri : |Ψ₁ - Ψ₂| ≤ C_ang * ρ * (|s₁ - t₁| + |s₂ - t₂|) :=
      hΨ_lip hρ_pos hρ_half hs1 hs2 ht1 ht2
    have hmul := mul_le_mul_of_nonneg_left htri (le_of_lt hκ_pos)
    have hmul2 := mul_le_mul_of_nonneg_left hds_sum (mul_nonneg (le_of_lt hκ_pos) (mul_nonneg (le_of_lt hCang_pos) (le_of_lt hρ_pos)))
    have hsimp : κ * (C_ang * ρ) * (2 * Δ / κ) = 2 * C_ang * ρ * Δ := by
      have hne := ne_of_gt hκ_pos; field_simp [hne]
    linarith only [hmul, hmul2, hsimp,
      show κ * (C_ang * ρ * (|s₁ - t₁| + |s₂ - t₂|)) = κ * (C_ang * ρ) * (|s₁ - t₁| + |s₂ - t₂|) by ring]
  -- Remainder term `h_i = D_i * (E_i · e₁ - s_i * (E_i · u*))`
  let h₁ := D₁ * (dotProduct E₁ e₁ - s₁ * dotProduct E₁ u_star)
  let h₂ := D₂ * (dotProduct E₂ e₁ - t₁ * dotProduct E₂ u_star)
  have hu_n : ‖u_star‖ ≤ 1 := unit_norm_le_one hu
  have he1_n : ‖e₁‖ ≤ 1 := unit_norm_le_one he₁
  have hE1_e1 : |dotProduct E₁ e₁| ≤ 3 * M_E := by
    have ha := dotProduct_abs_le_three_mul_norm E₁ e₁
    have hb := mul_le_mul hE1_n he1_n (norm_nonneg e₁) (le_of_lt hME_pos)
    linarith only [ha, hb]
  have hE1_us : |dotProduct E₁ u_star| ≤ 3 * M_E := by
    have ha := dotProduct_abs_le_three_mul_norm E₁ u_star
    have hb := mul_le_mul hE1_n hu_n (norm_nonneg u_star) (le_of_lt hME_pos)
    linarith only [ha, hb]
  have hh1 : |h₁| ≤ 12 * M_E := by
    dsimp only [h₁]; rw [abs_mul, abs_of_pos (by linarith only [hD1_ge] : 0 < D₁)]
    have hsub : |dotProduct E₁ e₁ - s₁ * dotProduct E₁ u_star| ≤ 6 * M_E := by
      have ha := abs_sub (dotProduct E₁ e₁) (s₁ * dotProduct E₁ u_star); rw [abs_mul] at ha
      have hs1' : |s₁| ≤ 1 := by linarith only [hs1, hρ_half]
      have hb := mul_le_mul hs1' hE1_us (abs_nonneg _) (by norm_num)
      linarith only [ha, hb, hE1_e1]
    nlinarith only [hD1_le, hD1_ge, hsub, hME_pos]
  have hhd : |h₁ - h₂| ≤ (24 * M_E + 12 * L_E) * Δ / κ := by
    have hrew : h₁ - h₂ = (D₁ - D₂) * (dotProduct E₁ e₁ - s₁ * dotProduct E₁ u_star) +
        D₂ * (dotProduct (E₁ - E₂) e₁ - (s₁ - t₁) * dotProduct E₁ u_star - t₁ * dotProduct (E₁ - E₂) u_star) := by
      dsimp only [h₁, h₂]; rw [sub_dotProduct, sub_dotProduct]; ring
    rw [hrew]
    have ht1' : |(D₁ - D₂) * (dotProduct E₁ e₁ - s₁ * dotProduct E₁ u_star)| ≤ 6 * M_E * Δ / κ := by
      rw [abs_mul]
      have hsub : |dotProduct E₁ e₁ - s₁ * dotProduct E₁ u_star| ≤ 6 * M_E := by
        have ha := abs_sub (dotProduct E₁ e₁) (s₁ * dotProduct E₁ u_star); rw [abs_mul] at ha
        have hs1' : |s₁| ≤ 1 := by linarith only [hs1, hρ_half]
        have hb := mul_le_mul hs1' hE1_us (abs_nonneg _) (by norm_num)
        linarith only [ha, hb, hE1_e1]
      have h2ρ_nn : 0 ≤ 2 * ρ * Δ / κ := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hρ_pos)) (norm_nonneg _)) (le_of_lt hκ_pos)
      have hmul := mul_le_mul hD_diff hsub (abs_nonneg _) h2ρ_nn
      have hdk : 0 ≤ M_E * (Δ / κ) := mul_nonneg (le_of_lt hME_pos) (div_nonneg (norm_nonneg _) (le_of_lt hκ_pos))
      have h1 : 2 * ρ * Δ / κ * (6 * M_E) = 12 * ρ * (M_E * (Δ / κ)) := by ring
      have h2 : 6 * M_E * Δ / κ = 6 * (M_E * (Δ / κ)) := by ring
      nlinarith only [hmul, h1, h2, hρ_half, hdk]
    have hLE_nn : 0 ≤ L_E * Δ / κ := div_nonneg (mul_nonneg (le_of_lt hLE_pos) (norm_nonneg _)) (le_of_lt hκ_pos)
    have hEe1_d : |dotProduct (E₁ - E₂) e₁| ≤ 3 * L_E * Δ / κ := by
      have h1 := dotProduct_abs_le_three_mul_norm (E₁ - E₂) e₁
      have h2 := mul_le_mul hE_diff he1_n (norm_nonneg _) hLE_nn
      linarith only [h1, h2, show 3 * (L_E * Δ / κ * 1) = 3 * L_E * Δ / κ by ring]
    have hEus_d : |dotProduct (E₁ - E₂) u_star| ≤ 3 * L_E * Δ / κ := by
      have h1 := dotProduct_abs_le_three_mul_norm (E₁ - E₂) u_star
      have h2 := mul_le_mul hE_diff hu_n (norm_nonneg _) hLE_nn
      linarith only [h1, h2, show 3 * (L_E * Δ / κ * 1) = 3 * L_E * Δ / κ by ring]
    have ht2' : |D₂ * (dotProduct (E₁ - E₂) e₁ - (s₁ - t₁) * dotProduct E₁ u_star - t₁ * dotProduct (E₁ - E₂) u_star)| ≤
        (6 * M_E + 12 * L_E) * Δ / κ := by
      rw [abs_mul, abs_of_pos (by linarith only [hD2_ge] : 0 < D₂)]
      have ha := abs_sub (dotProduct (E₁ - E₂) e₁ - (s₁ - t₁) * dotProduct E₁ u_star) (t₁ * dotProduct (E₁ - E₂) u_star)
      have hb := abs_sub (dotProduct (E₁ - E₂) e₁) ((s₁ - t₁) * dotProduct E₁ u_star)
      rw [abs_mul] at ha; rw [abs_mul] at hb
      have hst : |s₁ - t₁| * |dotProduct E₁ u_star| ≤ 3 * M_E * Δ / κ := by
        have hmul := mul_le_mul hds1 hE1_us (abs_nonneg _) (div_nonneg (norm_nonneg _) (le_of_lt hκ_pos))
        linarith only [hmul, show Δ / κ * (3 * M_E) = 3 * M_E * Δ / κ by ring]
      have ht1d : |t₁| * |dotProduct (E₁ - E₂) u_star| ≤ 3 * L_E * Δ / κ := by
        have ht1' : |t₁| ≤ 1 := by linarith only [ht1, hρ_half]
        have hmul := mul_le_mul ht1' hEus_d (abs_nonneg _) (by norm_num)
        linarith only [hmul]
      have hinner : |dotProduct (E₁ - E₂) e₁ - (s₁ - t₁) * dotProduct E₁ u_star - t₁ * dotProduct (E₁ - E₂) u_star| ≤
          3 * M_E * Δ / κ + 6 * L_E * Δ / κ := by
        linarith only [ha, hb, hEe1_d, hst, ht1d, show 3 * L_E * Δ / κ + 3 * L_E * Δ / κ = 6 * L_E * Δ / κ by ring]
      have hmul := mul_le_mul hD2_le hinner (abs_nonneg _) (by norm_num)
      linarith only [hmul, show 2 * (3 * M_E * Δ / κ + 6 * L_E * Δ / κ) = (6 * M_E + 12 * L_E) * Δ / κ by ring]
    have hnn : 0 ≤ M_E * Δ / κ := div_nonneg (mul_nonneg (le_of_lt hME_pos) (norm_nonneg _)) (le_of_lt hκ_pos)
    linarith only [ht1', ht2', hnn, abs_add_le ((D₁ - D₂) * (dotProduct E₁ e₁ - s₁ * dotProduct E₁ u_star))
      (D₂ * (dotProduct (E₁ - E₂) e₁ - (s₁ - t₁) * dotProduct E₁ u_star - t₁ * dotProduct (E₁ - E₂) u_star)),
      show (24 * M_E + 12 * L_E) * Δ / κ = 6 * M_E * Δ / κ + (6 * M_E + 12 * L_E) * Δ / κ + 12 * (M_E * Δ / κ) by ring]
  have hrem1 : |κ * (r₁ * h₁) - κ * (r₂ * h₂)| ≤ (κ * M_off + (24 * M_E + 12 * L_E) * ρ) * Δ := by
    have hrew : κ * (r₁ * h₁) - κ * (r₂ * h₂) = κ * (r₁ - r₂) * h₁ + κ * r₂ * (h₁ - h₂) := by ring
    rw [hrew]
    have h1 : |κ * (r₁ - r₂) * h₁| ≤ κ * M_off * Δ := by
      rw [abs_mul, abs_mul, abs_of_pos hκ_pos]
      have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hdr (le_of_lt hκ_pos))
        (le_trans hh1 (show 12 * M_E ≤ M_off by dsimp only [M_off]; linarith only [hME_pos])) (abs_nonneg _)
        (mul_nonneg (le_of_lt hκ_pos) (norm_nonneg _))
      linarith only [hmul, show κ * Δ * M_off = κ * M_off * Δ by ring]
    have h2 : |κ * r₂ * (h₁ - h₂)| ≤ (24 * M_E + 12 * L_E) * ρ * Δ := by
      rw [abs_mul, abs_mul, abs_of_pos hκ_pos]
      have hkr2 : κ * |r₂| ≤ κ * ρ := by nlinarith only [hr2, hκ_pos, hκ_le1, hρ_pos, abs_nonneg r₂]
      have hmul := mul_le_mul hkr2 hhd (abs_nonneg _) (mul_nonneg (le_of_lt hκ_pos) (le_of_lt hρ_pos))
      have hsimp : κ * ρ * ((24 * M_E + 12 * L_E) * Δ / κ) = (24 * M_E + 12 * L_E) * ρ * Δ := by
        field_simp [ne_of_gt hκ_pos]
      linarith only [hmul, hsimp]
    linarith only [h1, h2, abs_add_le (κ * (r₁ - r₂) * h₁) (κ * r₂ * (h₁ - h₂))]
  have hA1 : (critLinMat ω_star v₁ v₂ *ᵥ (q₁ - q₂)) 1 = κ * L1 s₁ s₂ - κ * L1 t₁ t₂ := by
    have hsym2 := symm_bilin_comm (hessProdCubicMat_isSymm ω_star) v₂ v₁
    have hL1_rew : ∀ a₁ a₂ : ℝ, L1 a₁ a₂ = -(dotProduct v₁ (hessProdCubicMat ω_star *ᵥ v₁)) * a₁ -
        (dotProduct v₁ (hessProdCubicMat ω_star *ᵥ v₂)) * a₂ + 3 * prodCubic ω_star * a₁ := fun a₁ a₂ => by
      dsimp only [L1]
      rw [dotProduct_comm (hessProdCubicMat ω_star *ᵥ v₁) v₁, dotProduct_comm (hessProdCubicMat ω_star *ᵥ v₂) v₁]
    rw [hL1_rew s₁ s₂, hL1_rew t₁ t₂]
    have hrow : (critLinMat ω_star v₁ v₂ *ᵥ (q₁ - q₂)) 1 =
        (-(dotProduct v₁ (hessProdCubicMat ω_star *ᵥ v₁)) + 3 * prodCubic ω_star) * (q₁ 1 - q₂ 1) -
        dotProduct v₁ (hessProdCubicMat ω_star *ᵥ v₂) * (q₁ 2 - q₂ 2) := by
      simp only [critLinMat, mulVec, dotProduct, Fin.sum_univ_three, Pi.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hrow]
    dsimp only [s₁, s₂, t₁, t₂]
    have hne := ne_of_gt hκ_pos
    field_simp [hne]; ring
  rw [Pi.sub_apply, Pi.sub_apply, hA1]
  have hrew : chartField B u_star e₁ e₂ κ q₁ 1 - chartField B u_star e₁ e₂ κ q₂ 1 -
      (κ * L1 s₁ s₂ - κ * L1 t₁ t₂) = (κ * Ψ₁ - κ * Ψ₂) + (κ * (r₁ * h₁) - κ * (r₂ * h₂)) := by
    have hc1 := hcomp1 r₁ s₁ s₂; have hc2 := hcomp1 r₂ t₁ t₂
    dsimp only [chartField, Ψ₁, Ψ₂, h₁, h₂, D₁, D₂, u₁, u₂, E₁, E₂] at *
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    have ha1 := mul_assoc κ (Real.sqrt (1 + s₁ ^ 2 + s₂ ^ 2))
      (dotProduct (-R.Binv *ᵥ gradProdCubic (R.Binv *ᵥ sphereChart u_star e₁ e₂ s₁ s₂) +
        r₁ • (R.B *ᵥ B.rem (max r₁ 0) (R.Binv *ᵥ sphereChart u_star e₁ e₂ s₁ s₂))) e₁ -
        s₁ * dotProduct (-R.Binv *ᵥ gradProdCubic (R.Binv *ᵥ sphereChart u_star e₁ e₂ s₁ s₂) +
        r₁ • (R.B *ᵥ B.rem (max r₁ 0) (R.Binv *ᵥ sphereChart u_star e₁ e₂ s₁ s₂))) u_star)
    have ha2 := mul_assoc κ (Real.sqrt (1 + t₁ ^ 2 + t₂ ^ 2))
      (dotProduct (-R.Binv *ᵥ gradProdCubic (R.Binv *ᵥ sphereChart u_star e₁ e₂ t₁ t₂) +
        r₂ • (R.B *ᵥ B.rem (max r₂ 0) (R.Binv *ᵥ sphereChart u_star e₁ e₂ t₁ t₂))) e₁ -
        t₁ * dotProduct (-R.Binv *ᵥ gradProdCubic (R.Binv *ᵥ sphereChart u_star e₁ e₂ t₁ t₂) +
        r₂ • (R.B *ᵥ B.rem (max r₂ 0) (R.Binv *ᵥ sphereChart u_star e₁ e₂ t₁ t₂))) u_star)
    rw [ha1, ha2, hc1, hc2]; ring
  rw [hrew]
  have hle : |κ * Ψ₁ - κ * Ψ₂| + |κ * (r₁ * h₁) - κ * (r₂ * h₂)| ≤ (κ * M_off + ρ * K_1) * Δ := by
    have hnn : 0 ≤ ρ * Δ := mul_nonneg (le_of_lt hρ_pos) (norm_nonneg _)
    dsimp only [K_1]; linarith only [hΨ_diff, hrem1, hnn]
  exact le_trans (abs_add_le _ _) (le_trans hle (mul_le_mul_of_nonneg_right (by linarith only [hκ_off, hρ_K1]) (norm_nonneg _)))

/-- Full 3D Lipschitz remainder bound for `chartField` on `ball 0 (κ * ρ)` combining Component 0,
Component 1, and Component 2 (via `sphereChart_swap` applied to `chartField_ang1_lip`). -/
lemma chartField_lipschitz_remainder {W : Matrix (Fin 3) (Fin 3) ℝ} {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (B : ProductCubicBlowUp W F) {ω_star u_star e₁ e₂ : Fin 3 → ℝ}
    (hcrit : IsEllipsoidCrit W ω_star)
    (hu_eq : u_star = (mkSPD3Root B.hW).B *ᵥ ω_star)
    (hu : dotProduct u_star u_star = 1) (he₁ : dotProduct e₁ e₁ = 1) (he₂ : dotProduct e₂ e₂ = 1)
    (hu1 : dotProduct u_star e₁ = 0) (hu2 : dotProduct u_star e₂ = 0) (h12 : dotProduct e₁ e₂ = 0)
    {δ_lip : ℝ} (hδ : 0 < δ_lip) :
    ∃ κ ρ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 0 < ρ ∧ ρ ≤ 1 / 2 ∧ κ * ρ < B.r₀ ∧
      ∀ q₁ ∈ ball (0 : Fin 3 → ℝ) (κ * ρ), ∀ q₂ ∈ ball (0 : Fin 3 → ℝ) (κ * ρ),
        ‖chartField B u_star e₁ e₂ κ q₁ - chartField B u_star e₁ e₂ κ q₂ -
          critLinMat ω_star ((mkSPD3Root B.hW).Binv *ᵥ e₁) ((mkSPD3Root B.hW).Binv *ᵥ e₂) *ᵥ (q₁ - q₂)‖ ≤
          δ_lip * ‖q₁ - q₂‖ := by
  have h21 : dotProduct e₂ e₁ = 0 := by rw [dotProduct_comm]; exact h12
  obtain ⟨ρ₀, hρ0_pos, hρ0_half, hρ0_lt, hrad⟩ :=
    chartField_radial_lip B hcrit hu_eq hu he₁ he₂ hu1 hu2 h12 hδ
  obtain ⟨κ₁, ρ₁, hκ1_pos, hκ1_le1, hρ1_pos, hρ1_half, hρ1_lt, hang1⟩ :=
    chartField_ang1_lip B hcrit hu_eq hu he₁ he₂ hu1 hu2 h12 hδ
  obtain ⟨κ₂, ρ₂, hκ2_pos, hκ2_le1, hρ2_pos, hρ2_half, hρ2_lt, hang2⟩ :=
    chartField_ang1_lip B hcrit hu_eq hu he₂ he₁ hu2 hu1 h21 hδ
  let κ := min κ₁ κ₂
  let ρ := min ρ₀ (min ρ₁ ρ₂)
  have hκ_pos : 0 < κ := lt_min hκ1_pos hκ2_pos
  have hκ_le1 : κ ≤ 1 := le_trans (min_le_left _ _) hκ1_le1
  have hρ_pos : 0 < ρ := lt_min hρ0_pos (lt_min hρ1_pos hρ2_pos)
  have hρ_half : ρ ≤ 1 / 2 := le_trans (min_le_left _ _) hρ0_half
  have hκρ_lt : κ * ρ < B.r₀ := by
    have h1 : ρ < B.r₀ := lt_of_le_of_lt (min_le_left _ _) hρ0_lt
    nlinarith
  refine ⟨κ, ρ, hκ_pos, hκ_le1, hρ_pos, hρ_half, hκρ_lt, ?_⟩
  intro q₁ hq₁ q₂ hq₂
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_of_lt hδ) (norm_nonneg _))]
  intro i
  rw [Real.norm_eq_abs]
  rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl
  · exact hrad hκ_pos hκ_le1 hρ_pos (min_le_left _ _) q₁ hq₁ q₂ hq₂
  · exact hang1 hκ_pos (min_le_left _ _) hρ_pos (le_trans (min_le_right _ _) (min_le_left _ _)) q₁ hq₁ q₂ hq₂
  · -- Component 2 = Component 1 after swapping `e₁ ↔ e₂` and `q 1 ↔ q 2`!
    let swap : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun q => ![q 0, q 2, q 1]
    have hswap_norm : ∀ q : Fin 3 → ℝ, ‖swap q‖ = ‖q‖ := fun q => by
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg (norm_nonneg q)]; intro k
        rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) k with rfl | rfl | rfl
        · exact norm_le_pi_norm q 0
        · exact norm_le_pi_norm q 2
        · exact norm_le_pi_norm q 1
      · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (swap q))]; intro k
        rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) k with rfl | rfl | rfl
        · simpa [swap] using norm_le_pi_norm (swap q) 0
        · simpa [swap] using norm_le_pi_norm (swap q) 2
        · simpa [swap] using norm_le_pi_norm (swap q) 1
    have hswap_sub : swap q₁ - swap q₂ = swap (q₁ - q₂) := by
      ext k; rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) k with rfl | rfl | rfl <;> simp [swap]
    have hsq1 : swap q₁ ∈ ball (0 : Fin 3 → ℝ) (κ * ρ) := by
      simpa [Metric.mem_ball, dist_zero_right, hswap_norm] using hq₁
    have hsq2 : swap q₂ ∈ ball (0 : Fin 3 → ℝ) (κ * ρ) := by
      simpa [Metric.mem_ball, dist_zero_right, hswap_norm] using hq₂
    have hcf : ∀ q : Fin 3 → ℝ, chartField B u_star e₂ e₁ κ (swap q) 1 = chartField B u_star e₁ e₂ κ q 2 := fun q => by
      dsimp only [chartField, swap]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hsq : 1 + (q 2 / κ) ^ 2 + (q 1 / κ) ^ 2 = 1 + (q 1 / κ) ^ 2 + (q 2 / κ) ^ 2 := by ring
      rw [hsq, sphereChart_swap u_star e₂ e₁ (q 2 / κ) (q 1 / κ)]
    have hA : (critLinMat ω_star ((mkSPD3Root B.hW).Binv *ᵥ e₂) ((mkSPD3Root B.hW).Binv *ᵥ e₁) *ᵥ (swap q₁ - swap q₂)) 1 =
        (critLinMat ω_star ((mkSPD3Root B.hW).Binv *ᵥ e₁) ((mkSPD3Root B.hW).Binv *ᵥ e₂) *ᵥ (q₁ - q₂)) 2 := by
      simp only [critLinMat, swap, mulVec, dotProduct, Fin.sum_univ_three, Pi.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
    have hbound := hang2 hκ_pos (min_le_right _ _) hρ_pos (le_trans (min_le_right _ _) (min_le_right _ _))
      (swap q₁) hsq1 (swap q₂) hsq2
    rw [Pi.sub_apply, Pi.sub_apply, hcf q₁, hcf q₂, hA, hswap_sub, hswap_norm] at hbound
    exact hbound

/-- **Step 4 of O'Keeffe App. D (all 14 critical directions, including the 6 non-isolated axis
curves!)**: for any critical direction `ω*` of `P` on `E_W`, there exist an orthonormal frame
`(u*, e₁, e₂)` and scales `κ, ρ > 0` (`κ * ρ < B.r₀`) such that the blow-down image of ALL
chart points in `ball 0 (κ * ρ)` admitting forward slow-time trajectories trapped in
`ball 0 (κ * ρ)` has Lebesgue measure zero in `Fin 3 → ℝ`! -/
theorem crit_direction_blowDown_trapped_null {W : Matrix (Fin 3) (Fin 3) ℝ}
    {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (B : ProductCubicBlowUp W F)
    {ω_star : Fin 3 → ℝ} (hcrit : IsEllipsoidCrit W ω_star) :
    ∃ (u_star e₁ e₂ : Fin 3 → ℝ) (κ ρ : ℝ),
      u_star = (mkSPD3Root B.hW).B *ᵥ ω_star ∧
      dotProduct u_star u_star = 1 ∧ dotProduct e₁ e₁ = 1 ∧ dotProduct e₂ e₂ = 1 ∧
      dotProduct u_star e₁ = 0 ∧ dotProduct u_star e₂ = 0 ∧ dotProduct e₁ e₂ = 0 ∧
      0 < κ ∧ 0 < ρ ∧ ρ ≤ 1 / 2 ∧ κ * ρ < B.r₀ ∧
      ∀ (S_q : Set (Fin 3 → ℝ)),
        S_q ⊆ ball (0 : Fin 3 → ℝ) (κ * ρ) →
        (∀ q₀ ∈ S_q, ∃ q : ℝ → (Fin 3 → ℝ), q 0 = q₀ ∧
          (∀ τ ≥ 0, q τ ∈ ball (0 : Fin 3 → ℝ) (κ * ρ)) ∧
          (∀ τ ≥ 0, HasDerivAt q (chartField B u_star e₁ e₂ κ (q τ)) τ)) →
        volume (blowDownMap (mkSPD3Root B.hW).Binv u_star e₁ e₂ κ '' S_q) = 0 := by
  let R := mkSPD3Root B.hW
  let u_star := R.B *ᵥ ω_star
  have hu : dotProduct u_star u_star = 1 := by
    dsimp only [u_star]; rw [R.dot_B]; exact hcrit.1
  obtain ⟨e₁, e₂, he₁, he₂, hu1, hu2, h12⟩ := exists_orthonormal_tangent_frame u_star hu
  let A := critLinMat ω_star (R.Binv *ᵥ e₁) (R.Binv *ᵥ e₂)
  have hA_symm : A.IsSymm := critLinMat_isSymm ω_star _ _
  have hA_pos := critLinMat_has_pos_dir B.hW hcrit rfl hu he₁ he₂ hu1 hu2 h12
  obtain ⟨δ_lip, hδ_pos, hnull⟩ := StrictSaddleNull.local_expanding_saddle_trapped_null hA_symm hA_pos
  obtain ⟨κ, ρ, hκ_pos, _, hρ_pos, hρ_half, hκρ_lt, hrem⟩ :=
    chartField_lipschitz_remainder B hcrit rfl hu he₁ he₂ hu1 hu2 h12 hδ_pos
  obtain ⟨K_bd, hbd_lip⟩ := blowDownMap_lipschitzOn (Binv := R.Binv) hu he₁ he₂ hu1 hu2 h12 hκ_pos hρ_pos
  refine ⟨u_star, e₁, e₂, κ, ρ, rfl, hu, he₁, he₂, hu1, hu2, h12, hκ_pos, hρ_pos, hρ_half, hκρ_lt, ?_⟩
  intro S_q hSq_sub hSq_traj
  have hSq_null : volume S_q = 0 :=
    hnull 0 (κ * ρ) (mul_pos hκ_pos hρ_pos) (chartField B u_star e₁ e₂ κ) hrem S_q hSq_sub hSq_traj
  exact KuramotoODE.lipschitzOnWith_addHaar_image_zero volume (hbd_lip.mono hSq_sub) hSq_null

/-! ### Part 4: Blow-Up Dynamics, Slow Clock `τ → ∞`, and Convergence to One of the 14 Critical Directions -/

/-- The vector field `F` vanishes at the origin `0`. -/
lemma ProductCubicBlowUp.F_zero {W : Matrix (Fin 3) (Fin 3) ℝ} {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (B : ProductCubicBlowUp W F) : F 0 = 0 := by
  let R := mkSPD3Root B.hW
  let ω₀ := R.Binv *ᵥ (![1, 0, 0] : Fin 3 → ℝ)
  have hω₀ : dotProduct ω₀ (W *ᵥ ω₀) = 1 := by
    dsimp only [ω₀]; rw [R.dot_Binv_W]; simp [dotProduct, Fin.sum_univ_three]
  have h := B.hF_eq (r := 0) (ω := ω₀) le_rfl B.hr₀ hω₀
  simpa using h

/-- Backward Grönwall bound on `[0, T]` for two trajectories of `F` staying inside the ellipsoid ball
`{ x | x ⬝ᵥ (W *ᵥ x) < B.r₀ ^ 2 }`: `dist (x₁ 0) (x₂ 0) ≤ exp(L * T) * dist (x₁ T) (x₂ T)`. -/
lemma blowUp_backward_gronwall {W : Matrix (Fin 3) (Fin 3) ℝ} {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (B : ProductCubicBlowUp W F) {L : ℝ≥0}
    (hL : LipschitzOnWith L F { x : Fin 3 → ℝ | dotProduct x (W *ᵥ x) < B.r₀ ^ 2 })
    {T : ℝ} (hT : 0 ≤ T) {x₁ x₂ : ℝ → Fin 3 → ℝ}
    (hx1_d : ∀ t ≥ 0, HasDerivAt x₁ (F (x₁ t)) t)
    (hx2_d : ∀ t ≥ 0, HasDerivAt x₂ (F (x₂ t)) t)
    (hx1_in : ∀ t ≥ 0, dotProduct (x₁ t) (W *ᵥ x₁ t) < B.r₀ ^ 2)
    (hx2_in : ∀ t ≥ 0, dotProduct (x₂ t) (W *ᵥ x₂ t) < B.r₀ ^ 2) :
    dist (x₁ 0) (x₂ 0) ≤ Real.exp (L * T) * dist (x₁ T) (x₂ T) := by
  let z₁ : ℝ → Fin 3 → ℝ := fun s => x₁ (T - s)
  let z₂ : ℝ → Fin 3 → ℝ := fun s => x₂ (T - s)
  let diff : ℝ → Fin 3 → ℝ := fun s => z₁ s - z₂ s
  have hsub_d : ∀ s : ℝ, HasDerivAt (fun τ : ℝ => T - τ) (-1 : ℝ) s := fun s => by
    have h := (hasDerivAt_const s T).sub (hasDerivAt_id s)
    rw [zero_sub] at h; exact h
  have hz1_d : ∀ s ∈ Icc 0 T, HasDerivAt z₁ (-F (z₁ s)) s := fun s hs => by
    have h := (hx1_d (T - s) (by linarith [hs.2])).scomp s (hsub_d s)
    rw [neg_one_smul] at h; exact h
  have hz2_d : ∀ s ∈ Icc 0 T, HasDerivAt z₂ (-F (z₂ s)) s := fun s hs => by
    have h := (hx2_d (T - s) (by linarith [hs.2])).scomp s (hsub_d s)
    rw [neg_one_smul] at h; exact h
  have hdiff_c : ContinuousOn diff (Icc 0 T) := fun s hs =>
    ((hz1_d s hs).sub (hz2_d s hs)).continuousAt.continuousWithinAt
  have hdiff_d : ∀ s ∈ Ico 0 T, HasDerivWithinAt diff (-F (z₁ s) - (-F (z₂ s))) (Ici s) s := fun s hs =>
    ((hz1_d s ⟨hs.1, le_of_lt hs.2⟩).sub (hz2_d s ⟨hs.1, le_of_lt hs.2⟩)).hasDerivWithinAt
  have hnorm_bound : ∀ s ∈ Ico 0 T, ‖-F (z₁ s) - (-F (z₂ s))‖ ≤ (L : ℝ) * ‖diff s‖ + 0 := fun s hs => by
    rw [add_zero, ← dist_eq_norm, dist_neg_neg]
    have h := hL.dist_le_mul (z₁ s) (hx1_in (T - s) (by linarith [hs.2]))
      (z₂ s) (hx2_in (T - s) (by linarith [hs.2]))
    simpa [diff, dist_eq_norm] using h
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := diff) (f' := fun s => -F (z₁ s) - (-F (z₂ s)))
    (δ := ‖diff 0‖) (K := (L : ℝ)) (ε := 0) (a := 0) (b := T)
    hdiff_c hdiff_d (le_refl _) hnorm_bound T ⟨hT, le_rfl⟩
  simp only [gronwallBound_ε0, sub_zero, diff, z₁, z₂, sub_self, ← dist_eq_norm] at hgron
  linarith [mul_comm (Real.exp ((L : ℝ) * T)) (dist (x₁ T) (x₂ T))]

/-- A trajectory of `F` staying inside the ellipsoid ball `{ x | x · W x < r₀² }` with `x 0 ≠ 0`
never reaches `0` in finite forward time! -/
lemma blowUp_nonzero_stays_nonzero {W : Matrix (Fin 3) (Fin 3) ℝ} {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (B : ProductCubicBlowUp W F) {x : ℝ → Fin 3 → ℝ}
    (hx_d : ∀ t ≥ 0, HasDerivAt x (F (x t)) t)
    (hx_in : ∀ t ≥ 0, dotProduct (x t) (W *ᵥ x t) < B.r₀ ^ 2)
    (hx0 : x 0 ≠ 0) (t : ℝ) (ht : 0 ≤ t) : x t ≠ 0 := by
  intro hxt
  obtain ⟨L, hL⟩ := B.hF_lip
  let z0 : ℝ → Fin 3 → ℝ := fun _ => 0
  have hzero_d : ∀ s ≥ 0, HasDerivAt z0 (F (z0 s)) s := fun s _ => by
    dsimp only [z0]; rw [B.F_zero]; exact hasDerivAt_const s (0 : Fin 3 → ℝ)
  have hzero_in : ∀ s ≥ 0, dotProduct (z0 s) (W *ᵥ z0 s) < B.r₀ ^ 2 := fun _ _ => by
    simp [z0, sq_pos_of_pos B.hr₀]
  have hgron := blowUp_backward_gronwall B hL ht hx_d hzero_d hx_in hzero_in
  simp only [z0, hxt, dist_self, mul_zero] at hgron
  exact hx0 (dist_eq_zero.mp (le_antisymm hgron dist_nonneg))

/-- Squared tangential gradient of `P` on `E_W` evaluated in Euclidean sphere coordinates `u = B ω`:
`tanGradSq hW u = ‖g₀ u - (u · g₀ u) u‖²` where `g₀ u = -Binv *ᵥ gradProdCubic (Binv *ᵥ u)`. -/
noncomputable def tanGradSq {W : Matrix (Fin 3) (Fin 3) ℝ} (hW : IsSymmPosDef3 W) (u : Fin 3 → ℝ) : ℝ :=
  let R := mkSPD3Root hW
  let g₀ := -R.Binv *ᵥ gradProdCubic (R.Binv *ᵥ u)
  let t := g₀ - dotProduct u g₀ • u
  dotProduct t t

lemma tanGradSq_nonneg {W : Matrix (Fin 3) (Fin 3) ℝ} (hW : IsSymmPosDef3 W) (u : Fin 3 → ℝ) :
    0 ≤ tanGradSq hW u := by
  unfold tanGradSq
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma tanGradSq_continuous {W : Matrix (Fin 3) (Fin 3) ℝ} (hW : IsSymmPosDef3 W) :
    Continuous (tanGradSq hW) := by
  unfold tanGradSq
  have h_lin : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, Continuous (fun v : Fin 3 → ℝ => M *ᵥ v) := fun M => by
    rw [continuous_pi_iff]; intro i; simp only [mulVec, dotProduct, Fin.sum_univ_three]; fun_prop
  have h_grad : Continuous gradProdCubic := by
    rw [continuous_pi_iff]; intro i
    rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl <;>
      (simp only [gradProdCubic, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; fun_prop)
  have h_dot : ∀ f g : (Fin 3 → ℝ) → (Fin 3 → ℝ), Continuous f → Continuous g →
      Continuous (fun v => dotProduct (f v) (g v)) := fun f g hf hg => by
    simp only [dotProduct, Fin.sum_univ_three]; fun_prop
  have hg₀ : Continuous (fun u : Fin 3 → ℝ => -(mkSPD3Root hW).Binv *ᵥ gradProdCubic ((mkSPD3Root hW).Binv *ᵥ u)) :=
    (h_lin _).comp (h_grad.comp (h_lin _))
  have ht : Continuous (fun u : Fin 3 → ℝ =>
      (-(mkSPD3Root hW).Binv *ᵥ gradProdCubic ((mkSPD3Root hW).Binv *ᵥ u)) -
      dotProduct u (-(mkSPD3Root hW).Binv *ᵥ gradProdCubic ((mkSPD3Root hW).Binv *ᵥ u)) • u) :=
    hg₀.sub ((h_dot _ _ continuous_id hg₀).smul continuous_id)
  exact h_dot _ _ ht ht

lemma tanGradSq_eq_zero_iff {W : Matrix (Fin 3) (Fin 3) ℝ} (hW : IsSymmPosDef3 W) {u : Fin 3 → ℝ}
    (hu : dotProduct u u = 1) :
    tanGradSq hW u = 0 ↔ IsEllipsoidCrit W ((mkSPD3Root hW).Binv *ᵥ u) := by
  let R := mkSPD3Root hW
  let ω := R.Binv *ᵥ u
  let g₀ := -R.Binv *ᵥ gradProdCubic ω
  have hω_ell : dotProduct ω (W *ᵥ ω) = 1 := by dsimp only [ω]; rw [R.dot_Binv_W]; exact hu
  have hug₀ : dotProduct u g₀ = -3 * prodCubic ω := by
    dsimp only [g₀]
    rw [neg_mulVec, dotProduct_neg, symm_bilin_comm R.hBinv_symm u (gradProdCubic ω), dotProduct_comm]
    change -(dotProduct ω (gradProdCubic ω)) = -3 * prodCubic ω
    rw [dot_gradProdCubic_self]; ring
  have hzero_vec : ∀ v : Fin 3 → ℝ, dotProduct v v = 0 ↔ v = 0 := fun v => by
    constructor
    · intro hv; ext i
      have hsq : v i ^ 2 = 0 := by
        have hle : v i ^ 2 ≤ ∑ j : Fin 3, v j ^ 2 :=
          Finset.single_le_sum (f := fun j => v j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        have heq : ∑ j : Fin 3, v j ^ 2 = 0 := by simpa [dotProduct, sq] using hv
        linarith only [hle, heq, sq_nonneg (v i)]
      exact sq_eq_zero_iff.mp hsq
    · rintro rfl; simp
  change dotProduct (g₀ - dotProduct u g₀ • u) (g₀ - dotProduct u g₀ • u) = 0 ↔ IsEllipsoidCrit W ω
  rw [hzero_vec, sub_eq_zero, hug₀]
  constructor
  · intro heq
    refine ⟨hω_ell, ?_⟩
    have hmul := congr_arg (fun z => -R.B *ᵥ z) heq
    have hlhs : -R.B *ᵥ g₀ = gradProdCubic ω := by
      dsimp only [g₀]
      rw [neg_mulVec, neg_mulVec, mulVec_neg, neg_neg, mulVec_mulVec, R.hB_Binv, one_mulVec]
    have hrhs : -R.B *ᵥ ((-3 * prodCubic ω) • u) = (3 * prodCubic ω) • (W *ᵥ ω) := by
      have hWBinv : W * R.Binv = R.B :=
        calc W * R.Binv = (R.B * R.B) * R.Binv := congrArg (· * R.Binv) R.hB_sq.symm
          _ = R.B * (R.B * R.Binv) := Matrix.mul_assoc _ _ _
          _ = R.B := by rw [R.hB_Binv, Matrix.mul_one]
      have hBu : R.B *ᵥ u = W *ᵥ ω := by
        dsimp only [ω]; rw [mulVec_mulVec, hWBinv]
      rw [neg_mulVec, mulVec_smul, hBu, ← neg_smul]; congr 1; ring
    rw [hlhs, hrhs] at hmul; exact hmul
  · intro hcrit
    have hgrad := hcrit.2
    have hmul := congr_arg (fun z => -R.Binv *ᵥ z) hgrad
    have hrhs : -R.Binv *ᵥ ((3 * prodCubic ω) • (W *ᵥ ω)) = (-3 * prodCubic ω) • u := by
      have hBinvW : R.Binv * W = R.B :=
        calc R.Binv * W = R.Binv * (R.B * R.B) := congrArg (R.Binv * ·) R.hB_sq.symm
          _ = (R.Binv * R.B) * R.B := (Matrix.mul_assoc _ _ _).symm
          _ = R.B := by rw [R.hBinv_B, Matrix.one_mul]
      have hBinvW_ω : R.Binv *ᵥ (W *ᵥ ω) = u := by
        dsimp only [ω]; rw [mulVec_mulVec, hBinvW, mulVec_mulVec, R.hB_Binv, one_mulVec]
      rw [neg_mulVec, mulVec_smul, hBinvW_ω, ← neg_smul]; congr 1; ring
    rw [hrhs] at hmul; exact hmul

/-- Uniform bounds on the blow-up polar dynamics: `|u · g(r, u)| ≤ C_r`, `‖g - (u · g) u‖ ≤ C_u`,
and `p'(t) ≤ -r t * tanGradSq (u t) + C_p * (r t) ^ 2`. -/
lemma blowUp_polar_derivs {W : Matrix (Fin 3) (Fin 3) ℝ} {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (B : ProductCubicBlowUp W F) :
    ∃ C_r C_u C_p : ℝ, 0 < C_r ∧ 0 < C_u ∧ 0 < C_p ∧
      ∀ (x : ℝ → Fin 3 → ℝ),
        (∀ t ≥ 0, HasDerivAt x (F (x t)) t) →
        (∀ t ≥ 0, dotProduct (x t) (W *ᵥ x t) < B.r₀ ^ 2) →
        x 0 ≠ 0 →
        let R := mkSPD3Root B.hW
        let y := fun t => R.B *ᵥ x t
        let r := fun t => Real.sqrt (dotProduct (y t) (y t))
        let u := fun t => (r t)⁻¹ • y t
        let ω := fun t => R.Binv *ᵥ u t
        ∀ t ≥ 0,
          0 < r t ∧ r t < B.r₀ ∧ dotProduct (u t) (u t) = 1 ∧ x t = r t • ω t ∧
          (∃ dr : ℝ, HasDerivAt r dr t ∧ |dr| ≤ C_r * (r t) ^ 2) ∧
          (∃ du : Fin 3 → ℝ, HasDerivAt u du t ∧ ‖du‖ ≤ C_u * r t ∧
            du = r t • ((-R.Binv *ᵥ gradProdCubic (ω t) + r t • (R.B *ᵥ B.rem (r t) (ω t))) -
              dotProduct (u t) (-R.Binv *ᵥ gradProdCubic (ω t) + r t • (R.B *ᵥ B.rem (r t) (ω t))) • u t)) ∧
          (∃ dp : ℝ, HasDerivAt (fun s => prodCubic (ω s)) dp t ∧
            dp ≤ -(r t) * tanGradSq B.hW (u t) + C_p * (r t) ^ 2) := by
  let R := mkSPD3Root B.hW
  let MB : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, |R.B i j| + 1
  let MBi : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, |R.Binv i j| + 1
  have hMB_pos : 0 < MB := by positivity
  have hMBi_pos : 0 < MBi := by positivity
  have hB_norm : ∀ z : Fin 3 → ℝ, ‖R.B *ᵥ z‖ ≤ MB * ‖z‖ := fun z => by
    have := mulVec_norm_le_sum_abs R.B z; dsimp only [MB]; nlinarith [norm_nonneg z]
  have hBi_norm : ∀ z : Fin 3 → ℝ, ‖R.Binv *ᵥ z‖ ≤ MBi * ‖z‖ := fun z => by
    have := mulVec_norm_le_sum_abs R.Binv z; dsimp only [MBi]; nlinarith [norm_nonneg z]
  let M_g0 : ℝ := MBi ^ 3 + 1
  let M_E : ℝ := MB * B.M_rem + 1
  let M_g : ℝ := M_g0 + B.r₀ * M_E + 1
  let C_r : ℝ := 3 * M_g + 1
  let C_u : ℝ := 4 * M_g + 1
  let C_p : ℝ := 3 * MBi ^ 2 * MBi * (4 * M_E) + 1
  have hCr_pos : 0 < C_r := by dsimp only [C_r, M_g, M_g0, M_E]; have := B.hr₀; have := B.hM_rem; positivity
  have hCu_pos : 0 < C_u := by dsimp only [C_u, M_g, M_g0, M_E]; have := B.hr₀; have := B.hM_rem; positivity
  have hCp_pos : 0 < C_p := by dsimp only [C_p, M_E]; have := B.hM_rem; positivity
  refine ⟨C_r, C_u, C_p, hCr_pos, hCu_pos, hCp_pos, ?_⟩
  intro x hx_d hx_in hx0 _ y r u ω t ht
  have hxt_ne : x t ≠ 0 := blowUp_nonzero_stays_nonzero B hx_d hx_in hx0 t ht
  have hy_sq : dotProduct (y t) (y t) = dotProduct (x t) (W *ᵥ x t) := R.dot_B (x t) (x t)
  have hy_pos : 0 < dotProduct (y t) (y t) := by rw [hy_sq]; exact B.hW.2 (x t) hxt_ne
  have hr_pos : 0 < r t := Real.sqrt_pos.mpr hy_pos
  have hr_lt : r t < B.r₀ := by
    have h1 := hx_in t ht; rw [← hy_sq] at h1
    calc r t = Real.sqrt (dotProduct (y t) (y t)) := rfl
      _ < Real.sqrt (B.r₀ ^ 2) := Real.sqrt_lt_sqrt (le_of_lt hy_pos) h1
      _ = B.r₀ := Real.sqrt_sq (le_of_lt B.hr₀)
  have hu_unit : dotProduct (u t) (u t) = 1 := by
    dsimp only [u]; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hsq : r t ^ 2 = dotProduct (y t) (y t) := Real.sq_sqrt (le_of_lt hy_pos)
    have hne := ne_of_gt hr_pos
    field_simp [hne]; linarith only [hsq]
  have hx_eq : x t = r t • ω t := by
    dsimp only [ω, u, y]
    rw [mulVec_smul, mulVec_mulVec, R.hBinv_B, one_mulVec, smul_smul, mul_inv_cancel₀ (ne_of_gt hr_pos), one_smul]
  have hω_ell : dotProduct (ω t) (W *ᵥ ω t) = 1 := by dsimp only [ω]; rw [R.dot_Binv_W]; exact hu_unit
  let g_t := -R.Binv *ᵥ gradProdCubic (ω t) + r t • (R.B *ᵥ B.rem (r t) (ω t))
  have hF_eval : R.B *ᵥ F (x t) = (r t) ^ 2 • g_t := by
    rw [hx_eq, B.hF_eq (le_of_lt hr_pos) hr_lt hω_ell, mulVec_smul, mulVec_add, mulVec_smul]
    have hBS : R.B *ᵥ (-R.S *ᵥ gradProdCubic (ω t)) = -R.Binv *ᵥ gradProdCubic (ω t) := by
      rw [neg_mulVec, mulVec_neg, R.S_mulVec, mulVec_mulVec, R.hB_Binv, one_mulVec, neg_mulVec]
    rw [hBS]
  -- Derivatives of `y`, `y · y`, `r`, `u`, `ω`, `prodCubic ∘ ω`!
  have hy_d : HasDerivAt y ((r t) ^ 2 • g_t) t := by
    rw [← hF_eval]
    rw [hasDerivAt_pi]; intro i
    have hsum : (fun s => (R.B *ᵥ x s) i) = fun s => ∑ j : Fin 3, R.B i j * x s j := rfl
    rw [hsum]
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((hasDerivAt_pi.mp (hx_d t ht) j).const_mul (R.B i j))
    simpa [mulVec, dotProduct] using h1
  have hysq_d : HasDerivAt (fun s => dotProduct (y s) (y s)) (2 * (r t) ^ 3 * dotProduct (u t) g_t) t := by
    have hfun : (fun s => dotProduct (y s) (y s)) = fun s => ∑ i : Fin 3, y s i * y s i := rfl
    rw [hfun]
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_pi.mp hy_d i).mul (hasDerivAt_pi.mp hy_d i)
    convert h1 using 1
    have hy_eq : y t = r t • u t := by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr_pos), one_smul]
    simp only [hy_eq, Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three]; ring
  have hr_d : HasDerivAt r ((r t) ^ 2 * dotProduct (u t) g_t) t := by
    have h1 := hysq_d.sqrt (ne_of_gt hy_pos)
    convert h1 using 1
    have hne := ne_of_gt hr_pos
    change (r t) ^ 2 * dotProduct (u t) g_t = 2 * (r t) ^ 3 * dotProduct (u t) g_t / (2 * r t)
    field_simp [hne]
  have hu_d : HasDerivAt u (r t • (g_t - dotProduct (u t) g_t • u t)) t := by
    have hinv_d : HasDerivAt (fun s => (r s)⁻¹) (-((r t) ^ 2 * dotProduct (u t) g_t) / (r t) ^ 2) t :=
      hr_d.inv (ne_of_gt hr_pos)
    have h1 := hinv_d.smul hy_d
    convert h1 using 1
    have hy_eq : y t = r t • u t := by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr_pos), one_smul]
    ext i; simp only [hy_eq, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    have hne := ne_of_gt hr_pos
    field_simp [hne]; ring
  -- Norm bounds on `u t`, `ω t`, `gradProdCubic (ω t)`, `g_t`!
  have hu_n : ‖u t‖ ≤ 1 := unit_norm_le_one hu_unit
  have hω_n : ‖ω t‖ ≤ MBi := by
    have h := hBi_norm (u t); dsimp only [ω]; nlinarith only [h, hu_n, hMBi_pos]
  have hgrad_n : ‖gradProdCubic (ω t)‖ ≤ MBi ^ 2 := by
    rw [pi_norm_le_iff_of_nonneg (sq_nonneg MBi)]; intro i
    have h0 : |ω t 0| ≤ MBi := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (ω t) 0) hω_n
    have h1 : |ω t 1| ≤ MBi := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (ω t) 1) hω_n
    have h2 : |ω t 2| ≤ MBi := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (ω t) 2) hω_n
    rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl <;>
      (simp only [gradProdCubic, Real.norm_eq_abs, abs_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; nlinarith only [h0, h1, h2, abs_nonneg (ω t 0), abs_nonneg (ω t 1), abs_nonneg (ω t 2)])
  have hg0_n : ‖-R.Binv *ᵥ gradProdCubic (ω t)‖ ≤ M_g0 := by
    rw [neg_mulVec, norm_neg]
    have h := hBi_norm (gradProdCubic (ω t))
    have hmul := mul_le_mul_of_nonneg_left hgrad_n (le_of_lt hMBi_pos)
    dsimp only [M_g0]; linarith only [h, hmul, show MBi * MBi ^ 2 = MBi ^ 3 by ring]
  have hE_n : ‖R.B *ᵥ B.rem (r t) (ω t)‖ ≤ M_E := by
    have h1 := hB_norm (B.rem (r t) (ω t))
    have h2 := B.hrem_bound (le_of_lt hr_pos) hr_lt hω_ell
    have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt hMB_pos)
    dsimp only [M_E]; linarith only [h1, hmul]
  have hgt_n : ‖g_t‖ ≤ M_g := by
    have h1 := norm_add_le (-R.Binv *ᵥ gradProdCubic (ω t)) (r t • (R.B *ᵥ B.rem (r t) (ω t)))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos] at h1
    have h2 : r t * ‖R.B *ᵥ B.rem (r t) (ω t)‖ ≤ B.r₀ * M_E :=
      mul_le_mul (le_of_lt hr_lt) hE_n (norm_nonneg _) (le_of_lt B.hr₀)
    dsimp only [M_g]; linarith only [h1, hg0_n, h2]
  have hME_pos : 0 < M_E := by dsimp only [M_E]; have := B.hM_rem; positivity
  have hMg_pos : 0 < M_g := by dsimp only [M_g, M_g0, M_E]; have := B.hr₀; have := B.hM_rem; positivity
  have hdot_ug : |dotProduct (u t) g_t| ≤ 3 * M_g := by
    have h1 := dotProduct_abs_le_three_mul_norm (u t) g_t
    have h2 := mul_le_mul hu_n hgt_n (norm_nonneg g_t) (by norm_num)
    linarith only [h1, h2]
  have hdr_bound : |(r t) ^ 2 * dotProduct (u t) g_t| ≤ C_r * (r t) ^ 2 := by
    rw [abs_mul, abs_pow, abs_of_pos hr_pos]
    have hmul := mul_le_mul_of_nonneg_left hdot_ug (sq_nonneg (r t))
    dsimp only [C_r]; nlinarith only [hmul, sq_nonneg (r t)]
  have hdu_bound : ‖r t • (g_t - dotProduct (u t) g_t • u t)‖ ≤ C_u * r t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
    have hsub : ‖g_t - dotProduct (u t) g_t • u t‖ ≤ 4 * M_g := by
      have h1 := norm_sub_le g_t (dotProduct (u t) g_t • u t)
      rw [norm_smul, Real.norm_eq_abs] at h1
      have h2 := mul_le_mul hdot_ug hu_n (norm_nonneg _) (by linarith only [hMg_pos])
      linarith only [h1, hgt_n, h2]
    have hmul := mul_le_mul_of_nonneg_left hsub (le_of_lt hr_pos)
    dsimp only [C_u]; nlinarith only [hmul, hr_pos]
  -- Derivative of `p(s) = prodCubic (ω s)`!
  let u_dot := r t • (g_t - dotProduct (u t) g_t • u t)
  have hω_d : HasDerivAt ω (R.Binv *ᵥ u_dot) t := by
    rw [hasDerivAt_pi]; intro i
    have hsum : (fun s => (R.Binv *ᵥ u s) i) = fun s => ∑ j : Fin 3, R.Binv i j * u s j := rfl
    rw [hsum]
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((hasDerivAt_pi.mp hu_d j).const_mul (R.Binv i j))
    convert h1 using 1
    rfl
  have hp_d : HasDerivAt (fun s => prodCubic (ω s)) (dotProduct (gradProdCubic (ω t)) (R.Binv *ᵥ u_dot)) t := by
    have h0 := hasDerivAt_pi.mp hω_d 0
    have h1 := hasDerivAt_pi.mp hω_d 1
    have h2 := hasDerivAt_pi.mp hω_d 2
    have hprod := (h0.fun_mul h1).fun_mul h2
    change HasDerivAt (fun s => ω s 0 * ω s 1 * ω s 2) _ t
    convert hprod using 1
    simp only [gradProdCubic, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  -- Exact decomposition of `p'(t)` into `-r t * tanGradSq B.hW (u t) + (r t) ^ 2 * (rem term)`!
  let g₀_t := -R.Binv *ᵥ gradProdCubic (ω t)
  let E_t := R.B *ᵥ B.rem (r t) (ω t)
  have hp_eq : dotProduct (gradProdCubic (ω t)) (R.Binv *ᵥ u_dot) =
      -(r t) * tanGradSq B.hW (u t) +
      (r t) ^ 2 * dotProduct (gradProdCubic (ω t)) (R.Binv *ᵥ (E_t - dotProduct (u t) E_t • u t)) := by
    have hsplit_u : u_dot = r t • (g₀_t - dotProduct (u t) g₀_t • u t) +
        (r t) ^ 2 • (E_t - dotProduct (u t) E_t • u t) := by
      dsimp only [u_dot, g_t, g₀_t, E_t]
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsplit_u, mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hmain : dotProduct (gradProdCubic (ω t)) (R.Binv *ᵥ (g₀_t - dotProduct (u t) g₀_t • u t)) =
        -tanGradSq B.hW (u t) := by
      rw [symm_bilin_comm R.hBinv_symm (gradProdCubic (ω t)), dotProduct_comm]
      have h1 : dotProduct (R.Binv *ᵥ gradProdCubic (ω t)) (g₀_t - dotProduct (u t) g₀_t • u t) =
          -dotProduct g₀_t (g₀_t - dotProduct (u t) g₀_t • u t) := by
        dsimp only [g₀_t]; rw [neg_mulVec, neg_dotProduct, neg_neg]
      rw [h1]
      have htan : tanGradSq B.hW (u t) = dotProduct (g₀_t - dotProduct (u t) g₀_t • u t)
          (g₀_t - dotProduct (u t) g₀_t • u t) := rfl
      rw [htan]
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hu_unit, dotProduct_comm g₀_t (u t)]; ring
    rw [hmain]; ring
  have hp_bound : dotProduct (gradProdCubic (ω t)) (R.Binv *ᵥ u_dot) ≤
      -(r t) * tanGradSq B.hW (u t) + C_p * (r t) ^ 2 := by
    rw [hp_eq]
    have hEt_sub : ‖E_t - dotProduct (u t) E_t • u t‖ ≤ 4 * M_E := by
      have h1 := norm_sub_le E_t (dotProduct (u t) E_t • u t)
      rw [norm_smul, Real.norm_eq_abs] at h1
      have hdot_uE : |dotProduct (u t) E_t| ≤ 3 * M_E := by
        have ha := dotProduct_abs_le_three_mul_norm (u t) E_t
        have hb := mul_le_mul hu_n hE_n (norm_nonneg E_t) (by norm_num)
        linarith only [ha, hb]
      have h2 := mul_le_mul hdot_uE hu_n (norm_nonneg _) (by linarith only [hME_pos])
      linarith only [h1, hE_n, h2]
    have hrem_abs : |dotProduct (gradProdCubic (ω t)) (R.Binv *ᵥ (E_t - dotProduct (u t) E_t • u t))| ≤ C_p := by
      have h1 := dotProduct_abs_le_three_mul_norm (gradProdCubic (ω t)) (R.Binv *ᵥ (E_t - dotProduct (u t) E_t • u t))
      have h2 := hBi_norm (E_t - dotProduct (u t) E_t • u t)
      have h3 : ‖R.Binv *ᵥ (E_t - dotProduct (u t) E_t • u t)‖ ≤ MBi * (4 * M_E) :=
        le_trans h2 (mul_le_mul_of_nonneg_left hEt_sub (le_of_lt hMBi_pos))
      have h4 := mul_le_mul hgrad_n h3 (norm_nonneg _) (sq_nonneg MBi)
      dsimp only [C_p]; linarith only [h1, h4, show 3 * (MBi ^ 2 * (MBi * (4 * M_E))) = 3 * MBi ^ 2 * MBi * (4 * M_E) by ring]
    have hle := le_trans (le_abs_self _) hrem_abs
    have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg (r t))
    linarith only [hmul]
  exact ⟨hr_pos, hr_lt, hu_unit, hx_eq, ⟨_, hr_d, hdr_bound⟩, ⟨_, hu_d, hdu_bound, rfl⟩, ⟨_, hp_d, hp_bound⟩⟩

/-- Any finite set `S ⊆ ℝ` leaves an open subinterval `[c, d] ⊆ (a, b)` completely disjoint from `S`. -/
lemma exists_disjoint_Icc_of_finite {a b : ℝ} (hab : a < b) {S : Set ℝ} (hS : S.Finite) :
    ∃ c d : ℝ, a < c ∧ c < d ∧ d < b ∧ Disjoint (Icc c d) S := by
  induction S, hS using Set.Finite.induction_on generalizing a b with
  | empty =>
    refine ⟨(2 * a + b) / 3, (a + 2 * b) / 3, by linarith, by linarith, by linarith, disjoint_empty _⟩
  | @insert v S' _ _ ih =>
    obtain ⟨c, d, hac, hcd, hdb, hdisj⟩ := ih hab
    by_cases hv : v ≤ (c + d) / 2
    · refine ⟨(c + 3 * d) / 4, (c + 7 * d) / 8, by linarith, by linarith, by linarith, ?_⟩
      rw [Set.disjoint_insert_right]
      refine ⟨fun hmem => by linarith [hmem.1], hdisj.mono_left (Icc_subset_Icc (by linarith) (by linarith))⟩
    · push Not at hv
      refine ⟨(7 * c + d) / 8, (3 * c + d) / 4, by linarith, by linarith, by linarith, ?_⟩
      rw [Set.disjoint_insert_right]
      refine ⟨fun hmem => by linarith [hmem.2], hdisj.mono_left (Icc_subset_Icc (by linarith) (by linarith))⟩

/-- If a bounded function `p : ℝ → ℝ` does NOT converge as `t → ∞`, then there exist two separated
levels `a < b` that `p` crosses below `a` and above `b` at arbitrarily large times! -/
lemma exists_two_levels_of_not_tendsto {p : ℝ → ℝ} {M : ℝ} (hp : ∀ t ≥ 0, p t ∈ Icc (-M) M)
    (hnot : ¬ ∃ L : ℝ, Tendsto p atTop (nhds L)) :
    ∃ a b : ℝ, a < b ∧ (∀ T : ℝ, ∃ t ≥ T, p t < a) ∧ (∀ T : ℝ, ∃ t ≥ T, b < p t) := by
  have hcomp : IsCompact (Icc (-M) M) := isCompact_Icc
  obtain ⟨L₁, _, φ₁, hφ₁_mono, hφ₁_lim⟩ := hcomp.tendsto_subseq (x := fun n : ℕ => p (n : ℝ))
    (fun n => hp (n : ℝ) (Nat.cast_nonneg n))
  have hnot1 : ¬ Tendsto p atTop (nhds L₁) := fun h => hnot ⟨L₁, h⟩
  rw [Metric.tendsto_atTop] at hnot1
  push Not at hnot1
  obtain ⟨ε, hε_pos, hfar⟩ := hnot1
  -- Build a sequence `t_k ≥ k` with `dist (p t_k) L₁ ≥ ε` and extract a convergent subsequence!
  have hex_seq : ∀ k : ℕ, ∃ t : ℝ, (k : ℝ) ≤ t ∧ ε ≤ |p t - L₁| := fun k => by
    obtain ⟨t, ht, hd⟩ := hfar (k : ℝ)
    exact ⟨t, ht, by simpa [Real.dist_eq] using hd⟩
  choose t_seq ht_ge ht_far using hex_seq
  obtain ⟨L₂, _, φ₂, hφ₂_mono, hφ₂_lim⟩ := hcomp.tendsto_subseq (x := fun k : ℕ => p (t_seq k))
    (fun k => hp (t_seq k) (le_trans (Nat.cast_nonneg k) (ht_ge k)))
  have hL_ne : L₁ ≠ L₂ := by
    intro heq; subst heq
    rw [Metric.tendsto_atTop] at hφ₂_lim
    obtain ⟨N, hN⟩ := hφ₂_lim (ε / 2) (half_pos hε_pos)
    have h1 := hN N le_rfl; rw [Real.dist_eq] at h1
    dsimp only [Function.comp_apply] at h1
    have h2 := ht_far (φ₂ N)
    linarith only [h1, h2, hε_pos]
  -- Helper: any limit of `p (s_n)` with `s_n → ∞` is approached arbitrarily late.
  have hnear : ∀ (L : ℝ) (s : ℕ → ℝ), (∀ n : ℕ, (n : ℝ) ≤ s n) → Tendsto (p ∘ s) atTop (nhds L) →
      ∀ δ > 0, ∀ T : ℝ, ∃ t ≥ T, |p t - L| < δ := by
    intro L s hs_ge hlim δ hδ T
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim δ hδ
    let K := max N (Nat.ceil (max T 0))
    refine ⟨s K, ?_, by simpa [Real.dist_eq] using hN K (le_max_left _ _)⟩
    have h1 : (K : ℝ) ≤ s K := hs_ge K
    have h2 : max T 0 ≤ (K : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))
    linarith only [h1, h2, le_max_left T 0]
  have hs1_ge : ∀ n : ℕ, (n : ℝ) ≤ (φ₁ n : ℝ) := fun n => Nat.cast_le.mpr (hφ₁_mono.id_le n)
  have hs2_ge : ∀ n : ℕ, (n : ℝ) ≤ t_seq (φ₂ n) := fun n =>
    le_trans (Nat.cast_le.mpr (hφ₂_mono.id_le n)) (ht_ge (φ₂ n))
  rcases lt_or_gt_of_ne hL_ne with hlt | hgt
  · refine ⟨(2 * L₁ + L₂) / 3, (L₁ + 2 * L₂) / 3, by linarith, ?_, ?_⟩
    · intro T
      obtain ⟨t, ht, hlt'⟩ := hnear L₁ (fun n => (φ₁ n : ℝ)) hs1_ge hφ₁_lim ((L₂ - L₁) / 3) (by linarith) T
      exact ⟨t, ht, by linarith [(abs_lt.mp hlt').2]⟩
    · intro T
      obtain ⟨t, ht, hlt'⟩ := hnear L₂ (fun n => t_seq (φ₂ n)) hs2_ge hφ₂_lim ((L₂ - L₁) / 3) (by linarith) T
      exact ⟨t, ht, by linarith [(abs_lt.mp hlt').1]⟩
  · refine ⟨(2 * L₂ + L₁) / 3, (L₂ + 2 * L₁) / 3, by linarith, ?_, ?_⟩
    · intro T
      obtain ⟨t, ht, hlt'⟩ := hnear L₂ (fun n => t_seq (φ₂ n)) hs2_ge hφ₂_lim ((L₁ - L₂) / 3) (by linarith) T
      exact ⟨t, ht, by linarith [(abs_lt.mp hlt').2]⟩
    · intro T
      obtain ⟨t, ht, hlt'⟩ := hnear L₁ (fun n => (φ₁ n : ℝ)) hs1_ge hφ₁_lim ((L₁ - L₂) / 3) (by linarith) T
      exact ⟨t, ht, by linarith [(abs_lt.mp hlt').1]⟩

/-- Slow-clock helper: if `r : ℝ → ℝ` satisfies `0 < r t`, `HasDerivAt r dr t`, `|dr| ≤ C_r * r(t)²`
for all `t ≥ 0` (`C_r > 0`), then `τ t = ∫_{0}^{t} r (max s 0) ds` satisfies `HasDerivAt τ (r t) t`
for all `t ≥ 0`, is strictly increasing on `[0, ∞)`, and `Tendsto τ atTop atTop`! -/
lemma slow_clock_properties {r : ℝ → ℝ} {C_r : ℝ} (hCr : 0 < C_r)
    (hr_pos : ∀ t ≥ 0, 0 < r t)
    (hr_d : ∀ t ≥ 0, ∃ dr : ℝ, HasDerivAt r dr t ∧ |dr| ≤ C_r * (r t) ^ 2) :
    let τ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, r (max s 0)
    (∀ t ≥ 0, HasDerivAt τ (r t) t) ∧ StrictMonoOn τ (Ici 0) ∧ Tendsto τ atTop atTop := by
  intro τ
  have hr_contOn : ContinuousOn r (Ici 0) := fun t ht => (hr_d t ht).choose_spec.1.continuousAt.continuousWithinAt
  have hr_ext_cont : Continuous (fun s : ℝ => r (max s 0)) :=
    hr_contOn.comp_continuous (continuous_id.max continuous_const) (fun s => le_max_right s 0)
  have hτ_d : ∀ t ≥ 0, HasDerivAt τ (r t) t := fun t ht => by
    have h := intervalIntegral.integral_hasDerivAt_right
      (hr_ext_cont.intervalIntegrable 0 t)
      (hr_ext_cont.stronglyMeasurableAtFilter volume (nhds t))
      hr_ext_cont.continuousAt
    simpa [τ, max_eq_left ht] using h
  have hτ_mono : StrictMonoOn τ (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t ht => (hτ_d t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
        rw [(hτ_d t ht0).deriv]; exact hr_pos t ht0)
  -- Lower bound `r t ≥ r 0 / (1 + C_r * r 0 * t)` via `d/dt (1 / r t - C_r * t) ≤ 0`!
  have hinv_le : ∀ t ≥ 0, (r t)⁻¹ ≤ (r 0)⁻¹ + C_r * t := by
    intro t ht
    let f : ℝ → ℝ := fun s => (r s)⁻¹ - C_r * s
    have hf_anti : AntitoneOn f (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
      · intro s hs
        exact (((hr_d s hs).choose_spec.1.inv (ne_of_gt (hr_pos s hs))).sub
          ((hasDerivAt_id s).const_mul C_r)).continuousAt.continuousWithinAt
      · intro s hs
        have hs0 : 0 ≤ s := le_of_lt (by simpa using hs)
        exact (((hr_d s hs0).choose_spec.1.inv (ne_of_gt (hr_pos s hs0))).sub
          ((hasDerivAt_id s).const_mul C_r)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs0 : 0 ≤ s := le_of_lt (by simpa using hs)
        obtain ⟨dr, hdr_d, hdr_le⟩ := hr_d s hs0
        have hf_d : HasDerivAt f (-dr / (r s) ^ 2 - C_r) s := by
          have h1 := hdr_d.inv (ne_of_gt (hr_pos s hs0))
          have h2 : HasDerivAt (fun x => C_r * x) C_r s := by simpa using (hasDerivAt_id s).const_mul C_r
          exact h1.sub h2
        rw [hf_d.deriv]
        have hneg : -dr ≤ C_r * (r s) ^ 2 := by linarith [(abs_le.mp hdr_le).1]
        have hdiv : -dr / (r s) ^ 2 ≤ C_r := by
          rw [div_le_iff₀ (sq_pos_of_pos (hr_pos s hs0))]; exact hneg
        linarith only [hdiv]
    have hle := hf_anti Set.self_mem_Ici ht ht
    dsimp only [f] at hle; linarith only [hle]
  -- Compare `τ t` with `(1 / C_r) * Real.log (1 + C_r * r 0 * t)` via `monotoneOn_of_deriv_nonneg`!
  have hτ_ge_log : ∀ t ≥ 0, (1 / C_r) * Real.log (1 + C_r * r 0 * t) ≤ τ t := by
    intro t ht
    let g : ℝ → ℝ := fun s => τ s - (1 / C_r) * Real.log (1 + C_r * r 0 * s)
    have hr0 := hr_pos 0 le_rfl
    have hpos_arg : ∀ s ≥ 0, 0 < 1 + C_r * r 0 * s := fun s hs => by positivity
    have hg_d : ∀ s ≥ 0, HasDerivAt g (r s - r 0 / (1 + C_r * r 0 * s)) s := fun s hs => by
      have harg : HasDerivAt (fun x => 1 + C_r * r 0 * x) (C_r * r 0) s := by
        simpa using ((hasDerivAt_id s).const_mul (C_r * r 0)).const_add 1
      have hlog : HasDerivAt (fun x => (1 / C_r) * Real.log (1 + C_r * r 0 * x))
          (r 0 / (1 + C_r * r 0 * s)) s := by
        have h1 := (harg.log (ne_of_gt (hpos_arg s hs))).const_mul (1 / C_r)
        convert h1 using 1
        have hne1 := ne_of_gt hCr; have hne2 := ne_of_gt (hpos_arg s hs)
        field_simp [hne1, hne2]
      exact (hτ_d s hs).sub hlog
    have hg_mono : MonotoneOn g (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s hs => (hg_d s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hg_d s (le_of_lt (by simpa using hs))).differentiableAt.differentiableWithinAt)
        (fun s hs => ?_)
      have hs0 : 0 ≤ s := le_of_lt (by simpa using hs)
      rw [(hg_d s hs0).deriv]
      have hinv := hinv_le s hs0
      have hrew : r 0 / (1 + C_r * r 0 * s) = ((r 0)⁻¹ + C_r * s)⁻¹ := by
        have hne1 := ne_of_gt hr0; have hne2 := ne_of_gt (hpos_arg s hs0)
        field_simp [hne1, hne2]
      rw [hrew]
      have hle : ((r 0)⁻¹ + C_r * s)⁻¹ ≤ r s := by
        rw [← inv_inv (r s)]
        exact inv_anti₀ (inv_pos.mpr (hr_pos s hs0)) hinv
      linarith only [hle]
    have h0 : g 0 = 0 := by simp [g, τ]
    have hle := hg_mono Set.self_mem_Ici ht ht
    rw [h0] at hle; dsimp only [g] at hle; linarith only [hle]
  have hτ_top : Tendsto τ atTop atTop := by
    have hr0 := hr_pos 0 le_rfl
    have hlog_top : Tendsto (fun t => (1 / C_r) * Real.log (1 + C_r * r 0 * t)) atTop atTop := by
      have hlin : Tendsto (fun t => 1 + C_r * r 0 * t) atTop atTop :=
        tendsto_atTop_add_const_left _ 1 (Tendsto.const_mul_atTop (mul_pos hCr hr0) tendsto_id)
      exact Tendsto.const_mul_atTop (one_div_pos.mpr hCr) (Real.tendsto_log_atTop.comp hlin)
    exact tendsto_atTop_mono' atTop (Filter.eventually_atTop.mpr ⟨0, hτ_ge_log⟩) hlog_top
  exact ⟨hτ_d, hτ_mono, hτ_top⟩

/-- **Step 3 of O'Keeffe App. D**: every nonzero trajectory `x(t)` staying in the ellipsoid ball
and converging to `0` has its normalized ellipsoid direction `ω(t) = x(t) / r(t)` converging to
ONE single critical direction `ω*` of `P` on `E_W`! -/
theorem blowUp_direction_converges {W : Matrix (Fin 3) (Fin 3) ℝ} {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (B : ProductCubicBlowUp W F) {x : ℝ → Fin 3 → ℝ}
    (hx_d : ∀ t ≥ 0, HasDerivAt x (F (x t)) t)
    (hx_in : ∀ t ≥ 0, dotProduct (x t) (W *ᵥ x t) < B.r₀ ^ 2)
    (hx0 : x 0 ≠ 0) (hx_lim : Tendsto x atTop (nhds 0)) :
    let R := mkSPD3Root B.hW
    let r := fun t => Real.sqrt (dotProduct (R.B *ᵥ x t) (R.B *ᵥ x t))
    let u := fun t => (r t)⁻¹ • (R.B *ᵥ x t)
    ∃ ω_star : Fin 3 → ℝ, IsEllipsoidCrit W ω_star ∧
      Tendsto u atTop (nhds (R.B *ᵥ ω_star)) ∧ Tendsto r atTop (nhds 0) := by
  intro R r u
  obtain ⟨C_r, C_u, C_p, hCr_pos, hCu_pos, hCp_pos, hpol⟩ := blowUp_polar_derivs B
  have hpol_x := hpol x hx_d hx_in hx0
  have hr_pos : ∀ t ≥ 0, 0 < r t := fun t ht => (hpol_x t ht).1
  have hu_unit : ∀ t ≥ 0, dotProduct (u t) (u t) = 1 := fun t ht => (hpol_x t ht).2.2.1
  have hr_d : ∀ t ≥ 0, ∃ dr : ℝ, HasDerivAt r dr t ∧ |dr| ≤ C_r * (r t) ^ 2 :=
    fun t ht => (hpol_x t ht).2.2.2.2.1
  have hu_d : ∀ t ≥ 0, ∃ du : Fin 3 → ℝ, HasDerivAt u du t ∧ ‖du‖ ≤ C_u * r t :=
    fun t ht => let ⟨du, hd, hn, _⟩ := (hpol_x t ht).2.2.2.2.2.1; ⟨du, hd, hn⟩
  have hp_d : ∀ t ≥ 0, ∃ dp : ℝ, HasDerivAt (fun s => prodCubic (R.Binv *ᵥ u s)) dp t ∧
      dp ≤ -(r t) * tanGradSq B.hW (u t) + C_p * (r t) ^ 2 :=
    fun t ht => (hpol_x t ht).2.2.2.2.2.2
  -- Step 3.0: `r(t) → 0` as `t → ∞`.
  have hr_lim : Tendsto r atTop (nhds 0) := by
    have hcont : Continuous (fun z : Fin 3 → ℝ => Real.sqrt (dotProduct (R.B *ᵥ z) (R.B *ᵥ z))) := by
      have hlin : Continuous (fun z : Fin 3 → ℝ => R.B *ᵥ z) := by
        rw [continuous_pi_iff]; intro i; simp only [mulVec, dotProduct, Fin.sum_univ_three]; fun_prop
      have hdot : Continuous (fun z : Fin 3 → ℝ => dotProduct (R.B *ᵥ z) (R.B *ᵥ z)) := by
        simp only [dotProduct, Fin.sum_univ_three]; fun_prop
      exact Real.continuous_sqrt.comp hdot
    have h0 : Real.sqrt (dotProduct (R.B *ᵥ (0 : Fin 3 → ℝ)) (R.B *ᵥ 0)) = 0 := by simp
    rw [← h0]; exact (hcont.tendsto 0).comp hx_lim
  -- Slow clock `τ` with `τ'(t) = r(t)` and `τ(t) → ∞`.
  let τ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, r (max s 0)
  obtain ⟨hτ_d, hτ_mono, hτ_top⟩ := slow_clock_properties hCr_pos hr_pos hr_d
  -- Critical set `U_crit ⊆ S²` is finite (at most 14 points)!
  let S2 : Set (Fin 3 → ℝ) := { v | dotProduct v v = 1 }
  have hS2_comp : IsCompact S2 := by
    have hclosed : IsClosed S2 := by
      have hdot : Continuous (fun v : Fin 3 → ℝ => dotProduct v v) := by
        simp only [dotProduct, Fin.sum_univ_three]; fun_prop
      exact isClosed_eq hdot continuous_const
    have hbdd : Bornology.IsBounded S2 := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      exact ⟨1, fun v hv => by rw [Metric.mem_closedBall, dist_zero_right]; exact unit_norm_le_one hv⟩
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  let U_crit : Set (Fin 3 → ℝ) := { v ∈ S2 | IsEllipsoidCrit W (R.Binv *ᵥ v) }
  have hU_fin : U_crit.Finite := by
    have hsub : U_crit ⊆ (fun ω => R.B *ᵥ ω) '' { ω | IsEllipsoidCrit W ω } := fun v hv =>
      ⟨R.Binv *ᵥ v, hv.2, by dsimp only; rw [mulVec_mulVec, R.hB_Binv, one_mulVec]⟩
    exact ((ellipsoid_crit_finite_14 B.hW).1.image _).subset hsub
  -- Continuity and uniform bound for `P_u v = prodCubic (R.Binv *ᵥ v)` on `S2`.
  let P_u : (Fin 3 → ℝ) → ℝ := fun v => prodCubic (R.Binv *ᵥ v)
  have hPu_cont : Continuous P_u := by
    have hlin : Continuous (fun v : Fin 3 → ℝ => R.Binv *ᵥ v) := by
      rw [continuous_pi_iff]; intro i; simp only [mulVec, dotProduct, Fin.sum_univ_three]; fun_prop
    unfold P_u prodCubic; fun_prop
  let M_p : ℝ := (∑ i : Fin 3, ∑ j : Fin 3, |R.Binv i j| + 1) ^ 3
  have hp_bdd : ∀ t ≥ 0, P_u (u t) ∈ Icc (-M_p) M_p := fun t ht => by
    have hMBi : ‖R.Binv *ᵥ u t‖ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |R.Binv i j| + 1 := by
      have h1 := mulVec_norm_le_sum_abs R.Binv (u t)
      have h2 := unit_norm_le_one (hu_unit t ht)
      have hnn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, |R.Binv i j| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      nlinarith only [h1, h2, hnn, norm_nonneg (u t)]
    let B0 := ∑ i : Fin 3, ∑ j : Fin 3, |R.Binv i j| + 1
    have hB0 : 0 ≤ B0 := by positivity
    have hc0 : |(R.Binv *ᵥ u t) 0| ≤ B0 := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (R.Binv *ᵥ u t) 0) hMBi
    have hc1 : |(R.Binv *ᵥ u t) 1| ≤ B0 := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (R.Binv *ᵥ u t) 1) hMBi
    have hc2 : |(R.Binv *ᵥ u t) 2| ≤ B0 := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (R.Binv *ᵥ u t) 2) hMBi
    have habs : |P_u (u t)| ≤ M_p := by
      dsimp only [P_u, prodCubic, M_p]
      rw [abs_mul, abs_mul]
      have h12 := mul_le_mul hc0 hc1 (abs_nonneg _) hB0
      have h123 := mul_le_mul h12 hc2 (abs_nonneg _) (mul_nonneg hB0 hB0)
      linarith only [h123, show B0 * B0 * B0 = B0 ^ 3 by ring]
    exact abs_le.mp habs
  -- Step 3.1: `p(t) = P_u (u t)` converges to some limit `L` as `t → ∞`!
  have hp_conv : ∃ L : ℝ, Tendsto (fun t => P_u (u t)) atTop (nhds L) := by
    by_contra hnot
    obtain ⟨a, b, hab, hbelow, habove⟩ := exists_two_levels_of_not_tendsto hp_bdd hnot
    obtain ⟨c, d, hac, hcd, hdb, hdisj⟩ := exists_disjoint_Icc_of_finite hab (hU_fin.image P_u)
    let K_cd : Set (Fin 3 → ℝ) := S2 ∩ P_u ⁻¹' Icc c d
    have hK_closed : IsClosed K_cd :=
      hS2_comp.isClosed.inter (isClosed_Icc.preimage hPu_cont)
    have hK_comp : IsCompact K_cd := hS2_comp.of_isClosed_subset hK_closed inter_subset_left
    -- On `K_cd`, `tanGradSq B.hW` is strictly positive, hence bounded below by some `δ > 0`.
    have hK_pos : ∃ δ > 0, ∀ v ∈ K_cd, δ ≤ tanGradSq B.hW v := by
      rcases K_cd.eq_empty_or_nonempty with hemp | hne
      · exact ⟨1, one_pos, fun v hv => by rw [hemp] at hv; exact hv.elim⟩
      · obtain ⟨v_min, hv_mem, hv_min⟩ := hK_comp.exists_isMinOn hne (tanGradSq_continuous B.hW).continuousOn
        have hpos : 0 < tanGradSq B.hW v_min := by
          have hnn := tanGradSq_nonneg B.hW v_min
          refine lt_of_le_of_ne hnn fun heq => ?_
          have hcrit : IsEllipsoidCrit W (R.Binv *ᵥ v_min) :=
            (tanGradSq_eq_zero_iff B.hW hv_mem.1).mp heq.symm
          have hvU : v_min ∈ U_crit := ⟨hv_mem.1, hcrit⟩
          exact Set.disjoint_left.mp hdisj hv_mem.2 ⟨v_min, hvU, rfl⟩
        exact ⟨tanGradSq B.hW v_min, hpos, fun v hv => hv_min hv⟩
    obtain ⟨δ, hδ_pos, hK_ge⟩ := hK_pos
    rw [Metric.tendsto_atTop] at hr_lim
    obtain ⟨T₀, hT₀⟩ := hr_lim (δ / (2 * C_p)) (div_pos hδ_pos (by positivity))
    let T₁ := max T₀ 0
    obtain ⟨t₁, ht₁_ge, ht₁_lt⟩ := hbelow T₁
    obtain ⟨t₂, ht₂_ge, ht₂_gt⟩ := habove (t₁ + 1)
    have ht₁_nn : 0 ≤ t₁ := le_trans (le_max_right T₀ 0) ht₁_ge
    have ht₁_lt_t₂ : t₁ < t₂ := by linarith
    let A_set : Set ℝ := { t ∈ Icc t₁ t₂ | P_u (u t) ≤ c }
    have hA_ne : A_set.Nonempty := ⟨t₁, ⟨le_rfl, le_of_lt ht₁_lt_t₂⟩, le_of_lt (lt_trans ht₁_lt hac)⟩
    have hA_bdd : BddAbove A_set := ⟨t₂, fun t ht => ht.1.2⟩
    let t_star := sSup A_set
    have ht_star_ge : t₁ ≤ t_star := le_csSup hA_bdd ⟨⟨le_rfl, le_of_lt ht₁_lt_t₂⟩, le_of_lt (lt_trans ht₁_lt hac)⟩
    have ht_star_le : t_star ≤ t₂ := csSup_le hA_ne (fun t ht => ht.1.2)
    have ht_star_nn : 0 ≤ t_star := le_trans ht₁_nn ht_star_ge
    have hp_contOn : ContinuousOn (fun s => P_u (u s)) (Ici 0) :=
      fun s hs => (hp_d s hs).choose_spec.1.continuousAt.continuousWithinAt
    have hA_closed : IsClosed A_set := by
      have hcont_sub : ContinuousOn (fun s => P_u (u s)) (Icc t₁ t₂) :=
        hp_contOn.mono (fun s hs => le_trans ht₁_nn hs.1)
      exact hcont_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have ht_star_mem : t_star ∈ A_set := hA_closed.csSup_mem hA_ne hA_bdd
    have ht_star_lt : t_star < t₂ := lt_of_le_of_ne ht_star_le fun heq => by
      have h1 := ht_star_mem.2; rw [heq] at h1; linarith only [h1, hcd, hdb, ht₂_gt]
    have hp_above : ∀ t ∈ Ioo t_star t₂, c < P_u (u t) := fun t ht => by
      by_contra hle; push Not at hle
      have hmem : t ∈ A_set := ⟨⟨le_trans ht_star_ge (le_of_lt ht.1), le_of_lt ht.2⟩, hle⟩
      exact absurd (le_csSup hA_bdd hmem) (not_le_of_gt ht.1)
    have hp_tstar_eq : P_u (u t_star) = c := by
      apply le_antisymm ht_star_mem.2
      have hcont_at : ContinuousAt (fun s => P_u (u s)) t_star := (hp_d t_star ht_star_nn).choose_spec.1.continuousAt
      by_contra hlt; push Not at hlt
      obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont_at (c - P_u (u t_star)) (by linarith)
      let t_mid := min (t_star + η / 2) ((t_star + t₂) / 2)
      have hmid_gt : t_star < t_mid := lt_min (by linarith) (by linarith)
      have hmid_lt : t_mid < t₂ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hdist : dist t_mid t_star < η := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_left (t_star + η / 2) ((t_star + t₂) / 2)]
      have hlt2 := hη hdist; rw [Real.dist_eq] at hlt2
      have hgt_c := hp_above t_mid ⟨hmid_gt, hmid_lt⟩
      linarith [(abs_lt.mp hlt2).2]
    -- Find `t₃ ∈ (t_star, t₂)` such that `P_u (u t) ∈ [c, d]` on `[t_star, t₃]`.
    have hcont_at : ContinuousAt (fun s => P_u (u s)) t_star := (hp_d t_star ht_star_nn).choose_spec.1.continuousAt
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont_at (d - c) (by linarith)
    let t₃ := min (t_star + η / 2) ((t_star + t₂) / 2)
    have ht₃_gt : t_star < t₃ := lt_min (by linarith) (by linarith)
    have ht₃_lt : t₃ < t₂ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hp_anti : AntitoneOn (fun s => P_u (u s)) (Icc t_star t₃) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t_star t₃)
        (hp_contOn.mono fun s hs => le_trans ht_star_nn hs.1)
        (fun s hs => by
          rw [interior_Icc] at hs
          exact (hp_d s (le_trans ht_star_nn (le_of_lt hs.1))).choose_spec.1.differentiableAt.differentiableWithinAt)
        (fun s hs => ?_)
      rw [interior_Icc] at hs
      have hs_nn : 0 ≤ s := le_trans ht_star_nn (le_of_lt hs.1)
      have hs_T0 : T₀ ≤ s := le_trans (le_max_left T₀ 0) (le_trans ht₁_ge (le_trans ht_star_ge (le_of_lt hs.1)))
      have hr_small : r s < δ / (2 * C_p) := by
        have h := hT₀ s hs_T0; simpa [Real.dist_eq, abs_of_pos (hr_pos s hs_nn)] using h
      have hs_c : c ≤ P_u (u s) := le_of_lt (hp_above s ⟨hs.1, lt_trans hs.2 ht₃_lt⟩)
      have hs_d : P_u (u s) ≤ d := by
        have hdist : dist s t_star < η := by
          rw [Real.dist_eq, abs_of_pos (by linarith [hs.1])]
          linarith [hs.2, min_le_left (t_star + η / 2) ((t_star + t₂) / 2)]
        have h := hη hdist; rw [Real.dist_eq, hp_tstar_eq] at h
        linarith [(abs_lt.mp h).2]
      have htan_ge : δ ≤ tanGradSq B.hW (u s) := hK_ge (u s) ⟨hu_unit s hs_nn, hs_c, hs_d⟩
      obtain ⟨dp, hdp_d, hdp_le⟩ := hp_d s hs_nn
      rw [hdp_d.deriv]
      have hCpr : C_p * r s ≤ δ / 2 := by
        have hmul := mul_le_mul_of_nonneg_left (le_of_lt hr_small) (le_of_lt hCp_pos)
        have hsimp : C_p * (δ / (2 * C_p)) = δ / 2 := by field_simp [ne_of_gt hCp_pos]
        linarith only [hmul, hsimp]
      have hterm : C_p * (r s) ^ 2 ≤ (δ / 2) * r s := by
        have := mul_le_mul_of_nonneg_right hCpr (le_of_lt (hr_pos s hs_nn))
        linarith only [this, show C_p * r s * r s = C_p * (r s) ^ 2 by ring]
      nlinarith only [hdp_le, htan_ge, hterm, hr_pos s hs_nn, hδ_pos]
    have hle := hp_anti (Set.left_mem_Icc.mpr (le_of_lt ht₃_gt)) (Set.right_mem_Icc.mpr (le_of_lt ht₃_gt)) (le_of_lt ht₃_gt)
    have hgt := hp_above t₃ ⟨ht₃_gt, ht₃_lt⟩
    linarith only [hle, hgt, hp_tstar_eq]
  obtain ⟨L_p, hp_lim⟩ := hp_conv
  -- Step 3.2: For every `ε > 0`, eventually `u t` stays within `ε` of `U_crit`!
  have hu_near_crit : ∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T, ∃ v ∈ U_crit, ‖u t - v‖ < ε := by
    intro ε hε_pos
    let K_ε : Set (Fin 3 → ℝ) := { v ∈ S2 | ∀ w ∈ U_crit, ε / 2 ≤ ‖v - w‖ }
    have hK_eq : K_ε = S2 ∩ ⋂ w ∈ U_crit, { v : Fin 3 → ℝ | ε / 2 ≤ ‖v - w‖ } := by
      ext v; simp [K_ε]
    have hK_closed : IsClosed K_ε := by
      rw [hK_eq]
      exact hS2_comp.isClosed.inter (isClosed_biInter fun w _ =>
        isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))
    have hK_comp : IsCompact K_ε := hS2_comp.of_isClosed_subset hK_closed (fun _ hv => hv.1)
    rcases K_ε.eq_empty_or_nonempty with hemp | hne
    · refine ⟨0, le_rfl, fun t ht => ?_⟩
      by_contra hall; push Not at hall
      have hmem : u t ∈ K_ε := ⟨hu_unit t ht, fun w hw => by linarith [hall w hw]⟩
      rw [hemp] at hmem; exact hmem
    · obtain ⟨v_min, hv_mem, hv_min⟩ := hK_comp.exists_isMinOn hne (tanGradSq_continuous B.hW).continuousOn
      have hc_pos : 0 < tanGradSq B.hW v_min := by
        refine lt_of_le_of_ne (tanGradSq_nonneg B.hW v_min) fun heq => ?_
        have hvU : v_min ∈ U_crit := ⟨hv_mem.1, (tanGradSq_eq_zero_iff B.hW hv_mem.1).mp heq.symm⟩
        have hle := hv_mem.2 v_min hvU; rw [sub_self, norm_zero] at hle; linarith
      let c_ε := tanGradSq B.hW v_min
      let Δτ := ε / (2 * C_u)
      have hΔτ_pos : 0 < Δτ := div_pos hε_pos (by positivity)
      rw [Metric.tendsto_atTop] at hr_lim hp_lim
      obtain ⟨T_r, hTr⟩ := hr_lim (c_ε / (2 * C_p)) (div_pos hc_pos (by positivity))
      obtain ⟨T_p, hTp⟩ := hp_lim ((c_ε / 8) * Δτ) (by positivity)
      let T₁ := max 0 (max T_r T_p)
      refine ⟨T₁, le_max_left _ _, fun t₀ ht₀ => ?_⟩
      by_contra hall; push Not at hall
      have ht₀_nn : 0 ≤ t₀ := le_trans (le_max_left _ _) ht₀
      -- Pick `t₁ > t₀` with `τ t₁ = τ t₀ + Δτ` using IVT + `τ → ∞`!
      obtain ⟨t_big, ht_big⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hτ_top (τ t₀ + Δτ))
      let t_hi := max t₀ t_big
      have hτ_cont : ContinuousOn τ (Icc t₀ t_hi) :=
        fun s hs => (hτ_d s (le_trans ht₀_nn hs.1)).continuousAt.continuousWithinAt
      have hmem_iv : τ t₀ + Δτ ∈ Icc (τ t₀) (τ t_hi) :=
        ⟨by linarith, ht_big t_hi (le_max_right t₀ t_big)⟩
      obtain ⟨t₁, ht₁_mem, hτ_eq⟩ := intermediate_value_Icc (le_max_left t₀ t_big) hτ_cont hmem_iv
      have ht₀_le_t₁ : t₀ ≤ t₁ := ht₁_mem.1
      -- On `[t₀, t₁]`, `‖u t - u t₀‖ ≤ C_u * (τ t - τ t₀) ≤ ε / 2`, so `u t ∈ K_ε`!
      have hu_in_K : ∀ t ∈ Icc t₀ t₁, u t ∈ K_ε := fun t ht => by
        have ht_nn : 0 ≤ t := le_trans ht₀_nn ht.1
        have hu_dist : ‖u t - u t₀‖ ≤ C_u * (τ t - τ t₀) := by
          have hτ_le : 0 ≤ τ t - τ t₀ := by
            rcases eq_or_lt_of_le ht.1 with rfl | hlt
            · simp
            · exact le_of_lt (sub_pos.mpr (hτ_mono ht₀_nn ht_nn hlt))
          rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_of_lt hCu_pos) hτ_le)]
          intro i
          rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
          have hplus : MonotoneOn (fun s => C_u * τ s + u s i) (Icc t₀ t) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ t)
              (fun s hs => (((hτ_d s (le_trans ht₀_nn hs.1)).const_mul C_u).fun_add
                (hasDerivAt_pi.mp (hu_d s (le_trans ht₀_nn hs.1)).choose_spec.1 i)).continuousAt.continuousWithinAt)
              (fun s hs => by
                rw [interior_Icc] at hs
                exact (((hτ_d s (le_trans ht₀_nn (le_of_lt hs.1))).const_mul C_u).fun_add
                  (hasDerivAt_pi.mp (hu_d s (le_trans ht₀_nn (le_of_lt hs.1))).choose_spec.1 i)).differentiableAt.differentiableWithinAt)
              (fun s hs => ?_)
            rw [interior_Icc] at hs
            have hs_nn : 0 ≤ s := le_trans ht₀_nn (le_of_lt hs.1)
            obtain ⟨du, hdu_d, hdu_n⟩ := hu_d s hs_nn
            have hfd := ((hτ_d s hs_nn).const_mul C_u).fun_add (hasDerivAt_pi.mp hdu_d i)
            rw [hfd.deriv]
            have hi_le : |du i| ≤ C_u * r s := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm du i) hdu_n
            linarith [(abs_le.mp hi_le).1]
          have hminus : MonotoneOn (fun s => C_u * τ s - u s i) (Icc t₀ t) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ t)
              (fun s hs => (((hτ_d s (le_trans ht₀_nn hs.1)).const_mul C_u).fun_sub
                (hasDerivAt_pi.mp (hu_d s (le_trans ht₀_nn hs.1)).choose_spec.1 i)).continuousAt.continuousWithinAt)
              (fun s hs => by
                rw [interior_Icc] at hs
                exact (((hτ_d s (le_trans ht₀_nn (le_of_lt hs.1))).const_mul C_u).fun_sub
                  (hasDerivAt_pi.mp (hu_d s (le_trans ht₀_nn (le_of_lt hs.1))).choose_spec.1 i)).differentiableAt.differentiableWithinAt)
              (fun s hs => ?_)
            rw [interior_Icc] at hs
            have hs_nn : 0 ≤ s := le_trans ht₀_nn (le_of_lt hs.1)
            obtain ⟨du, hdu_d, hdu_n⟩ := hu_d s hs_nn
            have hfd := ((hτ_d s hs_nn).const_mul C_u).fun_sub (hasDerivAt_pi.mp hdu_d i)
            rw [hfd.deriv]
            have hi_le : |du i| ≤ C_u * r s := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm du i) hdu_n
            linarith [(abs_le.mp hi_le).2]
          have h1 := hplus ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
          have h2 := hminus ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
          constructor <;> linarith
        have hτ_diff : τ t - τ t₀ ≤ Δτ := by
          have hle : τ t ≤ τ t₁ := by
            rcases eq_or_lt_of_le ht.2 with rfl | hlt
            · exact le_rfl
            · exact le_of_lt (hτ_mono ht_nn (le_trans ht₀_nn ht₀_le_t₁) hlt)
          linarith only [hle, hτ_eq]
        have hdist_half : ‖u t - u t₀‖ ≤ ε / 2 := by
          have h1 := mul_le_mul_of_nonneg_left hτ_diff (le_of_lt hCu_pos)
          have h2 : C_u * Δτ = ε / 2 := by dsimp only [Δτ]; field_simp [ne_of_gt hCu_pos]
          linarith only [hu_dist, h1, h2]
        refine ⟨hu_unit t ht_nn, fun w hw => ?_⟩
        have hfar := hall w hw
        have htri : ‖u t₀ - w‖ ≤ ‖u t₀ - u t‖ + ‖u t - w‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (u t₀ - u t) (u t - w)
        rw [norm_sub_rev (u t₀) (u t)] at htri
        linarith only [hfar, htri, hdist_half]
      -- On `[t₀, t₁]`, `P_u (u s) + (c_ε / 2) * τ s` is antitone!
      have hdec : AntitoneOn (fun s => P_u (u s) + (c_ε / 2) * τ s) (Icc t₀ t₁) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁)
          (fun s hs => ((hp_d s (le_trans ht₀_nn hs.1)).choose_spec.1.fun_add
            ((hτ_d s (le_trans ht₀_nn hs.1)).const_mul (c_ε / 2))).continuousAt.continuousWithinAt)
          (fun s hs => by
            rw [interior_Icc] at hs
            exact ((hp_d s (le_trans ht₀_nn (le_of_lt hs.1))).choose_spec.1.fun_add
              ((hτ_d s (le_trans ht₀_nn (le_of_lt hs.1))).const_mul (c_ε / 2))).differentiableAt.differentiableWithinAt)
          (fun s hs => ?_)
        rw [interior_Icc] at hs
        have hs_nn : 0 ≤ s := le_trans ht₀_nn (le_of_lt hs.1)
        have hs_Tr : T_r ≤ s := le_trans (le_trans (le_max_left T_r T_p) (le_max_right 0 _)) (le_trans ht₀ (le_of_lt hs.1))
        have hr_small : r s < c_ε / (2 * C_p) := by
          have h := hTr s hs_Tr; simpa [Real.dist_eq, abs_of_pos (hr_pos s hs_nn)] using h
        have htan_ge : c_ε ≤ tanGradSq B.hW (u s) := hv_min (hu_in_K s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)
        obtain ⟨dp, hdp_d, hdp_le⟩ := hp_d s hs_nn
        have hfd := hdp_d.fun_add ((hτ_d s hs_nn).const_mul (c_ε / 2))
        rw [hfd.deriv]
        have hCpr : C_p * r s ≤ c_ε / 2 := by
          have h1 := mul_le_mul_of_nonneg_left (le_of_lt hr_small) (le_of_lt hCp_pos)
          have h2 : C_p * (c_ε / (2 * C_p)) = c_ε / 2 := by field_simp [ne_of_gt hCp_pos]
          linarith only [h1, h2]
        have hterm : C_p * (r s) ^ 2 ≤ (c_ε / 2) * r s := by
          have h1 := mul_le_mul_of_nonneg_right hCpr (le_of_lt (hr_pos s hs_nn))
          linarith only [h1, show C_p * r s * r s = C_p * (r s) ^ 2 by ring]
        nlinarith only [hdp_le, htan_ge, hterm, hr_pos s hs_nn, hc_pos]
      have hdrop := hdec ⟨le_rfl, ht₀_le_t₁⟩ ⟨ht₀_le_t₁, le_rfl⟩ ht₀_le_t₁
      dsimp only at hdrop
      rw [hτ_eq] at hdrop
      have ht0_Tp : T_p ≤ t₀ := le_trans (le_trans (le_max_right T_r T_p) (le_max_right 0 _)) ht₀
      have ht1_Tp : T_p ≤ t₁ := le_trans ht0_Tp ht₀_le_t₁
      have hp0 := hTp t₀ ht0_Tp; rw [Real.dist_eq] at hp0
      have hp1 := hTp t₁ ht1_Tp; rw [Real.dist_eq] at hp1
      nlinarith only [hc_pos, hΔτ_pos, (abs_lt.mp hp0).1, (abs_lt.mp hp0).2, (abs_lt.mp hp1).1, (abs_lt.mp hp1).2, hdrop]
  -- Step 3.3: Connectedness + finiteness of `U_crit` gives convergence to ONE critical point!
  have hsep : ∃ δ_sep > 0, ∀ v₁ ∈ U_crit, ∀ v₂ ∈ U_crit, v₁ ≠ v₂ → 3 * δ_sep ≤ ‖v₁ - v₂‖ := by
    let P_set : Set ℝ := { d | ∃ v₁ ∈ U_crit, ∃ v₂ ∈ U_crit, v₁ ≠ v₂ ∧ d = ‖v₁ - v₂‖ }
    have hP_fin : P_set.Finite := by
      have hsub : P_set ⊆ (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => ‖p.1 - p.2‖) '' (U_crit ×ˢ U_crit) := by
        rintro d ⟨v₁, hv₁, v₂, hv₂, _, rfl⟩; exact ⟨(v₁, v₂), ⟨hv₁, hv₂⟩, rfl⟩
      exact ((hU_fin.prod hU_fin).image _).subset hsub
    rcases P_set.eq_empty_or_nonempty with hemp | hne
    · refine ⟨1, one_pos, fun v₁ hv₁ v₂ hv₂ hne' => ?_⟩
      have hmem : ‖v₁ - v₂‖ ∈ P_set := ⟨v₁, hv₁, v₂, hv₂, hne', rfl⟩
      rw [hemp] at hmem; exact hmem.elim
    · obtain ⟨d_min, hd_mem, hd_min⟩ := hP_fin.exists_minimalFor id P_set hne
      obtain ⟨v₁, _, v₂, _, hv_ne, rfl⟩ := hd_mem
      have hd_pos : 0 < ‖v₁ - v₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv_ne)
      refine ⟨‖v₁ - v₂‖ / 3, by linarith, fun w₁ hw₁ w₂ hw₂ hne' => ?_⟩
      have hle : ‖v₁ - v₂‖ ≤ ‖w₁ - w₂‖ := by
        by_contra hlt; push Not at hlt
        exact absurd (hd_min ⟨w₁, hw₁, w₂, hw₂, hne', rfl⟩ (le_of_lt hlt)) (not_le_of_gt hlt)
      linarith
  obtain ⟨δ_sep, hδ_sep, hsep_le⟩ := hsep
  obtain ⟨T_sep, hT_sep_nn, hnear_sep⟩ := hu_near_crit δ_sep hδ_sep
  obtain ⟨u_star, hu_star_mem, hu_T_near⟩ := hnear_sep T_sep le_rfl
  -- Show `∀ t ≥ T_sep, ‖u t - u_star‖ < δ_sep` via connectedness of `Ici T_sep`!
  have hu_stay : ∀ t ≥ T_sep, ‖u t - u_star‖ < δ_sep := by
    let u_ext : ℝ → Fin 3 → ℝ := fun t => u (max t 0)
    have hu_contOn : ContinuousOn u (Ici 0) := fun s hs => (hu_d s hs).choose_spec.1.continuousAt.continuousWithinAt
    have hu_ext_cont : Continuous u_ext :=
      hu_contOn.comp_continuous (continuous_id.max continuous_const) (fun s => le_max_right s 0)
    let U₁ : Set ℝ := u_ext ⁻¹' ball u_star δ_sep
    let U₂ : Set ℝ := ⋃ v ∈ U_crit \ {u_star}, u_ext ⁻¹' ball v δ_sep
    have hU₁_open : IsOpen U₁ := isOpen_ball.preimage hu_ext_cont
    have hU₂_open : IsOpen U₂ := isOpen_biUnion fun _ _ => isOpen_ball.preimage hu_ext_cont
    have hcov : Ici T_sep ⊆ U₁ ∪ U₂ := fun t ht => by
      have ht_nn : 0 ≤ t := le_trans hT_sep_nn ht
      obtain ⟨v, hv_mem, hv_near⟩ := hnear_sep t ht
      by_cases hvu : v = u_star
      · left; subst hvu
        simpa only [U₁, u_ext, mem_preimage, Metric.mem_ball, dist_eq_norm, max_eq_left ht_nn] using hv_near
      · right; rw [Set.mem_iUnion₂]
        exact ⟨v, ⟨hv_mem, hvu⟩, by simpa only [u_ext, mem_preimage, Metric.mem_ball, dist_eq_norm, max_eq_left ht_nn] using hv_near⟩
    have hdisj : Disjoint U₁ U₂ := by
      rw [Set.disjoint_left]; intro t ht1 ht2
      rw [Set.mem_iUnion₂] at ht2
      obtain ⟨v, ⟨hv_mem, hvu⟩, ht2⟩ := ht2
      have h1 : ‖u_ext t - u_star‖ < δ_sep := by simpa only [U₁, mem_preimage, Metric.mem_ball, dist_eq_norm] using ht1
      have h2 : ‖u_ext t - v‖ < δ_sep := by simpa only [mem_preimage, Metric.mem_ball, dist_eq_norm] using ht2
      have hsep_v := hsep_le u_star hu_star_mem v hv_mem (Ne.symm hvu)
      have htri : ‖u_star - v‖ ≤ ‖u_star - u_ext t‖ + ‖u_ext t - v‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (u_star - u_ext t) (u_ext t - v)
      rw [norm_sub_rev u_star (u_ext t)] at htri
      linarith only [h1, h2, hsep_v, htri, hδ_sep]
    have h1_ne : (Ici T_sep ∩ U₁).Nonempty := ⟨T_sep, Set.self_mem_Ici,
      by simpa only [U₁, u_ext, mem_preimage, Metric.mem_ball, dist_eq_norm, max_eq_left hT_sep_nn] using hu_T_near⟩
    intro t ht
    rcases hcov ht with ht1 | ht2
    · simpa only [U₁, u_ext, mem_preimage, Metric.mem_ball, dist_eq_norm, max_eq_left (le_trans hT_sep_nn ht)] using ht1
    · exfalso
      have h2_ne : (Ici T_sep ∩ U₂).Nonempty := ⟨t, ht, ht2⟩
      obtain ⟨s, _, hs1, hs2⟩ := isPreconnected_Ici (a := T_sep) U₁ U₂ hU₁_open hU₂_open hcov h1_ne h2_ne
      exact Set.disjoint_left.mp hdisj hs1 hs2
  -- Conclude `Tendsto u atTop (nhds u_star)`!
  have hu_lim : Tendsto u atTop (nhds u_star) := by
    rw [Metric.tendsto_atTop]
    intro ε hε_pos
    obtain ⟨T_ε, _, hnear_ε⟩ := hu_near_crit (min ε δ_sep) (lt_min hε_pos hδ_sep)
    refine ⟨max T_sep T_ε, fun t ht => ?_⟩
    obtain ⟨v, hv_mem, hv_near⟩ := hnear_ε t (le_trans (le_max_right _ _) ht)
    have hstay := hu_stay t (le_trans (le_max_left _ _) ht)
    have hveq : v = u_star := by
      by_contra hne
      have hsep_v := hsep_le u_star hu_star_mem v hv_mem (Ne.symm hne)
      have htri : ‖u_star - v‖ ≤ ‖u_star - u t‖ + ‖u t - v‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (u_star - u t) (u t - v)
      rw [norm_sub_rev u_star (u t)] at htri
      linarith [min_le_right ε δ_sep]
    subst hveq
    rw [dist_eq_norm]; exact lt_of_lt_of_le hv_near (min_le_left ε δ_sep)
  refine ⟨R.Binv *ᵥ u_star, hu_star_mem.2, ?_, hr_lim⟩
  rw [mulVec_mulVec, R.hB_Binv, one_mulVec]
  exact hu_lim

/-! ### Part 5: Slow-Clock Chart Reparametrization & Final Zero-Volume Basin Theorem (O'Keeffe Prop. 2) -/

/-- Reparametrizing a trajectory `x(t)` that stays in the chart neighborhood of `u*` for all `t ≥ m`
(`1 ≤ m`) by the shifted slow clock `τ_m(t) = ∫_{m}^{t} r(s) ds` yields a forward trajectory `q(τ)`
of `chartField B u* e₁ e₂ κ` staying in `ball 0 (κ * ρ)` for all `τ ≥ 0` with `blowDownMap (q 0) = x m`! -/
lemma slow_clock_chart_trajectory {W : Matrix (Fin 3) (Fin 3) ℝ} {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (B : ProductCubicBlowUp W F) {x : ℝ → Fin 3 → ℝ}
    (hx_d : ∀ t ≥ 0, HasDerivAt x (F (x t)) t)
    (hx_in : ∀ t ≥ 0, dotProduct (x t) (W *ᵥ x t) < B.r₀ ^ 2)
    (hx0 : x 0 ≠ 0)
    {u_star e₁ e₂ : Fin 3 → ℝ} {κ ρ : ℝ}
    (hu : dotProduct u_star u_star = 1) (he₁ : dotProduct e₁ e₁ = 1) (he₂ : dotProduct e₂ e₂ = 1)
    (hu1 : dotProduct u_star e₁ = 0) (hu2 : dotProduct u_star e₂ = 0) (h12 : dotProduct e₁ e₂ = 0)
    (hκ_pos : 0 < κ) (hρ_pos : 0 < ρ)
    {m : ℕ} (hm : 1 ≤ m)
    (hstay : ∀ t ≥ (m : ℝ),
      let R := mkSPD3Root B.hW
      let r := Real.sqrt (dotProduct (R.B *ᵥ x t) (R.B *ᵥ x t))
      let u := r⁻¹ • (R.B *ᵥ x t)
      r < κ * ρ ∧ 1 / 2 < dotProduct u u_star ∧
      |dotProduct u e₁ / dotProduct u u_star| < ρ ∧
      |dotProduct u e₂ / dotProduct u u_star| < ρ) :
    let R := mkSPD3Root B.hW
    ∃ q₀ ∈ ball (0 : Fin 3 → ℝ) (κ * ρ),
      blowDownMap R.Binv u_star e₁ e₂ κ q₀ = x (m : ℝ) ∧
      ∃ q : ℝ → Fin 3 → ℝ, q 0 = q₀ ∧
        (∀ τ ≥ 0, q τ ∈ ball (0 : Fin 3 → ℝ) (κ * ρ)) ∧
        (∀ τ ≥ 0, HasDerivAt q (chartField B u_star e₁ e₂ κ (q τ)) τ) := by
  intro R
  obtain ⟨C_r, _, _, hCr_pos, _, _, hpol⟩ := blowUp_polar_derivs B
  have hpol_x := hpol x hx_d hx_in hx0
  let y : ℝ → Fin 3 → ℝ := fun t => R.B *ᵥ x t
  let r : ℝ → ℝ := fun t => Real.sqrt (dotProduct (y t) (y t))
  let u : ℝ → Fin 3 → ℝ := fun t => (r t)⁻¹ • y t
  let ω : ℝ → Fin 3 → ℝ := fun t => R.Binv *ᵥ u t
  have hr_pos : ∀ t ≥ 0, 0 < r t := fun t ht => (hpol_x t ht).1
  have hu_unit : ∀ t ≥ 0, dotProduct (u t) (u t) = 1 := fun t ht => (hpol_x t ht).2.2.1
  have hx_eq : ∀ t ≥ 0, x t = r t • ω t := fun t ht => (hpol_x t ht).2.2.2.1
  have hr_d_raw : ∀ t ≥ 0, ∃ dr : ℝ, HasDerivAt r dr t ∧ |dr| ≤ C_r * (r t) ^ 2 :=
    fun t ht => (hpol_x t ht).2.2.2.2.1
  -- Build shifted slow clock `τ_m t = (∫ 0..t, r (max s 0)) - (∫ 0..m, r (max s 0))`!
  let τ₀ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, r (max s 0)
  obtain ⟨hτ₀_d, hτ₀_mono, hτ₀_top⟩ := slow_clock_properties hCr_pos hr_pos hr_d_raw
  let τ_m : ℝ → ℝ := fun t => τ₀ t - τ₀ (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hτm_d : ∀ t ≥ 0, HasDerivAt τ_m (r t) t := fun t ht => (hτ₀_d t ht).sub_const (τ₀ (m : ℝ))
  have hτm_mono : StrictMonoOn τ_m (Ici 0) := fun a ha b hb hab => sub_lt_sub_right (hτ₀_mono ha hb hab) _
  have hτm_m : τ_m (m : ℝ) = 0 := sub_self _
  have hτm_0_neg : τ_m 0 < 0 :=
    calc τ_m 0 < τ_m (m : ℝ) := hτm_mono Set.self_mem_Ici (le_of_lt hm_pos) hm_pos
      _ = 0 := hτm_m
  have hτm_top : Tendsto τ_m atTop atTop := tendsto_atTop_add_const_right _ _ hτ₀_top
  -- Inverse `t_of : ℝ → ℝ` on the open interval `Ioi (τ_m 0)` (which contains `Ici 0`!)!
  have hex_inv : ∀ s > τ_m 0, ∃ t > 0, τ_m t = s := fun s hs => by
    obtain ⟨t_hi, ht_hi⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hτm_top s)
    let b := max 0 t_hi
    have hcont : ContinuousOn τ_m (Icc 0 b) := fun t ht => (hτm_d t ht.1).continuousAt.continuousWithinAt
    have hmem : s ∈ Icc (τ_m 0) (τ_m b) := ⟨le_of_lt hs, ht_hi b (le_max_right 0 t_hi)⟩
    obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc (le_max_left 0 t_hi) hcont hmem
    have ht_pos : 0 < t := lt_of_le_of_ne ht_mem.1 fun h0 => by rw [h0, ht_eq] at hs; exact lt_irrefl _ hs
    exact ⟨t, ht_pos, ht_eq⟩
  let t_of : ℝ → ℝ := fun s => if h : τ_m 0 < s then (hex_inv s h).choose else 0
  have ht_of_spec : ∀ s > τ_m 0, 0 < t_of s ∧ τ_m (t_of s) = s := fun s hs => by
    have hrew : t_of s = (hex_inv s hs).choose := by
      dsimp only [t_of]; split_ifs with h
      · rfl
      · exact absurd hs h
    rw [hrew]; exact (hex_inv s hs).choose_spec
  have ht_of_inj : ∀ s > τ_m 0, ∀ t ≥ 0, τ_m t = s → t_of s = t := fun s hs t ht heq => by
    obtain ⟨ht'_pos, ht'_eq⟩ := ht_of_spec s hs
    rcases lt_trichotomy (t_of s) t with hlt | heq' | hgt
    · exact absurd (ht'_eq.trans heq.symm) (ne_of_lt (hτm_mono (le_of_lt ht'_pos) ht hlt))
    · exact heq'
    · exact absurd (heq.trans ht'_eq.symm) (ne_of_lt (hτm_mono ht (le_of_lt ht'_pos) hgt))
  have ht_of_0 : t_of 0 = (m : ℝ) := ht_of_inj 0 hτm_0_neg (m : ℝ) (le_of_lt hm_pos) hτm_m
  have ht_of_ge_m : ∀ s ≥ 0, (m : ℝ) ≤ t_of s := fun s hs => by
    obtain ⟨ht_pos, ht_eq⟩ := ht_of_spec s (lt_of_lt_of_le hτm_0_neg hs)
    by_contra hlt; push Not at hlt
    have h1 := hτm_mono (le_of_lt ht_pos) (le_of_lt hm_pos) hlt
    rw [ht_eq, hτm_m] at h1; linarith
  -- Continuity and derivative `HasDerivAt t_of (r (t_of s))⁻¹ s` for all `s ≥ 0`!
  have ht_of_deriv : ∀ s ≥ 0, HasDerivAt t_of (r (t_of s))⁻¹ s := fun s hs => by
    have hs_gt : τ_m 0 < s := lt_of_lt_of_le hτm_0_neg hs
    obtain ⟨ht_pos, ht_eq⟩ := ht_of_spec s hs_gt
    have hf_d : HasDerivAt τ_m (r (t_of s)) (t_of s) := hτm_d (t_of s) (le_of_lt ht_pos)
    have hf_ne : r (t_of s) ≠ 0 := ne_of_gt (hr_pos (t_of s) (le_of_lt ht_pos))
    have hcont_at : ContinuousAt t_of s := by
      rw [Metric.continuousAt_iff]
      intro ε hε_pos
      let ε' := min ε (t_of s / 2)
      have hε'_pos : 0 < ε' := lt_min hε_pos (half_pos ht_pos)
      have hlo_nn : 0 ≤ t_of s - ε' := by linarith [min_le_right ε (t_of s / 2)]
      have hhi_nn : 0 ≤ t_of s + ε' := by linarith
      have hlo_lt : τ_m (t_of s - ε') < s := by
        calc τ_m (t_of s - ε') < τ_m (t_of s) := hτm_mono hlo_nn (le_of_lt ht_pos) (by linarith)
          _ = s := ht_eq
      have hhi_gt : s < τ_m (t_of s + ε') := by
        calc s = τ_m (t_of s) := ht_eq.symm
          _ < τ_m (t_of s + ε') := hτm_mono (le_of_lt ht_pos) hhi_nn (by linarith)
      let δ := min (s - τ_m (t_of s - ε')) (min (τ_m (t_of s + ε') - s) (s - τ_m 0))
      have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
      refine ⟨δ, hδ_pos, fun s' hs' => ?_⟩
      rw [Real.dist_eq] at hs' ⊢
      have hδ1 : δ ≤ s - τ_m (t_of s - ε') := min_le_left _ _
      have hδ2 : δ ≤ τ_m (t_of s + ε') - s := le_trans (min_le_right _ _) (min_le_left _ _)
      have hδ3 : δ ≤ s - τ_m 0 := le_trans (min_le_right _ _) (min_le_right _ _)
      have hs'_gt0 : τ_m 0 < s' := by linarith only [(abs_lt.mp hs').1, hδ3]
      obtain ⟨ht'_pos, ht'_eq⟩ := ht_of_spec s' hs'_gt0
      have h1 : τ_m (t_of s - ε') < τ_m (t_of s') := by rw [ht'_eq]; linarith only [(abs_lt.mp hs').1, hδ1]
      have h2 : τ_m (t_of s') < τ_m (t_of s + ε') := by rw [ht'_eq]; linarith only [(abs_lt.mp hs').2, hδ2]
      have hlt1 : t_of s - ε' < t_of s' := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq] at h1; exact lt_irrefl _ h1
        · exact absurd (hτm_mono (le_of_lt ht'_pos) hlo_nn hlt) (not_lt_of_gt h1)
      have hlt2 : t_of s' < t_of s + ε' := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq] at h2; exact lt_irrefl _ h2
        · exact absurd (hτm_mono hhi_nn (le_of_lt ht'_pos) hlt) (not_lt_of_gt h2)
      rw [abs_lt]; constructor <;> linarith [min_le_left ε (t_of s / 2)]
    have hlocal : ∀ᶠ s' in nhds s, τ_m (t_of s') = s' :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds hs_gt) fun s' hs' => (ht_of_spec s' hs').2
    exact HasDerivAt.of_local_left_inverse hcont_at hf_d hf_ne hlocal
  -- Define chart trajectory `q(τ)` for `τ ≥ 0`!
  let s₁_fn : ℝ → ℝ := fun t => dotProduct (u t) e₁ / dotProduct (u t) u_star
  let s₂_fn : ℝ → ℝ := fun t => dotProduct (u t) e₂ / dotProduct (u t) u_star
  let q : ℝ → Fin 3 → ℝ := fun τ => ![r (t_of τ), κ * s₁_fn (t_of τ), κ * s₂_fn (t_of τ)]
  have hq_in : ∀ τ ≥ 0, q τ ∈ ball (0 : Fin 3 → ℝ) (κ * ρ) := fun τ hτ => by
    have htm := ht_of_ge_m τ hτ
    have htm_nn : 0 ≤ t_of τ := le_trans (le_of_lt hm_pos) htm
    obtain ⟨hr_lt, _, hs1_lt, hs2_lt⟩ := hstay (t_of τ) htm
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (mul_pos hκ_pos hρ_pos)]
    intro i
    rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl
    · simpa [q, Real.norm_eq_abs, abs_of_pos (hr_pos (t_of τ) htm_nn)] using hr_lt
    · simp only [q, Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs, abs_mul, abs_of_pos hκ_pos]
      exact mul_lt_mul_of_pos_left hs1_lt hκ_pos
    · simp only [q, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, abs_mul, abs_of_pos hκ_pos]
      exact mul_lt_mul_of_pos_left hs2_lt hκ_pos
  have hbd_0 : blowDownMap R.Binv u_star e₁ e₂ κ (q 0) = x (m : ℝ) := by
    have hm_nn : 0 ≤ (m : ℝ) := le_of_lt hm_pos
    obtain ⟨_, hu_pos, _, _⟩ := hstay (m : ℝ) le_rfl
    unfold blowDownMap
    simp only [q, ht_of_0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [mul_div_cancel_left₀ _ (ne_of_gt hκ_pos), mul_div_cancel_left₀ _ (ne_of_gt hκ_pos)]
    have hinv := sphereChart_inv hu he₁ he₂ hu1 hu2 h12 (hu_unit (m : ℝ) hm_nn) (by linarith)
    dsimp only [s₁_fn, s₂_fn]; rw [hinv, mulVec_smul]; exact (hx_eq (m : ℝ) hm_nn).symm
  -- Verify `HasDerivAt q (chartField B u* e₁ e₂ κ (q τ)) τ` for ALL `τ ≥ 0`!
  have hq_d : ∀ τ ≥ 0, HasDerivAt q (chartField B u_star e₁ e₂ κ (q τ)) τ := fun τ hτ => by
    let t := t_of τ
    have htm : (m : ℝ) ≤ t := ht_of_ge_m τ hτ
    have ht_nn : 0 ≤ t := le_trans (le_of_lt hm_pos) htm
    have hrt_pos : 0 < r t := hr_pos t ht_nn
    have hrt_ne : r t ≠ 0 := ne_of_gt hrt_pos
    obtain ⟨_, hu_pos_half, _, _⟩ := hstay t htm
    have ha_pos : 0 < dotProduct (u t) u_star := by linarith
    have ha_ne : dotProduct (u t) u_star ≠ 0 := ne_of_gt ha_pos
    have hsc_eq : sphereChart u_star e₁ e₂ (s₁_fn t) (s₂_fn t) = u t :=
      sphereChart_inv hu he₁ he₂ hu1 hu2 h12 (hu_unit t ht_nn) ha_pos
    -- Also `1 / dotProduct (u t) u_star = √(1 + (s₁_fn t)² + (s₂_fn t)²)`.
    have hD_eq : Real.sqrt (1 + (s₁_fn t) ^ 2 + (s₂_fn t) ^ 2) = 1 / dotProduct (u t) u_star := by
      have hdot_sc : dotProduct (sphereChart u_star e₁ e₂ (s₁_fn t) (s₂_fn t)) u_star =
          1 / Real.sqrt (1 + (s₁_fn t) ^ 2 + (s₂_fn t) ^ 2) := by
        unfold sphereChart
        simp only [smul_dotProduct, add_dotProduct, smul_eq_mul, hu, dotProduct_comm e₁ u_star,
          dotProduct_comm e₂ u_star, hu1, hu2]; ring
      rw [hsc_eq] at hdot_sc
      have hD_pos : 0 < Real.sqrt (1 + (s₁_fn t) ^ 2 + (s₂_fn t) ^ 2) := Real.sqrt_pos.mpr (by positivity)
      field_simp [ha_ne, ne_of_gt hD_pos] at hdot_sc ⊢; linarith
    -- Extract the exact `t`-derivatives of `r` and `u` from `hpol_x t ht_nn`!
    let g_t := -R.Binv *ᵥ gradProdCubic (ω t) + r t • (R.B *ᵥ B.rem (r t) (ω t))
    have hu_t_d : HasDerivAt u (r t • (g_t - dotProduct (u t) g_t • u t)) t := by
      obtain ⟨du, hdu_d, _, hdu_eq⟩ := (hpol_x t ht_nn).2.2.2.2.2.1
      rw [hdu_eq] at hdu_d; exact hdu_d
    have hr_t_d : HasDerivAt r ((r t) ^ 2 * dotProduct (u t) g_t) t := by
      have hy_t_d : HasDerivAt y ((r t) ^ 2 • g_t) t := by
        have hF_eval : R.B *ᵥ F (x t) = (r t) ^ 2 • g_t := by
          have hω_ell : dotProduct (ω t) (W *ᵥ ω t) = 1 := by dsimp only [ω]; rw [R.dot_Binv_W]; exact hu_unit t ht_nn
          rw [hx_eq t ht_nn, B.hF_eq (le_of_lt hrt_pos) (hpol_x t ht_nn).2.1 hω_ell, mulVec_smul, mulVec_add, mulVec_smul]
          have hBS : R.B *ᵥ (-R.S *ᵥ gradProdCubic (ω t)) = -R.Binv *ᵥ gradProdCubic (ω t) := by
            rw [neg_mulVec, mulVec_neg, R.S_mulVec, mulVec_mulVec, R.hB_Binv, one_mulVec, neg_mulVec]
          rw [hBS]
        rw [← hF_eval, hasDerivAt_pi]; intro i
        have hsum : (fun s => (R.B *ᵥ x s) i) = fun s => ∑ j : Fin 3, R.B i j * x s j := rfl
        rw [hsum]
        simpa [mulVec, dotProduct] using HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
          ((hasDerivAt_pi.mp (hx_d t ht_nn) j).const_mul (R.B i j))
      have hysq_pos : 0 < dotProduct (y t) (y t) := by
        have hsq := R.dot_B (x t) (x t)
        rw [hsq]; exact B.hW.2 (x t) (blowUp_nonzero_stays_nonzero B hx_d hx_in hx0 t ht_nn)
      have hysq_d : HasDerivAt (fun s => dotProduct (y s) (y s)) (2 * (r t) ^ 3 * dotProduct (u t) g_t) t := by
        have hfun : (fun s => dotProduct (y s) (y s)) = fun s => ∑ i : Fin 3, y s i * y s i := rfl
        rw [hfun]
        have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
          (hasDerivAt_pi.mp hy_t_d i).mul (hasDerivAt_pi.mp hy_t_d i)
        convert h1 using 1
        have hy_eq : y t = r t • u t := by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hrt_ne, one_smul]
        simp only [hy_eq, Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three]; ring
      have h1 := hysq_d.sqrt (ne_of_gt hysq_pos)
      convert h1 using 1
      change (r t) ^ 2 * dotProduct (u t) g_t = 2 * (r t) ^ 3 * dotProduct (u t) g_t / (2 * r t)
      field_simp [hrt_ne]
    -- Helper for derivative of `t ↦ dotProduct (u t) v` for constant `v`!
    have hdot_u_d : ∀ v : Fin 3 → ℝ,
        HasDerivAt (fun s => dotProduct (u s) v)
          (r t * (dotProduct g_t v - dotProduct (u t) g_t * dotProduct (u t) v)) t := fun v => by
      have hfun : (fun s => dotProduct (u s) v) = fun s => ∑ i : Fin 3, u s i * v i := rfl
      rw [hfun]
      have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        (hasDerivAt_pi.mp hu_t_d i).mul_const (v i)
      convert h1 using 1
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three]; ring
    -- Helper for derivative of `t ↦ dotProduct (u t) e_k / dotProduct (u t) u_star`!
    have hs_k_d : ∀ e_k : Fin 3 → ℝ,
        HasDerivAt (fun s => dotProduct (u s) e_k / dotProduct (u s) u_star)
          (r t * Real.sqrt (1 + (s₁_fn t) ^ 2 + (s₂_fn t) ^ 2) *
            (dotProduct g_t e_k - (dotProduct (u t) e_k / dotProduct (u t) u_star) * dotProduct g_t u_star)) t := fun e_k => by
      have hdiv := (hdot_u_d e_k).div (hdot_u_d u_star) ha_ne
      convert hdiv using 1
      rw [hD_eq]; field_simp [ha_ne]; ring
    -- Check all 3 components of `HasDerivAt q (chartField B u* e₁ e₂ κ (q τ)) τ`!
    have htof_d : HasDerivAt t_of (r t)⁻¹ τ := ht_of_deriv τ hτ
    have hq0_eq : q τ 0 = r t := rfl
    have hq_div1 : q τ 1 / κ = s₁_fn t := by
      simp only [q, Matrix.cons_val_one, Matrix.cons_val_zero]; exact mul_div_cancel_left₀ _ (ne_of_gt hκ_pos)
    have hq_div2 : q τ 2 / κ = s₂_fn t := by
      simp only [q, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; exact mul_div_cancel_left₀ _ (ne_of_gt hκ_pos)
    have hmax_r : max (r t) 0 = r t := max_eq_left (le_of_lt hrt_pos)
    have hcf_eq : chartField B u_star e₁ e₂ κ (q τ) =
        ![r t * dotProduct (u t) g_t,
          κ * Real.sqrt (1 + (s₁_fn t) ^ 2 + (s₂_fn t) ^ 2) * (dotProduct g_t e₁ - s₁_fn t * dotProduct g_t u_star),
          κ * Real.sqrt (1 + (s₁_fn t) ^ 2 + (s₂_fn t) ^ 2) * (dotProduct g_t e₂ - s₂_fn t * dotProduct g_t u_star)] := by
      unfold chartField
      dsimp only
      rw [hq0_eq, hq_div1, hq_div2, hsc_eq, hmax_r]
    rw [hcf_eq, hasDerivAt_pi]; intro i
    rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl
    · -- Component 0
      have hcomp := hr_t_d.comp τ htof_d
      change HasDerivAt (r ∘ t_of) _ τ
      convert hcomp using 1
      simp only [Matrix.cons_val_zero]
      field_simp [hrt_ne]
    · -- Component 1
      have hcomp := ((hs_k_d e₁).const_mul κ).comp τ htof_d
      change HasDerivAt ((fun y => κ * s₁_fn y) ∘ t_of) _ τ
      convert hcomp using 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      dsimp only [s₁_fn]
      field_simp [hrt_ne, ha_ne]
    · -- Component 2
      have hcomp := ((hs_k_d e₂).const_mul κ).comp τ htof_d
      change HasDerivAt ((fun y => κ * s₂_fn y) ∘ t_of) _ τ
      convert hcomp using 1
      simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      dsimp only [s₂_fn]
      field_simp [hrt_ne, ha_ne]
  exact ⟨q 0, hq_in 0 le_rfl, hbd_0, q, rfl, hq_in, hq_d⟩

/-- **Main Theorem of `ProductCubicSaddle` (Unconditional Lean 4 Proof of O'Keeffe Proposition 2 /
Appendix D)**: for ANY symmetric positive-definite `3 × 3` matrix `W` and ANY vector field `F`
satisfying `ProductCubicBlowUp W F`, the local basin of attraction of `0`
  `S_loc = { x₀ | ∃ x, x 0 = x₀ ∧ (∀ t ≥ 0, HasDerivAt x (F (x t)) t) ∧
                     (∀ t ≥ 0, x(t) · W x(t) < r₀²) ∧ x(t) → 0 }`
has 3D Lebesgue measure zero (`MeasureTheory.volume S_loc = 0`)! -/
theorem product_cubic_saddle_null_basin {W : Matrix (Fin 3) (Fin 3) ℝ}
    {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (B : ProductCubicBlowUp W F) :
    volume { x₀ : Fin 3 → ℝ | ∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧
      (∀ t ≥ 0, HasDerivAt x (F (x t)) t) ∧
      (∀ t ≥ 0, dotProduct (x t) (W *ᵥ x t) < B.r₀ ^ 2) ∧
      Tendsto x atTop (nhds 0) } = 0 := by
  let R := mkSPD3Root B.hW
  let S_loc : Set (Fin 3 → ℝ) := { x₀ | ∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧
    (∀ t ≥ 0, HasDerivAt x (F (x t)) t) ∧
    (∀ t ≥ 0, dotProduct (x t) (W *ᵥ x t) < B.r₀ ^ 2) ∧
    Tendsto x atTop (nhds 0) }
  let Crit : Set (Fin 3 → ℝ) := { ω | IsEllipsoidCrit W ω }
  have hCrit_fin : Crit.Finite := (ellipsoid_crit_finite_14 B.hW).1
  obtain ⟨L, hL⟩ := B.hF_lip
  -- For each critical direction `ω* ∈ Crit`, package its null blow-down trapped set!
  have hnull_per_crit : ∀ ω_star ∈ Crit,
      ∃ (u_star e₁ e₂ : Fin 3 → ℝ) (κ ρ : ℝ) (N_null : Set (Fin 3 → ℝ)),
        u_star = R.B *ᵥ ω_star ∧
        dotProduct u_star u_star = 1 ∧ dotProduct e₁ e₁ = 1 ∧ dotProduct e₂ e₂ = 1 ∧
        dotProduct u_star e₁ = 0 ∧ dotProduct u_star e₂ = 0 ∧ dotProduct e₁ e₂ = 0 ∧
        0 < κ ∧ 0 < ρ ∧ volume N_null = 0 ∧
        ∀ (x : ℝ → Fin 3 → ℝ),
          (∀ t ≥ 0, HasDerivAt x (F (x t)) t) →
          (∀ t ≥ 0, dotProduct (x t) (W *ᵥ x t) < B.r₀ ^ 2) →
          x 0 ≠ 0 →
          (∀ t ≥ 0, True) →
          Tendsto (fun t => (Real.sqrt (dotProduct (R.B *ᵥ x t) (R.B *ᵥ x t)))⁻¹ • (R.B *ᵥ x t))
            atTop (nhds u_star) →
          Tendsto (fun t => Real.sqrt (dotProduct (R.B *ᵥ x t) (R.B *ᵥ x t))) atTop (nhds 0) →
          ∃ m : ℕ, 1 ≤ m ∧ x (m : ℝ) ∈ N_null := by
    intro ω_star hcrit
    obtain ⟨u_star, e₁, e₂, κ, ρ, hu_eq, hu, he₁, he₂, hu1, hu2, h12, hκ_pos, hρ_pos, _, _, hbd_null⟩ :=
      crit_direction_blowDown_trapped_null B hcrit
    let Trapped : Set (Fin 3 → ℝ) := { q₀ ∈ ball (0 : Fin 3 → ℝ) (κ * ρ) |
      ∃ q : ℝ → Fin 3 → ℝ, q 0 = q₀ ∧
        (∀ τ ≥ 0, q τ ∈ ball (0 : Fin 3 → ℝ) (κ * ρ)) ∧
        (∀ τ ≥ 0, HasDerivAt q (chartField B u_star e₁ e₂ κ (q τ)) τ) }
    have hN_null : volume (blowDownMap R.Binv u_star e₁ e₂ κ '' Trapped) = 0 :=
      hbd_null Trapped (fun _ h => h.1) (fun _ h => h.2)
    refine ⟨u_star, e₁, e₂, κ, ρ, blowDownMap R.Binv u_star e₁ e₂ κ '' Trapped,
      hu_eq, hu, he₁, he₂, hu1, hu2, h12, hκ_pos, hρ_pos, hN_null, ?_⟩
    intro x hx_d hx_in hx0 _ hu_lim hr_lim
    -- Eventually `r t < κ * ρ`, `u t · u* > 1/2`, `|u t · e_k / u t · u*| < ρ`!
    have hdot_cont : ∀ v : Fin 3 → ℝ, Continuous (fun z : Fin 3 → ℝ => dotProduct z v) := fun v => by
      simp only [dotProduct, Fin.sum_univ_three]; fun_prop
    have hlim_a : Tendsto (fun t => dotProduct ((Real.sqrt (dotProduct (R.B *ᵥ x t) (R.B *ᵥ x t)))⁻¹ • (R.B *ᵥ x t)) u_star)
        atTop (nhds 1) := by rw [← hu]; exact ((hdot_cont u_star).tendsto u_star).comp hu_lim
    have hlim_b1 : Tendsto (fun t => dotProduct ((Real.sqrt (dotProduct (R.B *ᵥ x t) (R.B *ᵥ x t)))⁻¹ • (R.B *ᵥ x t)) e₁)
        atTop (nhds 0) := by rw [← hu1]; exact ((hdot_cont e₁).tendsto u_star).comp hu_lim
    have hlim_b2 : Tendsto (fun t => dotProduct ((Real.sqrt (dotProduct (R.B *ᵥ x t) (R.B *ᵥ x t)))⁻¹ • (R.B *ᵥ x t)) e₂)
        atTop (nhds 0) := by rw [← hu2]; exact ((hdot_cont e₂).tendsto u_star).comp hu_lim
    have hlim_s1 : Tendsto (fun t =>
        dotProduct ((Real.sqrt (dotProduct (R.B *ᵥ x t) (R.B *ᵥ x t)))⁻¹ • (R.B *ᵥ x t)) e₁ /
        dotProduct ((Real.sqrt (dotProduct (R.B *ᵥ x t) (R.B *ᵥ x t)))⁻¹ • (R.B *ᵥ x t)) u_star)
        atTop (nhds 0) := by
      have h := hlim_b1.div hlim_a one_ne_zero
      rw [zero_div] at h; exact h
    have hlim_s2 : Tendsto (fun t =>
        dotProduct ((Real.sqrt (dotProduct (R.B *ᵥ x t) (R.B *ᵥ x t)))⁻¹ • (R.B *ᵥ x t)) e₂ /
        dotProduct ((Real.sqrt (dotProduct (R.B *ᵥ x t) (R.B *ᵥ x t)))⁻¹ • (R.B *ᵥ x t)) u_star)
        atTop (nhds 0) := by
      have h := hlim_b2.div hlim_a one_ne_zero
      rw [zero_div] at h; exact h
    have hev_r : ∀ᶠ t in atTop, Real.sqrt (dotProduct (R.B *ᵥ x t) (R.B *ᵥ x t)) < κ * ρ :=
      hr_lim.eventually (Iio_mem_nhds (mul_pos hκ_pos hρ_pos))
    have hev_a : ∀ᶠ t in atTop, 1 / 2 < dotProduct ((Real.sqrt (dotProduct (R.B *ᵥ x t) (R.B *ᵥ x t)))⁻¹ • (R.B *ᵥ x t)) u_star :=
      hlim_a.eventually (Ioi_mem_nhds (by norm_num))
    have hev_s1 : ∀ᶠ t in atTop, |dotProduct ((Real.sqrt (dotProduct (R.B *ᵥ x t) (R.B *ᵥ x t)))⁻¹ • (R.B *ᵥ x t)) e₁ /
        dotProduct ((Real.sqrt (dotProduct (R.B *ᵥ x t) (R.B *ᵥ x t)))⁻¹ • (R.B *ᵥ x t)) u_star| < ρ := by
      rw [Filter.eventually_atTop]
      obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hlim_s1 ρ hρ_pos
      exact ⟨T₁, fun t ht => by simpa only [Real.dist_eq, sub_zero] using hT₁ t ht⟩
    have hev_s2 : ∀ᶠ t in atTop, |dotProduct ((Real.sqrt (dotProduct (R.B *ᵥ x t) (R.B *ᵥ x t)))⁻¹ • (R.B *ᵥ x t)) e₂ /
        dotProduct ((Real.sqrt (dotProduct (R.B *ᵥ x t) (R.B *ᵥ x t)))⁻¹ • (R.B *ᵥ x t)) u_star| < ρ := by
      rw [Filter.eventually_atTop]
      obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hlim_s2 ρ hρ_pos
      exact ⟨T₂, fun t ht => by simpa only [Real.dist_eq, sub_zero] using hT₂ t ht⟩
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hev_r.and (hev_a.and (hev_s1.and hev_s2)))
    let m : ℕ := max 1 (Nat.ceil (max T 0))
    have hm1 : 1 ≤ m := le_max_left 1 _
    have hmT : T ≤ (m : ℝ) := by
      have h1 : max T 0 ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 1 _))
      exact le_trans (le_max_left T 0) h1
    obtain ⟨q₀, hq₀_in, hbd_eq, q, hq0, hq_ball, hq_d⟩ :=
      slow_clock_chart_trajectory B hx_d hx_in hx0 hu he₁ he₂ hu1 hu2 h12 hκ_pos hρ_pos hm1
        (fun t ht => hT t (le_trans hmT ht))
    exact ⟨m, hm1, q₀, ⟨hq₀_in, q, hq0, hq_ball, hq_d⟩, hbd_eq⟩
  -- For any null set `N` and any `m : ℕ`, the set of initial conditions landing in `N` at time `m` is null!
  classical
  have hpull_null : ∀ (N : Set (Fin 3 → ℝ)), volume N = 0 → ∀ m : ℕ,
      volume { x₀ : Fin 3 → ℝ | ∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧
        (∀ t ≥ 0, HasDerivAt x (F (x t)) t) ∧
        (∀ t ≥ 0, dotProduct (x t) (W *ᵥ x t) < B.r₀ ^ 2) ∧
        x (m : ℝ) ∈ N } = 0 := by
    intro N hN_null m
    let A_m : Set (Fin 3 → ℝ) := { x₀ | ∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧
      (∀ t ≥ 0, HasDerivAt x (F (x t)) t) ∧
      (∀ t ≥ 0, dotProduct (x t) (W *ᵥ x t) < B.r₀ ^ 2) ∧
      x (m : ℝ) ∈ N }
    let h_map : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x₀ =>
      if h : x₀ ∈ A_m then h.choose (m : ℝ) else 0
    have himg_sub : h_map '' A_m ⊆ N := by
      rintro _ ⟨x₀, hx₀, rfl⟩
      have heq : h_map x₀ = hx₀.choose (m : ℝ) := by simp [h_map, hx₀]
      rw [heq]; exact hx₀.choose_spec.2.2.2
    let K_nn : ℝ≥0 := Real.toNNReal (Real.exp (L * (m : ℝ)))
    refine KuramotoODE.addHaar_zero_of_expansive_map_to_null volume
      (K := K_nn) (h := h_map) (S := A_m) ?_ (measure_mono_null himg_sub hN_null)
    intro x₁ hx₁ x₂ hx₂
    have he1 : h_map x₁ = hx₁.choose (m : ℝ) := by simp [h_map, hx₁]
    have he2 : h_map x₂ = hx₂.choose (m : ℝ) := by simp [h_map, hx₂]
    rw [he1, he2, show (K_nn : ℝ) = Real.exp (L * (m : ℝ)) from Real.coe_toNNReal _ (le_of_lt (Real.exp_pos _))]
    have h1 := hx₁.choose_spec
    have h2 := hx₂.choose_spec
    have hgron := blowUp_backward_gronwall B hL (Nat.cast_nonneg m) h1.2.1 h2.2.1 h1.2.2.1 h2.2.2.1
    simpa [h1.1, h2.1] using hgron
  -- Cover `S_loc` by `{0}` plus a finite union (over `Crit`) of countable unions (over `m : ℕ`)!
  let piece : (Fin 3 → ℝ) → Set (Fin 3 → ℝ) := fun ω_star =>
    if h : ω_star ∈ Crit then
      ⋃ m : ℕ, { x₀ : Fin 3 → ℝ | ∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧
        (∀ t ≥ 0, HasDerivAt x (F (x t)) t) ∧
        (∀ t ≥ 0, dotProduct (x t) (W *ᵥ x t) < B.r₀ ^ 2) ∧
        x (m : ℝ) ∈ (hnull_per_crit ω_star h).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose }
    else ∅
  have hcov : S_loc ⊆ ({0} : Set (Fin 3 → ℝ)) ∪ ⋃ ω_star ∈ Crit, piece ω_star := by
    intro x₀ hx₀
    by_cases h0 : x₀ = 0
    · left; exact h0
    · right
      obtain ⟨x, hx0_eq, hx_d, hx_in, hx_lim⟩ := hx₀
      have hx0_ne : x 0 ≠ 0 := by rwa [hx0_eq]
      obtain ⟨ω_star, hcrit, hu_lim, hr_lim⟩ := blowUp_direction_converges B hx_d hx_in hx0_ne hx_lim
      rw [Set.mem_iUnion₂]
      refine ⟨ω_star, hcrit, ?_⟩
      have hpiece : piece ω_star = ⋃ m : ℕ, { x₀ : Fin 3 → ℝ | ∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧
          (∀ t ≥ 0, HasDerivAt x (F (x t)) t) ∧
          (∀ t ≥ 0, dotProduct (x t) (W *ᵥ x t) < B.r₀ ^ 2) ∧
          x (m : ℝ) ∈ (hnull_per_crit ω_star hcrit).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose } := by
        dsimp only [piece]; split_ifs with h
        · rfl
        · exact absurd hcrit h
      rw [hpiece, Set.mem_iUnion]
      have hspec := (hnull_per_crit ω_star hcrit).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
      obtain ⟨m, _, hm_in⟩ := hspec.2.2.2.2.2.2.2.2.2.2 x hx_d hx_in hx0_ne (fun _ _ => trivial)
        (by rw [hspec.1]; exact hu_lim) hr_lim
      exact ⟨m, x, hx0_eq, hx_d, hx_in, hm_in⟩
  have hzero_null : volume ({0} : Set (Fin 3 → ℝ)) = 0 := measure_singleton 0
  have hunion_null : volume (⋃ ω_star ∈ Crit, piece ω_star) = 0 := by
    rw [Set.biUnion_eq_iUnion]
    have : Countable Crit := hCrit_fin.countable.to_subtype
    refine measure_iUnion_null fun ⟨ω_star, hcrit⟩ => ?_
    have hpiece : piece ω_star = ⋃ m : ℕ, { x₀ : Fin 3 → ℝ | ∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧
        (∀ t ≥ 0, HasDerivAt x (F (x t)) t) ∧
        (∀ t ≥ 0, dotProduct (x t) (W *ᵥ x t) < B.r₀ ^ 2) ∧
        x (m : ℝ) ∈ (hnull_per_crit ω_star hcrit).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose } := by
      dsimp only [piece]; split_ifs
      rfl
    rw [hpiece]
    have hspec := (hnull_per_crit ω_star hcrit).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    exact measure_iUnion_null fun m => hpull_null _ hspec.2.2.2.2.2.2.2.2.2.1 m
  exact measure_mono_null hcov (measure_union_null hzero_null hunion_null)

end KuramotoSync.ProductCubicSaddle


