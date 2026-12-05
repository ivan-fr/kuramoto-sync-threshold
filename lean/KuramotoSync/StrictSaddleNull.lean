import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Bases
import Mathlib.Tactic
import KuramotoSync.GlobalDynamics
import KuramotoSync.KuramotoODE

/-!
# Unconditional Zero-Volume Basin of Strict Saddles for the Kuramoto Flow

This module proves **unconditionally inside Lean 4.36.0** (without Panageas–Piliouras or
any Center-Stable Manifold assumption) that for every finite simple graph `G` on `n` vertices,
the set of initial conditions `θ₀ : Fin n → ℝ` whose trajectory under the actual Kuramoto
gradient flow `KuramotoODE.kuramotoFlow G` converges to ANY strict saddle (`IsStrictSaddle G`)
has Lebesgue measure zero (`MeasureTheory.volume = 0`).

Architecture:
1. **General Cone-Exclusion Theorem (`local_expanding_saddle_trapped_null`):**
   Given any `m : ℕ`, any real symmetric matrix `A : Matrix (Fin m) (Fin m) ℝ` having a
   strictly positive eigenvalue (equivalently `∃ v, 0 < v ⬝ᵥ (A *ᵥ v)`), any `x*`, any ball
   `ball x* ε`, and any vector field `F : (Fin m → ℝ) → (Fin m → ℝ)` whose nonlinear remainder
   `‖F(x₁) - F(x₂) - A *ᵥ (x₁ - x₂)‖ ≤ L * ‖x₁ - x₂‖` on `ball x* ε` has `L` sufficiently small
   relative to the smallest positive eigenvalue `γ` of `A`, ANY set `S ⊆ ball x* ε` of initial
   points admitting trajectories `α_x` remaining inside `ball x* ε` for all `t ≥ 0` satisfies
   `MeasureTheory.volume S = 0`.
   - Proved directly from Mathlib's Spectral Theorem (`Matrix.IsHermitian.eigenvectorUnitary`),
     our `GlobalDynamics.ode_cone_invariance_escape`, our `GlobalDynamics.cone_excluded_set_measure_zero`,
     and `KuramotoODE.lipschitzWith_volume_image_zero`!
   - Also directly reusable for Step 4 of the 3D product-cubic blow-up at all 14 critical directions.
2. **Global Strict-Saddle Null Basin (`strict_saddle_basin_measure_zero`):**
   Applying `local_expanding_saddle_trapped_null` with `A = -kuramotoHessianMat G θ*` and
   `KuramotoODE.kuramotoField_firstOrder_diff_bound` gives a null trapped ball `ball θ* (ε θ*)`
   around every strict saddle `θ*`. Covering `{ θ* | IsStrictSaddle G θ* }` by countably many
   such open balls via Lindelöf (`TopologicalSpace.isOpen_iUnion_countable`) and taking countable
   integer-time preimages via `KuramotoODE.kuramotoFlow_preimage_null` proves that the entire
   union of basins of all strict saddles has Lebesgue measure zero.
-/

namespace KuramotoSync.StrictSaddleNull

open MeasureTheory Metric Set Filter Matrix
open scoped NNReal Topology

/-! ### Part 1: Euclidean / Sup Norm Helpers & Linear-Map Null-Set Preservation -/

/-- Sum of squares upper-bounded by `m * ‖v‖²` (sup norm). -/
lemma sum_sq_le_card_mul_norm_sq {m : ℕ} (v : Fin m → ℝ) :
    ∑ i : Fin m, (v i) ^ 2 ≤ (m : ℝ) * ‖v‖ ^ 2 := by
  calc ∑ i : Fin m, (v i) ^ 2
      ≤ ∑ _i : Fin m, ‖v‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
        rw [← sq_abs (v i)]
        nlinarith [abs_nonneg (v i), norm_nonneg v]
    _ = (m : ℝ) * ‖v‖ ^ 2 := by simp

/-- Sup norm bounded by Euclidean norm: `‖v‖² ≤ ∑ i, (v i)²`. -/
lemma norm_sq_le_sum_sq {m : ℕ} (v : Fin m → ℝ) :
    ‖v‖ ^ 2 ≤ ∑ i : Fin m, (v i) ^ 2 := by
  have hle : ‖v‖ ≤ Real.sqrt (∑ i : Fin m, (v i) ^ 2) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => (v j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hnn : 0 ≤ ∑ i : Fin m, (v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have := mul_self_le_mul_self (norm_nonneg v) hle
  rwa [Real.mul_self_sqrt hnn, ← sq] at this

/-- Orthogonal matrix `Q` (`Qᵀ * Q = 1`) preserves the Euclidean sum of squares:
`∑ i, (Qᵀ *ᵥ v) i ^ 2 = ∑ i, (v i) ^ 2`. -/
lemma sum_sq_transpose_mulVec_of_unitary {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q * Qᵀ = 1) (v : Fin m → ℝ) :
    ∑ i : Fin m, (Qᵀ *ᵥ v) i ^ 2 = ∑ i : Fin m, (v i) ^ 2 := by
  have hdot : dotProduct (Qᵀ *ᵥ v) (Qᵀ *ᵥ v) = dotProduct v v := by
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hQ, one_mulVec]
  simpa [dotProduct, sq] using hdot

/-- Cauchy–Schwarz on a finset `I ⊆ Fin m`. -/
lemma abs_sum_mul_le_sqrt_mul_sqrt {m : ℕ} (I : Finset (Fin m)) (a b : Fin m → ℝ) :
    |∑ i ∈ I, a i * b i| ≤ Real.sqrt (∑ i ∈ I, (a i) ^ 2) * Real.sqrt (∑ i ∈ I, (b i) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I a b
  have hnn1 : 0 ≤ ∑ i ∈ I, (a i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn2 : 0 ≤ ∑ i ∈ I, (b i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hnn1]
  exact Real.sqrt_le_sqrt hcs

/-- Any invertible linear map `Fin m → ℝ` preserves Lebesgue null sets via
`KuramotoODE.lipschitzWith_volume_image_zero`. -/
lemma mulVec_volume_image_zero {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    {s : Set (Fin m → ℝ)} (hs : volume s = 0) :
    volume ((fun v => M *ᵥ v) '' s) = 0 := by
  let L : ℝ≥0 := Real.toNNReal (∑ i : Fin m, ∑ j : Fin m, |M i j| + 1)
  have hlip : LipschitzWith L (fun v => M *ᵥ v) := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [dist_eq_norm, dist_eq_norm, ← mulVec_sub]
    have hL : (L : ℝ) = ∑ i : Fin m, ∑ j : Fin m, |M i j| + 1 :=
      Real.coe_toNNReal _ (by positivity)
    rw [hL]
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    simp only [mulVec, dotProduct, Real.norm_eq_abs]
    calc |∑ j : Fin m, M i j * (u - v) j|
        ≤ ∑ j : Fin m, |M i j * (u - v) j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin m, |M i j| * |(u - v) j| := by simp_rw [abs_mul]
      _ ≤ ∑ j : Fin m, |M i j| * ‖u - v‖ := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - v) j
      _ = (∑ j : Fin m, |M i j|) * ‖u - v‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ i' : Fin m, ∑ j : Fin m, |M i' j| + 1) * ‖u - v‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hle : (∑ j : Fin m, |M i j|) ≤ ∑ i' : Fin m, ∑ j : Fin m, |M i' j| :=
            Finset.single_le_sum (f := fun i' => ∑ j : Fin m, |M i' j|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
          linarith
  exact KuramotoODE.lipschitzWith_volume_image_zero hlip hs

/-- Splitting `Fin m` into two complementary finsets `I_v` and `I_u` (`d_v + d_u = m`) gives a
volume-preserving bijection `(Fin m → ℝ) ≃ (Fin d_v → ℝ) × (Fin d_u → ℝ)` up to scaling, so any
cone-excluded subset in orthogonal coordinates has `volume = 0` in `Fin m → ℝ`. -/
lemma cone_excluded_partition_volume_zero {m : ℕ}
    (I_u I_v : Finset (Fin m))
    (hdisj : Disjoint I_v I_u) (hcov : I_v ∪ I_u = Finset.univ)
    (hIu_ne : I_u.Nonempty)
    (S : Set (Fin m → ℝ))
    (hcone : ∀ y₁ ∈ S, ∀ y₂ ∈ S,
      ∑ i ∈ I_u, (y₁ i - y₂ i) ^ 2 ≤ ∑ i ∈ I_v, (y₁ i - y₂ i) ^ 2) :
    volume S = 0 := by
  let d_v := I_v.card
  let d_u := I_u.card
  have hdu_pos : 1 ≤ d_u := Finset.one_le_card.mpr hIu_ne
  let ev : Fin d_v ≃ { i : Fin m // i ∈ I_v } := (Fintype.equivFinOfCardEq (Fintype.card_coe I_v)).symm
  let eu : Fin d_u ≃ { i : Fin m // i ∈ I_u } := (Fintype.equivFinOfCardEq (Fintype.card_coe I_u)).symm
  let scale : ℝ := (m : ℝ) + 1
  have hscale_pos : 0 < scale := by positivity
  let Φ : (Fin m → ℝ) → (Fin d_v → ℝ) × (Fin d_u → ℝ) :=
    fun y => (fun k => y (ev k).1, fun k => (y (eu k).1) / scale)
  -- `Φ '' S` satisfies the exact sup-norm cone exclusion of `GlobalDynamics.cone_excluded_set_measure_zero`!
  have hΦ_cone : ∀ p₁ ∈ Φ '' S, ∀ p₂ ∈ Φ '' S, ‖p₁.2 - p₂.2‖ ≤ ‖p₁.1 - p₂.1‖ := by
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
    have hc := hcone y₁ hy₁ y₂ hy₂
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro k
    simp only [Φ, Pi.sub_apply, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hscale_pos]
    have hsq_u : (y₁ (eu k).1 - y₂ (eu k).1) ^ 2 ≤ ∑ i ∈ I_u, (y₁ i - y₂ i) ^ 2 :=
      Finset.single_le_sum (f := fun i => (y₁ i - y₂ i) ^ 2)
        (fun _ _ => sq_nonneg _) (eu k).2
    have hsq_v : ∑ i ∈ I_v, (y₁ i - y₂ i) ^ 2 ≤ (d_v : ℝ) * ‖(Φ y₁).1 - (Φ y₂).1‖ ^ 2 := by
      have hrew : ∑ i ∈ I_v, (y₁ i - y₂ i) ^ 2 = ∑ j : Fin d_v, ((Φ y₁).1 j - (Φ y₂).1 j) ^ 2 := by
        rw [← Finset.sum_coe_sort I_v (fun i => (y₁ i - y₂ i) ^ 2)]
        exact (Equiv.sum_comp ev (fun i : { i : Fin m // i ∈ I_v } => (y₁ i.1 - y₂ i.1) ^ 2)).symm
      rw [hrew]
      simpa only [Pi.sub_apply] using sum_sq_le_card_mul_norm_sq ((Φ y₁).1 - (Φ y₂).1)
    have hdv_le : (d_v : ℝ) ≤ scale ^ 2 := by
      have h1 : d_v ≤ m := by
        calc d_v = I_v.card := rfl
          _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
          _ = m := Fintype.card_fin m
      have h1r : (d_v : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr h1
      nlinarith
    have hsq_le : (y₁ (eu k).1 - y₂ (eu k).1) ^ 2 ≤ (scale * ‖(Φ y₁).1 - (Φ y₂).1‖) ^ 2 := by
      rw [mul_pow]
      have hnn := sq_nonneg ‖(Φ y₁).1 - (Φ y₂).1‖
      have : (d_v : ℝ) * ‖(Φ y₁).1 - (Φ y₂).1‖ ^ 2 ≤ scale ^ 2 * ‖(Φ y₁).1 - (Φ y₂).1‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hdv_le hnn
      linarith
    have habs_le : |y₁ (eu k).1 - y₂ (eu k).1| ≤ scale * ‖(Φ y₁).1 - (Φ y₂).1‖ :=
      abs_le_of_sq_le_sq hsq_le (mul_nonneg (le_of_lt hscale_pos) (norm_nonneg _))
    rw [div_le_iff₀ hscale_pos]
    linarith
  have hvol_img : volume (Φ '' S) = 0 :=
    GlobalDynamics.cone_excluded_set_measure_zero hdu_pos (Φ '' S) hΦ_cone
  -- Now construct the explicit linear inverse `Ψ : (Fin d_v → ℝ) × (Fin d_u → ℝ) → (Fin m → ℝ)`
  -- and transport `volume = 0` back via `MeasureTheory.Measure.addHaar_image_eq_zero` / `lipschitzWith`!
  -- Actually, even simpler: define an explicit `LinearEquiv` `E_eq : (Fin m → ℝ) ≃ₗ[ℝ] (Fin d_v → ℝ) × (Fin d_u → ℝ)`
  -- whose forward map IS `Φ`, and use `LinearEquiv.toContinuousLinearEquiv` (which preserves addHaar null sets)!
  let Ψ : (Fin d_v → ℝ) × (Fin d_u → ℝ) → (Fin m → ℝ) := fun p i =>
    if hv : i ∈ I_v then p.1 (ev.symm ⟨i, hv⟩)
    else if hu : i ∈ I_u then scale * p.2 (eu.symm ⟨i, hu⟩)
    else 0
  have hΨΦ : ∀ y : Fin m → ℝ, Ψ (Φ y) = y := by
    intro y; ext i
    simp only [Ψ, Φ]
    by_cases hv : i ∈ I_v
    · simp [hv]
    · have hu : i ∈ I_u := by
        have hmem : i ∈ I_v ∪ I_u := by rw [hcov]; exact Finset.mem_univ i
        exact (Finset.mem_union.mp hmem).resolve_left hv
      simp only [hv, ↓reduceDIte, hu, Equiv.apply_symm_apply]
      field_simp [ne_of_gt hscale_pos]
  have hΦΨ : ∀ p : (Fin d_v → ℝ) × (Fin d_u → ℝ), Φ (Ψ p) = p := by
    intro p; ext k
    · simp only [Φ, Ψ]
      have hv : (ev k).1 ∈ I_v := (ev k).2
      simp [hv]
    · simp only [Φ, Ψ]
      have hu : (eu k).1 ∈ I_u := (eu k).2
      have hnv : (eu k).1 ∉ I_v := fun hv => Finset.disjoint_left.mp hdisj hv hu
      simp only [hnv, ↓reduceDIte, hu, Subtype.eta, Equiv.symm_apply_apply]
      field_simp [ne_of_gt hscale_pos]
  -- Package `Ψ` as a `ContinuousLinearEquiv` via `LinearEquiv.toContinuousLinearEquiv` so
  -- `MeasureTheory.Measure.addHaar_image_linearMap` (or `LipschitzWith`) transfers `volume = 0`!
  -- Even simpler: show `Ψ` maps `volume`-null sets on `(Fin d_v → ℝ) × (Fin d_u → ℝ)` to `volume`-null sets
  -- on `Fin m → ℝ` by precomposing with the `AddHaar` measure pushforward!
  let eLin : ((Fin d_v → ℝ) × (Fin d_u → ℝ)) ≃ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := Ψ
      map_add' := fun p q => by
        ext i; simp only [Ψ, Pi.add_apply, Prod.fst_add, Prod.snd_add]
        split_ifs <;> ring
      map_smul' := fun c p => by
        ext i; simp only [Ψ, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring
      invFun := Φ
      left_inv := hΦΨ
      right_inv := hΨΦ }
  let eCLE := eLin.toContinuousLinearEquiv
  have hS_eq : S = eCLE '' (Φ '' S) := by
    ext y; constructor
    · intro hy; exact ⟨Φ y, ⟨y, hy, rfl⟩, hΨΦ y⟩
    · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩; simpa [eCLE, eLin, hΨΦ] using hy'
  rw [hS_eq]
  let T := toMeasurable volume (Φ '' S)
  have hT_meas : MeasurableSet T := measurableSet_toMeasurable volume (Φ '' S)
  have hT_null : volume T = 0 := by rw [measure_toMeasurable]; exact hvol_img
  have hsub_T : eCLE '' (Φ '' S) ⊆ eCLE.symm ⁻¹' T := by
    rintro _ ⟨p, hp, rfl⟩
    simp only [mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
    exact subset_toMeasurable volume (Φ '' S) hp
  have : (Measure.map eCLE.symm (volume : Measure (Fin m → ℝ))).IsAddHaarMeasure :=
    eCLE.symm.isAddHaarMeasure_map volume
  have hvol_prod_haar : (volume : Measure ((Fin d_v → ℝ) × (Fin d_u → ℝ))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hvol_pre : volume (eCLE.symm ⁻¹' T) = 0 := by
    rw [← Measure.map_apply eCLE.symm.continuous.measurable hT_meas]
    exact Measure.absolutelyContinuous_isAddHaarMeasure (Measure.map eCLE.symm volume) volume hT_null
  exact measure_mono_null hsub_T hvol_pre

/-! ### Part 2: General Local Cone-Exclusion Theorem Around Any Expanding Saddle -/

/-- General local cone-exclusion theorem:
Let `A : Matrix (Fin m) (Fin m) ℝ` be symmetric (`A.IsSymm`) with a strictly positive quadratic
direction `∃ v, 0 < v ⬝ᵥ (A *ᵥ v)`. Then there exists `δ_lip > 0` such that for ANY `x_star`,
ANY `ε > 0`, ANY vector field `F : (Fin m → ℝ) → (Fin m → ℝ)` satisfying
`‖F(x₁) - F(x₂) - A *ᵥ (x₁ - x₂)‖ ≤ δ_lip * ‖x₁ - x₂‖` on `ball x_star ε`, and ANY subset
`S ⊆ ball x_star ε` whose points possess trajectories `α_x : ℝ → (Fin m → ℝ)` staying inside
`ball x_star ε` for all `t ≥ 0` with `α_x 0 = x` and `HasDerivAt α_x (F (α_x t)) t`,
we have `MeasureTheory.volume S = 0`. -/
theorem local_expanding_saddle_trapped_null {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA_symm : A.IsSymm)
    (hA_pos : ∃ v : Fin m → ℝ, 0 < dotProduct v (A *ᵥ v)) :
    ∃ δ_lip : ℝ, 0 < δ_lip ∧
      ∀ (x_star : Fin m → ℝ) (ε : ℝ) (_hε : 0 < ε)
        (F : (Fin m → ℝ) → (Fin m → ℝ))
        (_hrem : ∀ x₁ ∈ ball x_star ε, ∀ x₂ ∈ ball x_star ε,
          ‖F x₁ - F x₂ - A *ᵥ (x₁ - x₂)‖ ≤ δ_lip * ‖x₁ - x₂‖)
        (S : Set (Fin m → ℝ))
        (_hS_sub : S ⊆ ball x_star ε)
        (_hS_traj : ∀ x ∈ S, ∃ α : ℝ → (Fin m → ℝ), α 0 = x ∧
          (∀ t ≥ 0, α t ∈ ball x_star ε) ∧
          (∀ t ≥ 0, HasDerivAt α (F (α t)) t)),
        volume S = 0 := by
  have hA_herm : A.IsHermitian := hA_symm
  let lam : Fin m → ℝ := hA_herm.eigenvalues
  let Q : Matrix (Fin m) (Fin m) ℝ := (hA_herm.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  have hQ_unit : Q * Qᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hA_herm.eigenvectorUnitary
    simpa [Q, Matrix.star_eq_conjTranspose] using h
  have hQ_unit' : Qᵀ * Q = 1 := by
    have h := Unitary.coe_star_mul_self hA_herm.eigenvectorUnitary
    simpa [Q, Matrix.star_eq_conjTranspose] using h
  have hdiag : Qᵀ * A * Q = Matrix.diagonal lam := by
    have h := hA_herm.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Q, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using h
  have hQ_action : ∀ v : Fin m → ℝ, ∀ i : Fin m, (Qᵀ *ᵥ (A *ᵥ v)) i = lam i * (Qᵀ *ᵥ v) i := by
    intro v i
    have hmul : Qᵀ *ᵥ (A *ᵥ v) = (Matrix.diagonal lam) *ᵥ (Qᵀ *ᵥ v) := by
      calc Qᵀ *ᵥ (A *ᵥ v) = (Qᵀ * A) *ᵥ v := by rw [mulVec_mulVec]
        _ = (Qᵀ * A * 1) *ᵥ v := by rw [Matrix.mul_one]
        _ = (Qᵀ * A * (Q * Qᵀ)) *ᵥ v := by rw [hQ_unit]
        _ = ((Qᵀ * A * Q) * Qᵀ) *ᵥ v := by simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal lam * Qᵀ) *ᵥ v := by rw [hdiag]
        _ = Matrix.diagonal lam *ᵥ (Qᵀ *ᵥ v) := by rw [mulVec_mulVec]
    rw [hmul, Matrix.mulVec_diagonal]
  -- At least one eigenvalue `lam i` is strictly positive (from `hA_pos`)!
  let I_u : Finset (Fin m) := Finset.univ.filter (fun i => 0 < lam i)
  let I_v : Finset (Fin m) := Finset.univ.filter (fun i => lam i ≤ 0)
  have hIu_ne : I_u.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hle0 : ∀ i : Fin m, lam i ≤ 0 := fun i => by
      by_contra hgt
      push Not at hgt
      have hi : i ∈ I_u := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
      rw [hemp] at hi; exact Finset.notMem_empty i hi
    obtain ⟨v, hv⟩ := hA_pos
    have hquad : dotProduct v (A *ᵥ v) = ∑ i : Fin m, lam i * (Qᵀ *ᵥ v) i ^ 2 := by
      have h1 : dotProduct (Qᵀ *ᵥ v) (Qᵀ *ᵥ (A *ᵥ v)) = dotProduct v (A *ᵥ v) := by
        rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hQ_unit, one_mulVec]
      rw [← h1]
      unfold dotProduct
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hQ_action v i]; ring
    rw [hquad] at hv
    have hnonpos : ∑ i : Fin m, lam i * (Qᵀ *ᵥ v) i ^ 2 ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (hle0 i) (sq_nonneg _)
    linarith
  have hdisj : Disjoint I_v I_u := by
    rw [Finset.disjoint_left]; intro i hv hu
    have h1 := (Finset.mem_filter.mp hv).2
    have h2 := (Finset.mem_filter.mp hu).2
    linarith
  have hcov : I_v ∪ I_u = Finset.univ := by
    ext i; simp only [I_v, I_u, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    simp [le_or_gt]
  let γ : ℝ := I_u.inf' hIu_ne lam
  have hγ_pos : 0 < γ := (Finset.lt_inf'_iff hIu_ne).mpr fun i hi => (Finset.mem_filter.mp hi).2
  have hγ_le : ∀ i ∈ I_u, γ ≤ lam i := fun i hi => Finset.inf'_le lam hi
  -- Choose `δ_lip = γ / (8 * (m + 1))`!
  let δ_lip : ℝ := γ / (8 * ((m : ℝ) + 1))
  have hδ_pos : 0 < δ_lip := by positivity
  refine ⟨δ_lip, hδ_pos, ?_⟩
  intro x_star ε hε F hrem S hS_sub hS_traj
  -- Pass to orthogonal coordinates `S_y := (fun x => Qᵀ *ᵥ x) '' S`.
  let S_y : Set (Fin m → ℝ) := (fun x => Qᵀ *ᵥ x) '' S
  have hcone_y : ∀ y₁ ∈ S_y, ∀ y₂ ∈ S_y,
      ∑ i ∈ I_u, (y₁ i - y₂ i) ^ 2 ≤ ∑ i ∈ I_v, (y₁ i - y₂ i) ^ 2 := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    by_contra hgt
    push Not at hgt
    obtain ⟨α₁, hα₁0, hα₁_ball, hα₁_deriv⟩ := hS_traj x₁ hx₁
    obtain ⟨α₂, hα₂0, hα₂_ball, hα₂_deriv⟩ := hS_traj x₂ hx₂
    let Δ : ℝ → (Fin m → ℝ) := fun t => Qᵀ *ᵥ (α₁ t - α₂ t)
    let U : ℝ → ℝ := fun t => ∑ i ∈ I_u, (Δ t i) ^ 2
    let V : ℝ → ℝ := fun t => ∑ i ∈ I_v, (Δ t i) ^ 2
    have hΔ_deriv : ∀ t ≥ 0, ∀ i : Fin m,
        HasDerivAt (fun s => Δ s i) ((Qᵀ *ᵥ (F (α₁ t) - F (α₂ t))) i) t := by
      intro t ht i
      have hcoord : ∀ j : Fin m, HasDerivAt (fun s => (α₁ s - α₂ s) j) ((F (α₁ t) - F (α₂ t)) j) t := fun j =>
        ((hasDerivAt_pi.mp (hα₁_deriv t ht)) j).sub ((hasDerivAt_pi.mp (hα₂_deriv t ht)) j)
      have hsum : HasDerivAt (fun s => ∑ j : Fin m, Qᵀ i j * (α₁ s - α₂ s) j)
          (∑ j : Fin m, Qᵀ i j * (F (α₁ t) - F (α₂ t)) j) t :=
        HasDerivAt.fun_sum fun j _ => (hcoord j).const_mul (Qᵀ i j)
      simpa only [Δ, mulVec, dotProduct] using hsum
    have hU_deriv : ∀ t ≥ 0, HasDerivAt U (2 * ∑ i ∈ I_u, Δ t i * (Qᵀ *ᵥ (F (α₁ t) - F (α₂ t))) i) t := by
      intro t ht
      have hsum : HasDerivAt (fun s => ∑ i ∈ I_u, (Δ s i) ^ 2)
          (∑ i ∈ I_u, 2 * Δ t i * (Qᵀ *ᵥ (F (α₁ t) - F (α₂ t))) i) t := by
        refine HasDerivAt.fun_sum fun i _ => ?_
        have hsq := (hΔ_deriv t ht i).pow 2
        convert hsq using 1; ring
      convert hsum using 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have hV_deriv : ∀ t ≥ 0, HasDerivAt V (2 * ∑ i ∈ I_v, Δ t i * (Qᵀ *ᵥ (F (α₁ t) - F (α₂ t))) i) t := by
      intro t ht
      have hsum : HasDerivAt (fun s => ∑ i ∈ I_v, (Δ s i) ^ 2)
          (∑ i ∈ I_v, 2 * Δ t i * (Qᵀ *ᵥ (F (α₁ t) - F (α₂ t))) i) t := by
        refine HasDerivAt.fun_sum fun i _ => ?_
        have hsq := (hΔ_deriv t ht i).pow 2
        convert hsq using 1; ring
      convert hsum using 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have hstep : ∀ t ≥ 0, V t ≤ U t → γ * U t ≤ deriv U t ∧ deriv V t ≤ (γ / 2) * U t := by
      intro t ht hVU
      rw [(hU_deriv t ht).deriv, (hV_deriv t ht).deriv]
      let R : Fin m → ℝ := F (α₁ t) - F (α₂ t) - A *ᵥ (α₁ t - α₂ t)
      have hF_split : F (α₁ t) - F (α₂ t) = A *ᵥ (α₁ t - α₂ t) + R := by simp [R]
      have hQR_norm : ∑ i : Fin m, (Qᵀ *ᵥ R) i ^ 2 ≤ (m : ℝ) * (δ_lip * ‖α₁ t - α₂ t‖) ^ 2 := by
        rw [sum_sq_transpose_mulVec_of_unitary hQ_unit R]
        have h1 := sum_sq_le_card_mul_norm_sq R
        have h2 := hrem (α₁ t) (hα₁_ball t ht) (α₂ t) (hα₂_ball t ht)
        have hsq : ‖R‖ ^ 2 ≤ (δ_lip * ‖α₁ t - α₂ t‖) ^ 2 := by
          simpa only [sq] using mul_self_le_mul_self (norm_nonneg R) h2
        calc ∑ i : Fin m, (R i) ^ 2 ≤ (m : ℝ) * ‖R‖ ^ 2 := h1
          _ ≤ (m : ℝ) * (δ_lip * ‖α₁ t - α₂ t‖) ^ 2 := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg m)
      have hUV_sum : U t + V t = ∑ i : Fin m, (α₁ t - α₂ t) i ^ 2 := by
        have h1 : U t + V t = ∑ i : Fin m, (Δ t i) ^ 2 := by
          unfold U V
          rw [add_comm, ← Finset.sum_union hdisj, hcov]
        rw [h1, sum_sq_transpose_mulVec_of_unitary hQ_unit (α₁ t - α₂ t)]
      have hnorm_le_UV : ‖α₁ t - α₂ t‖ ^ 2 ≤ U t + V t := by
        rw [hUV_sum]; exact norm_sq_le_sum_sq (α₁ t - α₂ t)
      have hU_nn : 0 ≤ U t := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hV_nn : 0 ≤ V t := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hQR_le_U : ∑ i : Fin m, (Qᵀ *ᵥ R) i ^ 2 ≤ (2 * (m : ℝ) * δ_lip ^ 2) * U t := by
        have h1 : (δ_lip * ‖α₁ t - α₂ t‖) ^ 2 = δ_lip ^ 2 * ‖α₁ t - α₂ t‖ ^ 2 := mul_pow _ _ 2
        rw [h1] at hQR_norm
        have h2 : ‖α₁ t - α₂ t‖ ^ 2 ≤ 2 * U t := by linarith
        calc ∑ i : Fin m, (Qᵀ *ᵥ R) i ^ 2
            ≤ (m : ℝ) * (δ_lip ^ 2 * ‖α₁ t - α₂ t‖ ^ 2) := hQR_norm
          _ ≤ (m : ℝ) * (δ_lip ^ 2 * (2 * U t)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) (Nat.cast_nonneg m)
          _ = (2 * (m : ℝ) * δ_lip ^ 2) * U t := by ring
      have hsqrt_QR : Real.sqrt (∑ i : Fin m, (Qᵀ *ᵥ R) i ^ 2) ≤ (γ / 4) * Real.sqrt (U t) := by
        have hcoeff : 2 * (m : ℝ) * δ_lip ^ 2 ≤ (γ / 4) ^ 2 := by
          have hm1 : (m : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
          have hpos1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hsq : δ_lip ^ 2 = γ ^ 2 / (64 * ((m : ℝ) + 1) ^ 2) := by
            simp only [δ_lip]; field_simp [ne_of_gt hpos1]; ring
          rw [hsq]
          have hdiv : 2 * (m : ℝ) * (γ ^ 2 / (64 * ((m : ℝ) + 1) ^ 2)) ≤ 2 * ((m : ℝ) + 1) ^ 2 * (γ ^ 2 / (64 * ((m : ℝ) + 1) ^ 2)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          have hsimp : 2 * ((m : ℝ) + 1) ^ 2 * (γ ^ 2 / (64 * ((m : ℝ) + 1) ^ 2)) = γ ^ 2 / 32 := by
            field_simp [ne_of_gt hpos1]; ring
          nlinarith [sq_nonneg γ]
        have hle : ∑ i : Fin m, (Qᵀ *ᵥ R) i ^ 2 ≤ ((γ / 4) * Real.sqrt (U t)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hU_nn]
          exact le_trans hQR_le_U (mul_le_mul_of_nonneg_right hcoeff hU_nn)
        have := Real.sqrt_le_sqrt hle
        rwa [Real.sqrt_sq (mul_nonneg (by positivity) (Real.sqrt_nonneg _))] at this
      have hcs_u : |∑ i ∈ I_u, Δ t i * (Qᵀ *ᵥ R) i| ≤ (γ / 4) * U t := by
        have h1 := abs_sum_mul_le_sqrt_mul_sqrt I_u (Δ t) (Qᵀ *ᵥ R)
        have h2 : ∑ i ∈ I_u, (Qᵀ *ᵥ R) i ^ 2 ≤ ∑ i : Fin m, (Qᵀ *ᵥ R) i ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        have h3 : Real.sqrt (∑ i ∈ I_u, (Qᵀ *ᵥ R) i ^ 2) ≤ (γ / 4) * Real.sqrt (U t) :=
          le_trans (Real.sqrt_le_sqrt h2) hsqrt_QR
        calc |∑ i ∈ I_u, Δ t i * (Qᵀ *ᵥ R) i|
            ≤ Real.sqrt (U t) * Real.sqrt (∑ i ∈ I_u, (Qᵀ *ᵥ R) i ^ 2) := h1
          _ ≤ Real.sqrt (U t) * ((γ / 4) * Real.sqrt (U t)) :=
              mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
          _ = (γ / 4) * (Real.sqrt (U t) * Real.sqrt (U t)) := by ring
          _ = (γ / 4) * U t := by rw [Real.mul_self_sqrt hU_nn]
      have hcs_v : |∑ i ∈ I_v, Δ t i * (Qᵀ *ᵥ R) i| ≤ (γ / 4) * U t := by
        have h1 := abs_sum_mul_le_sqrt_mul_sqrt I_v (Δ t) (Qᵀ *ᵥ R)
        have h2 : ∑ i ∈ I_v, (Qᵀ *ᵥ R) i ^ 2 ≤ ∑ i : Fin m, (Qᵀ *ᵥ R) i ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        have h3 : Real.sqrt (∑ i ∈ I_v, (Qᵀ *ᵥ R) i ^ 2) ≤ (γ / 4) * Real.sqrt (U t) :=
          le_trans (Real.sqrt_le_sqrt h2) hsqrt_QR
        have h4 : Real.sqrt (V t) ≤ Real.sqrt (U t) := Real.sqrt_le_sqrt hVU
        calc |∑ i ∈ I_v, Δ t i * (Qᵀ *ᵥ R) i|
            ≤ Real.sqrt (V t) * Real.sqrt (∑ i ∈ I_v, (Qᵀ *ᵥ R) i ^ 2) := h1
          _ ≤ Real.sqrt (U t) * ((γ / 4) * Real.sqrt (U t)) :=
              mul_le_mul h4 h3 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = (γ / 4) * (Real.sqrt (U t) * Real.sqrt (U t)) := by ring
          _ = (γ / 4) * U t := by rw [Real.mul_self_sqrt hU_nn]
      have hlin_u : ∑ i ∈ I_u, Δ t i * (Qᵀ *ᵥ (F (α₁ t) - F (α₂ t))) i =
          (∑ i ∈ I_u, lam i * (Δ t i) ^ 2) + ∑ i ∈ I_u, Δ t i * (Qᵀ *ᵥ R) i := by
        rw [hF_split, mulVec_add, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.add_apply, hQ_action (α₁ t - α₂ t) i, Δ]; ring
      have hlin_v : ∑ i ∈ I_v, Δ t i * (Qᵀ *ᵥ (F (α₁ t) - F (α₂ t))) i =
          (∑ i ∈ I_v, lam i * (Δ t i) ^ 2) + ∑ i ∈ I_v, Δ t i * (Qᵀ *ᵥ R) i := by
        rw [hF_split, mulVec_add, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.add_apply, hQ_action (α₁ t - α₂ t) i, Δ]; ring
      constructor
      · rw [hlin_u]
        have hge : γ * U t ≤ ∑ i ∈ I_u, lam i * (Δ t i) ^ 2 := by
          unfold U; rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hγ_le i hi) (sq_nonneg _)
        have hab := neg_abs_le (∑ i ∈ I_u, Δ t i * (Qᵀ *ᵥ R) i)
        linarith [mul_nonneg (le_of_lt hγ_pos) hU_nn]
      · rw [hlin_v]
        have hle0 : ∑ i ∈ I_v, lam i * (Δ t i) ^ 2 ≤ 0 :=
          Finset.sum_nonpos fun i hi => mul_nonpos_of_nonpos_of_nonneg (Finset.mem_filter.mp hi).2 (sq_nonneg _)
        have hab := le_abs_self (∑ i ∈ I_v, Δ t i * (Qᵀ *ᵥ R) i)
        linarith
    have hV0_le_U0 : V 0 ≤ U 0 := by
      have hΔ0 : Δ 0 = Qᵀ *ᵥ x₁ - Qᵀ *ᵥ x₂ := by simp [Δ, hα₁0, hα₂0, mulVec_sub]
      have hU0 : U 0 = ∑ i ∈ I_u, ((Qᵀ *ᵥ x₁) i - (Qᵀ *ᵥ x₂) i) ^ 2 := by
        unfold U; refine Finset.sum_congr rfl fun i _ => by rw [hΔ0]; rfl
      have hV0 : V 0 = ∑ i ∈ I_v, ((Qᵀ *ᵥ x₁) i - (Qᵀ *ᵥ x₂) i) ^ 2 := by
        unfold V; refine Finset.sum_congr rfl fun i _ => by rw [hΔ0]; rfl
      linarith
    have hU0_pos : 0 < U 0 := by
      have hΔ0 : Δ 0 = Qᵀ *ᵥ x₁ - Qᵀ *ᵥ x₂ := by simp [Δ, hα₁0, hα₂0, mulVec_sub]
      have hU0 : U 0 = ∑ i ∈ I_u, ((Qᵀ *ᵥ x₁) i - (Qᵀ *ᵥ x₂) i) ^ 2 := by
        unfold U; refine Finset.sum_congr rfl fun i _ => by rw [hΔ0]; rfl
      have hV0_nn : 0 ≤ ∑ i ∈ I_v, ((Qᵀ *ᵥ x₁) i - (Qᵀ *ᵥ x₂) i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hesc := GlobalDynamics.ode_cone_invariance_escape hγ_pos
      (fun t ht => by rw [(hU_deriv t ht).deriv]; exact hU_deriv t ht)
      (fun t ht => by rw [(hV_deriv t ht).deriv]; exact hV_deriv t ht)
      hstep hV0_le_U0 hU0_pos
    -- Contradiction: `U t` is bounded by `4 * m * ε²` since `α₁ t, α₂ t ∈ ball x_star ε`!
    let B : ℝ := 4 * ((m : ℝ) + 1) * ε ^ 2
    have hB_pos : 0 < B := by positivity
    let T : ℝ := (Real.log (B / U 0) + 1) / γ
    let T' : ℝ := max 0 T
    have hT'_nn : 0 ≤ T' := le_max_left _ _
    have hU_lb := hesc T' hT'_nn
    have hU_ub : U T' ≤ B := by
      have h1 : U T' ≤ ∑ i : Fin m, (Δ T' i) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      rw [sum_sq_transpose_mulVec_of_unitary hQ_unit] at h1
      have h2 := sum_sq_le_card_mul_norm_sq (α₁ T' - α₂ T')
      have hd1 : dist (α₁ T') x_star < ε := hα₁_ball T' hT'_nn
      have hd2 : dist (α₂ T') x_star < ε := hα₂_ball T' hT'_nn
      have hdist : ‖α₁ T' - α₂ T'‖ ≤ 2 * ε := by
        rw [← dist_eq_norm]
        calc dist (α₁ T') (α₂ T') ≤ dist (α₁ T') x_star + dist x_star (α₂ T') := dist_triangle _ _ _
          _ = dist (α₁ T') x_star + dist (α₂ T') x_star := by rw [dist_comm x_star]
          _ ≤ 2 * ε := by linarith
      have hsq : ‖α₁ T' - α₂ T'‖ ^ 2 ≤ (2 * ε) ^ 2 := by
        simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) hdist
      have h3 : (m : ℝ) * ‖α₁ T' - α₂ T'‖ ^ 2 ≤ B := by
        have h4 : (m : ℝ) * (2 * ε) ^ 2 = 4 * (m : ℝ) * ε ^ 2 := by ring
        nlinarith [sq_nonneg ε, Nat.cast_nonneg (α := ℝ) m]
      linarith
    have hexp_gt : B < U 0 * Real.exp (γ * T') := by
      have hT_le : T ≤ T' := le_max_right _ _
      have hγT : Real.log (B / U 0) + 1 ≤ γ * T' := by
        have h1 : γ * T = Real.log (B / U 0) + 1 := by simp only [T]; field_simp [ne_of_gt hγ_pos]
        nlinarith
      have h1 : Real.exp (Real.log (B / U 0) + 1) ≤ Real.exp (γ * T') := Real.exp_le_exp.mpr hγT
      rw [Real.exp_add, Real.exp_log (div_pos hB_pos hU0_pos)] at h1
      have he1 : 1 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
      have hmul : U 0 * ((B / U 0) * Real.exp 1) ≤ U 0 * Real.exp (γ * T') :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt hU0_pos)
      have hsimp : U 0 * ((B / U 0) * Real.exp 1) = B * Real.exp 1 := by
        field_simp [ne_of_gt hU0_pos]
      nlinarith
    linarith
  have hSy_null : volume S_y = 0 :=
    cone_excluded_partition_volume_zero I_u I_v hdisj hcov hIu_ne S_y hcone_y
  have hS_eq : S = (fun y => Q *ᵥ y) '' S_y := by
    ext x; constructor
    · intro hx; refine ⟨Qᵀ *ᵥ x, ⟨x, hx, rfl⟩, ?_⟩
      dsimp only; rw [mulVec_mulVec, hQ_unit, one_mulVec]
    · rintro ⟨_, ⟨x', hx', rfl⟩, rfl⟩
      dsimp only; rw [mulVec_mulVec, hQ_unit, one_mulVec]; exact hx'
  rw [hS_eq]
  exact mulVec_volume_image_zero Q hSy_null

/-! ### Part 3: Unconditional Zero-Volume Basin of ALL Strict Saddles for `kuramotoFlow G` -/

/-- Unconditional theorem (ZERO Center-Stable Manifold or Panageas–Piliouras assumption):
for every finite simple graph `G` on `n` vertices, the union of the basins of attraction of ALL
strict saddles (`GlobalDynamics.IsStrictSaddle G`) under the actual Kuramoto gradient flow
`KuramotoODE.kuramotoFlow G` has Lebesgue measure zero. -/
theorem strict_saddle_basin_measure_zero {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    volume { θ₀ : Fin n → ℝ | ∃ θ_lim : Fin n → ℝ,
      GlobalDynamics.IsStrictSaddle G θ_lim ∧
      Tendsto (fun t => KuramotoODE.kuramotoFlow G t θ₀) atTop (nhds θ_lim) } = 0 := by
  -- 1. Around every strict saddle `θ*`, obtain an open ball `ball θ* (r θ*)` whose trapped set is null!
  have hex_ball : ∀ θ_star : { θ : Fin n → ℝ // GlobalDynamics.IsStrictSaddle G θ },
      ∃ r : ℝ, 0 < r ∧
        volume { θ₀ ∈ ball θ_star.1 r | ∀ t ≥ 0, KuramotoODE.kuramotoFlow G t θ₀ ∈ ball θ_star.1 r } = 0 := by
    rintro ⟨θ_star, _, v, hv_neg⟩
    let A : Matrix (Fin n) (Fin n) ℝ := -(KuramotoODE.kuramotoHessianMat G θ_star)
    have hA_symm : A.IsSymm := (KuramotoODE.kuramotoHessianMat_isSymm G θ_star).neg
    have hA_pos : ∃ w : Fin n → ℝ, 0 < dotProduct w (A *ᵥ w) := by
      refine ⟨v, ?_⟩
      simp only [A, Matrix.neg_mulVec, dotProduct_neg, KuramotoODE.kuramotoHessianMat_quad]
      linarith
    obtain ⟨δ_lip, hδ_pos, hnull⟩ := local_expanding_saddle_trapped_null hA_symm hA_pos
    let r : ℝ := δ_lip / (4 * ((n : ℝ) + 1))
    have hr_pos : 0 < r := by positivity
    refine ⟨r, hr_pos, ?_⟩
    apply hnull θ_star r hr_pos (KuramotoODE.kuramotoField G)
    · intro x₁ hx₁ x₂ hx₂
      have hbound := KuramotoODE.kuramotoField_firstOrder_diff_bound G θ_star x₁ x₂
      have hA_sub : KuramotoODE.kuramotoField G x₁ - KuramotoODE.kuramotoField G x₂ - A *ᵥ (x₁ - x₂) =
          KuramotoODE.kuramotoField G x₁ - KuramotoODE.kuramotoField G x₂ +
            KuramotoODE.kuramotoHessianMat G θ_star *ᵥ (x₁ - x₂) := by
        simp [A, Matrix.neg_mulVec, sub_neg_eq_add]
      rw [hA_sub]
      have h1 : ‖x₁ - θ_star‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx₁
      have h2 : ‖x₂ - θ_star‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx₂
      have hmax : max ‖x₁ - θ_star‖ ‖x₂ - θ_star‖ ≤ r := max_le (le_of_lt h1) (le_of_lt h2)
      have hcoeff : (4 * n : ℝ) * r ≤ δ_lip := by
        simp only [r]
        have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hle1 : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
        have hdiv : (4 * n : ℝ) * (δ_lip / (4 * ((n : ℝ) + 1))) ≤
            (4 * ((n : ℝ) + 1)) * (δ_lip / (4 * ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have hsimp : (4 * ((n : ℝ) + 1)) * (δ_lip / (4 * ((n : ℝ) + 1))) = δ_lip := by
          field_simp [ne_of_gt hpos1]
        linarith
      calc ‖KuramotoODE.kuramotoField G x₁ - KuramotoODE.kuramotoField G x₂ +
              KuramotoODE.kuramotoHessianMat G θ_star *ᵥ (x₁ - x₂)‖
          ≤ (4 * n : ℝ) * max ‖x₁ - θ_star‖ ‖x₂ - θ_star‖ * ‖x₁ - x₂‖ := hbound
        _ ≤ (4 * n : ℝ) * r * ‖x₁ - x₂‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax (by positivity)) (norm_nonneg _)
        _ ≤ δ_lip * ‖x₁ - x₂‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
    · exact fun _ hx => hx.1
    · intro x hx
      refine ⟨fun t => KuramotoODE.kuramotoFlow G t x, KuramotoODE.kuramotoFlow_zero G x, hx.2,
        fun t _ => KuramotoODE.kuramotoFlow_hasDerivAt G x t⟩
  choose rad hrad using hex_ball
  -- 2. By Lindelöf (second-countability of `Fin n → ℝ`), countably many of these open balls cover
  --    ALL strict saddles!
  let Saddles := { θ : Fin n → ℝ // GlobalDynamics.IsStrictSaddle G θ }
  obtain ⟨I_cnt, hI_cnt, hI_cov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun s : Saddles => ball s.1 (rad s)) (fun _ => isOpen_ball)
  -- 3. Any initial condition converging to a strict saddle enters some `ball s.1 (rad s)` (`s ∈ I_cnt`)
  --    at some integer time `m : ℕ` and stays in it forever!
  let Trapped (s : Saddles) : Set (Fin n → ℝ) :=
    { θ₀ ∈ ball s.1 (rad s) | ∀ t ≥ 0, KuramotoODE.kuramotoFlow G t θ₀ ∈ ball s.1 (rad s) }
  have hsub : { θ₀ : Fin n → ℝ | ∃ θ_lim : Fin n → ℝ,
      GlobalDynamics.IsStrictSaddle G θ_lim ∧
      Tendsto (fun t => KuramotoODE.kuramotoFlow G t θ₀) atTop (nhds θ_lim) } ⊆
      ⋃ (s : I_cnt), ⋃ (m : ℕ), (KuramotoODE.kuramotoFlow G (m : ℝ)) ⁻¹' (Trapped s.1) := by
    rintro θ₀ ⟨θ_lim, hsad, htend⟩
    have hmem_u : θ_lim ∈ ⋃ s : Saddles, ball s.1 (rad s) :=
      Set.mem_iUnion.mpr ⟨⟨θ_lim, hsad⟩, Metric.mem_ball_self (hrad ⟨θ_lim, hsad⟩).1⟩
    rw [← hI_cov] at hmem_u
    obtain ⟨s, hs_cnt, hθ_in⟩ := Set.mem_iUnion₂.mp hmem_u
    have hev : ∀ᶠ t in atTop, KuramotoODE.kuramotoFlow G t θ₀ ∈ ball s.1 (rad s) :=
      htend.eventually (isOpen_ball.mem_nhds hθ_in)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨T, hT⟩ := hev
    let m : ℕ := Nat.ceil (max 0 T)
    have hm_ge : T ≤ (m : ℝ) := le_trans (le_max_right 0 T) (Nat.le_ceil _)
    refine Set.mem_iUnion.mpr ⟨⟨s, hs_cnt⟩, Set.mem_iUnion.mpr ⟨m, ?_⟩⟩
    refine ⟨hT (m : ℝ) hm_ge, fun t ht => ?_⟩
    rw [← KuramotoODE.kuramotoFlow_add]
    exact hT (t + (m : ℝ)) (by linarith)
  have : Countable I_cnt := hI_cnt.to_subtype
  have hnull_union : volume (⋃ (s : I_cnt), ⋃ (m : ℕ), (KuramotoODE.kuramotoFlow G (m : ℝ)) ⁻¹' (Trapped s.1)) = 0 := by
    refine measure_iUnion_null fun s => measure_iUnion_null fun m => ?_
    exact KuramotoODE.kuramotoFlow_preimage_null G (m : ℝ) (hrad s.1).2
  exact measure_mono_null hsub hnull_union

end KuramotoSync.StrictSaddleNull
