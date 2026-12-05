import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic
import KuramotoSync.GlobalDynamics

/-!
# Global Kuramoto Gradient Flow ODE & Lipschitz Null-Set Preservation

This module defines the actual homogeneous Kuramoto negative gradient vector field
`kuramotoField G θ a = -∑_{b ~ a} sin(θ_a - θ_b)` on `Fin n → ℝ` and constructs its
unique global flow `kuramotoFlow G : ℝ → (Fin n → ℝ) → (Fin n → ℝ)` directly from
Mathlib's Picard–Lindelöf (`IsPicardLindelof`) and Grönwall (`ODE_solution_unique`) theorems.

Main results (all unconditionally kernel-checked, standard axioms only):
1. `kuramotoField_norm_le`, `kuramotoField_lipschitz`: global uniform bound `n` and global
   Lipschitz constant `2 n` for `kuramotoField G`.
2. `kuramotoFlow_zero`, `kuramotoFlow_hasDerivAt`, `kuramotoFlow_unique`, `kuramotoFlow_add`:
   global existence, uniqueness, and exact 1-parameter group law `Φ_{t+s} = Φ_t ∘ Φ_s`.
3. `kuramotoFlow_lipschitz`: global Lipschitz continuity of `kuramotoFlow G t` with constant
   `exp(2 n |t|)`.
4. `lipschitzOnWith_addHaar_image_zero` and `lipschitzWith_volume_image_zero`: Vitali-covering
   proof that every locally Lipschitz map on a finite-dimensional normed real vector space
   preserves Lebesgue null sets (without requiring measurability of `s` or differentiability of `f`).
5. `kuramotoFlow_preimage_null`: for every `t : ℝ`, `volume s = 0 → volume ((kuramotoFlow G t) ⁻¹' s) = 0`.
6. `kuramotoHessianMat` & `kuramotoField_firstOrder_diff_bound`: exact symmetric Hessian matrix
   and quantitative quadratic remainder bound
   `‖F(θ₁) - F(θ₂) + H(θ*)(θ₁ - θ₂)‖ ≤ 4 n * max ‖θ₁ - θ*‖ ‖θ₂ - θ*‖ * ‖θ₁ - θ₂‖`,
   used directly in `StrictSaddleNull.lean`.
-/

namespace KuramotoSync.KuramotoODE

open MeasureTheory Metric Set Filter Matrix
open scoped NNReal Topology

/-! ### Part 1: Kuramoto Gradient Vector Field & Global Lipschitz / Bound Properties -/

/-- Homogeneous Kuramoto negative gradient vector field `F(θ)_a = -∑_{b ~ a} sin(θ_a - θ_b)`. -/
noncomputable def kuramotoField {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (θ : Fin n → ℝ) : Fin n → ℝ :=
  fun a => -(∑ b : Fin n, if G.Adj a b then Real.sin (θ a - θ b) else 0)

/-- Zeroes of `kuramotoField G` are precisely `GlobalDynamics.IsEquilibrium G`. -/
lemma kuramotoField_eq_zero_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (θ : Fin n → ℝ) :
    kuramotoField G θ = 0 ↔ GlobalDynamics.IsEquilibrium G θ := by
  constructor
  · intro h a
    have ha := congr_fun h a
    simp only [kuramotoField, Pi.zero_apply, neg_eq_zero] at ha
    exact ha
  · intro h
    ext a
    simp only [kuramotoField, Pi.zero_apply, neg_eq_zero]
    exact h a

/-- Uniform sup-norm bound: `‖kuramotoField G θ‖ ≤ n`. -/
lemma kuramotoField_norm_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (θ : Fin n → ℝ) :
    ‖kuramotoField G θ‖ ≤ (n : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)]
  intro a
  simp only [kuramotoField, norm_neg, Real.norm_eq_abs]
  calc |∑ b : Fin n, if G.Adj a b then Real.sin (θ a - θ b) else 0|
      ≤ ∑ b : Fin n, |if G.Adj a b then Real.sin (θ a - θ b) else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun b _ => ?_
        split_ifs
        · exact Real.abs_sin_le_one _
        · norm_num
    _ = (n : ℝ) := by simp

/-- Coordinate-wise difference bound for `kuramotoField G`:
`|F(θ₁)_a - F(θ₂)_a| ≤ 2 n ‖θ₁ - θ₂‖`. -/
lemma kuramotoField_sub_norm_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (θ₁ θ₂ : Fin n → ℝ) :
    ‖kuramotoField G θ₁ - kuramotoField G θ₂‖ ≤ (2 * n : ℝ) * ‖θ₁ - θ₂‖ := by
  have hnn : 0 ≤ (2 * n : ℝ) * ‖θ₁ - θ₂‖ := by positivity
  rw [pi_norm_le_iff_of_nonneg hnn]
  intro a
  have hsub : (kuramotoField G θ₁ - kuramotoField G θ₂) a =
      -(∑ b : Fin n, if G.Adj a b then (Real.sin (θ₁ a - θ₁ b) - Real.sin (θ₂ a - θ₂ b)) else 0) := by
    simp only [Pi.sub_apply, kuramotoField]
    rw [← neg_sub', ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun b _ => ?_; split_ifs <;> ring
  rw [hsub, norm_neg, Real.norm_eq_abs]
  calc |∑ b : Fin n, if G.Adj a b then (Real.sin (θ₁ a - θ₁ b) - Real.sin (θ₂ a - θ₂ b)) else 0|
      ≤ ∑ b : Fin n, |if G.Adj a b then (Real.sin (θ₁ a - θ₁ b) - Real.sin (θ₂ a - θ₂ b)) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : Fin n, 2 * ‖θ₁ - θ₂‖ := by
        refine Finset.sum_le_sum fun b _ => ?_
        split_ifs
        · have hlip : |Real.sin (θ₁ a - θ₁ b) - Real.sin (θ₂ a - θ₂ b)| ≤
              |(θ₁ a - θ₁ b) - (θ₂ a - θ₂ b)| := by
            have h := Real.lipschitzWith_sin.dist_le_mul (θ₁ a - θ₁ b) (θ₂ a - θ₂ b)
            rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h
            exact h
          have ha : |θ₁ a - θ₂ a| ≤ ‖θ₁ - θ₂‖ := by
            simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (θ₁ - θ₂) a
          have hb : |θ₁ b - θ₂ b| ≤ ‖θ₁ - θ₂‖ := by
            simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (θ₁ - θ₂) b
          have htri : |(θ₁ a - θ₁ b) - (θ₂ a - θ₂ b)| ≤ |θ₁ a - θ₂ a| + |θ₁ b - θ₂ b| := by
            calc |(θ₁ a - θ₁ b) - (θ₂ a - θ₂ b)| = |(θ₁ a - θ₂ a) - (θ₁ b - θ₂ b)| := by ring_nf
              _ ≤ |θ₁ a - θ₂ a| + |θ₁ b - θ₂ b| := abs_sub _ _
          linarith
        · positivity
    _ = (2 * n : ℝ) * ‖θ₁ - θ₂‖ := by simp; ring

/-- Global Lipschitz continuity of `kuramotoField G` with constant `2 * n`. -/
lemma kuramotoField_lipschitz {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    LipschitzWith ((2 * n : ℕ) : ℝ≥0) (kuramotoField G) := by
  refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have h := kuramotoField_sub_norm_le G θ₁ θ₂
  simpa [Nat.cast_mul, Nat.cast_ofNat] using h

/-! ### Part 2: Global Kuramoto Gradient Flow via Picard–Lindelöf & Uniqueness -/

/-- For any horizon `T > 0` and initial condition `θ₀`, Picard–Lindelöf yields an integral curve
of `kuramotoField G` on `[-T, T]`. -/
lemma kuramoto_exists_on_Icc {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (θ₀ : Fin n → ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ α : ℝ → (Fin n → ℝ), α 0 = θ₀ ∧
      ∀ t ∈ Icc (-T) T, HasDerivWithinAt α (kuramotoField G (α t)) (Icc (-T) T) t := by
  let t₀ : Icc (-T) T := ⟨0, ⟨by linarith, le_of_lt hT⟩⟩
  let L : ℝ≥0 := (n : ℝ≥0)
  let K : ℝ≥0 := ((2 * n : ℕ) : ℝ≥0)
  let a : ℝ≥0 := L * Real.toNNReal T
  have hpl : IsPicardLindelof (fun (_ : ℝ) => kuramotoField G) t₀ θ₀ a 0 L K :=
    { lipschitzOnWith := fun _ _ => (kuramotoField_lipschitz G).lipschitzOnWith
      continuousOn := fun _ _ => continuousOn_const
      norm_le := fun _ _ x _ => by simpa [L] using kuramotoField_norm_le G x
      mul_max_le := by
        simp only [a, L, t₀, sub_zero, zero_sub, neg_neg, max_self,
          NNReal.coe_zero, NNReal.coe_mul, Real.coe_toNNReal T (le_of_lt hT)]
        linarith }
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- Existence of a unique global solution on all of `ℝ` for every initial condition `θ₀`. -/
theorem kuramoto_exists_global_solution {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (θ₀ : Fin n → ℝ) :
    ∃ α : ℝ → (Fin n → ℝ), α 0 = θ₀ ∧
      ∀ t : ℝ, HasDerivAt α (kuramotoField G (α t)) t := by
  choose sol hsol using fun (k : ℕ) => kuramoto_exists_on_Icc G θ₀ (T := (k + 1 : ℝ)) (by positivity)
  have hagree : ∀ (j k : ℕ), j ≤ k → ∀ t ∈ Icc (-(j + 1 : ℝ)) (j + 1 : ℝ), sol j t = sol k t := by
    intro j k hjk t ht
    have hj_sub : Icc (-(j + 1 : ℝ)) (j + 1 : ℝ) ⊆ Icc (-(k + 1 : ℝ)) (k + 1 : ℝ) := by
      intro s hs
      have hjk_r : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h0 : (0 : ℝ) ∈ Ioo (-(j + 1 : ℝ)) (j + 1 : ℝ) :=
      ⟨by have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith, by positivity⟩
    have huniq := ODE_solution_unique_of_mem_Icc
      (v := fun _ => kuramotoField G) (s := fun _ => univ)
      (K := ((2 * n : ℕ) : ℝ≥0))
      (fun _ _ => (kuramotoField_lipschitz G).lipschitzOnWith)
      h0
      (HasDerivWithinAt.continuousOn (hsol j).2)
      (fun s hs => ((hsol j).2 s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      (fun _ _ => trivial)
      ((HasDerivWithinAt.continuousOn (hsol k).2).mono hj_sub)
      (fun s hs => ((hsol k).2 s (hj_sub (Ioo_subset_Icc_self hs))).hasDerivAt
        (Icc_mem_nhds (by have hjk_r : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk; linarith [hs.1])
          (by have hjk_r : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk; linarith [hs.2])))
      (fun _ _ => trivial)
      ((hsol j).1.trans (hsol k).1.symm)
    exact huniq ht
  let α : ℝ → (Fin n → ℝ) := fun t => sol (Nat.ceil |t|) t
  have hα_eq : ∀ (k : ℕ) (t : ℝ), |t| ≤ (k : ℝ) + 1 → α t = sol k t := by
    intro k t ht
    let m := Nat.ceil |t|
    have hm_le : |t| ≤ (m : ℝ) + 1 := by
      have : |t| ≤ (m : ℝ) := Nat.le_ceil |t|
      linarith
    rcases le_total m k with hmk | hkm
    · exact hagree m k hmk t ⟨by linarith [(abs_le.mp hm_le).1], (abs_le.mp hm_le).2⟩
    · exact (hagree k m hkm t ⟨by linarith [(abs_le.mp ht).1], (abs_le.mp ht).2⟩).symm
  refine ⟨α, ?_, fun t => ?_⟩
  · simp [α, (hsol 0).1]
  · let k := Nat.ceil |t| + 1
    have ht_lt : |t| < (k : ℝ) + 1 := by
      have : |t| ≤ (Nat.ceil |t| : ℝ) := Nat.le_ceil |t|
      simp only [k, Nat.cast_add, Nat.cast_one]; linarith
    have ht_ioo : t ∈ Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1) := abs_lt.mp ht_lt
    have hdk : HasDerivAt (sol k) (kuramotoField G (sol k t)) t :=
      ((hsol k).2 t (Ioo_subset_Icc_self ht_ioo)).hasDerivAt (Icc_mem_nhds ht_ioo.1 ht_ioo.2)
    have hev : α =ᶠ[𝓝 t] sol k := by
      rw [Filter.eventuallyEq_iff_exists_mem]
      refine ⟨Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1), Ioo_mem_nhds ht_ioo.1 ht_ioo.2, fun s hs => ?_⟩
      exact hα_eq k s (le_of_lt (abs_lt.mpr hs))
    have heq_t : α t = sol k t := hα_eq k t (le_of_lt ht_lt)
    rw [heq_t]
    exact hdk.congr_of_eventuallyEq hev

/-- The unique global homogeneous Kuramoto gradient flow `Φ_t(θ₀)` on `Fin n → ℝ`. -/
noncomputable def kuramotoFlow {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : ℝ) (θ₀ : Fin n → ℝ) : Fin n → ℝ :=
  (kuramoto_exists_global_solution G θ₀).choose t

lemma kuramotoFlow_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (θ₀ : Fin n → ℝ) :
    kuramotoFlow G 0 θ₀ = θ₀ :=
  (kuramoto_exists_global_solution G θ₀).choose_spec.1

lemma kuramotoFlow_hasDerivAt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (θ₀ : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s => kuramotoFlow G s θ₀) (kuramotoField G (kuramotoFlow G t θ₀)) t :=
  (kuramoto_exists_global_solution G θ₀).choose_spec.2 t

/-- Global uniqueness: any global solution of `θ'(t) = kuramotoField G (θ t)` equals `kuramotoFlow G`. -/
theorem kuramotoFlow_unique {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {α : ℝ → (Fin n → ℝ)} {t₀ : ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt α (kuramotoField G (α t)) t) :
    ∀ t : ℝ, α t = kuramotoFlow G (t - t₀) (α t₀) := by
  let β : ℝ → (Fin n → ℝ) := fun s => α (s + t₀)
  have hβ_deriv : ∀ s : ℝ, HasDerivAt β (kuramotoField G (β s)) s := fun s => by
    have h1 := (hderiv (s + t₀)).scomp s ((hasDerivAt_id s).add_const t₀)
    rw [one_smul] at h1
    exact h1
  have hEq : β = fun s => kuramotoFlow G s (α t₀) :=
    ODE_solution_unique_univ
      (v := fun _ => kuramotoField G) (s := fun _ => univ)
      (K := ((2 * n : ℕ) : ℝ≥0)) (t₀ := 0)
      (fun _ => (kuramotoField_lipschitz G).lipschitzOnWith)
      (fun s => ⟨hβ_deriv s, trivial⟩)
      (fun s => ⟨kuramotoFlow_hasDerivAt G (α t₀) s, trivial⟩)
      (by simp [β, kuramotoFlow_zero])
  intro t
  have := congr_fun hEq (t - t₀)
  simpa [β, sub_add_cancel] using this

/-- Exact 1-parameter flow group law: `Φ_{t + s}(θ₀) = Φ_t(Φ_s(θ₀))`. -/
theorem kuramotoFlow_add {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t s : ℝ) (θ₀ : Fin n → ℝ) :
    kuramotoFlow G (t + s) θ₀ = kuramotoFlow G t (kuramotoFlow G s θ₀) := by
  have h := kuramotoFlow_unique G (α := fun u => kuramotoFlow G u θ₀) (t₀ := s)
    (kuramotoFlow_hasDerivAt G θ₀) (t + s)
  simpa [add_sub_cancel_right] using h

/-- Exact inverse property: `Φ_{-t}(Φ_t(θ₀)) = θ₀`. -/
lemma kuramotoFlow_neg_comp {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : ℝ) (θ₀ : Fin n → ℝ) :
    kuramotoFlow G (-t) (kuramotoFlow G t θ₀) = θ₀ := by
  rw [← kuramotoFlow_add, neg_add_cancel, kuramotoFlow_zero]

/-- Grönwall Lipschitz bound for the global Kuramoto flow:
`‖Φ_t(θ₁) - Φ_t(θ₂)‖ ≤ exp(2 n |t|) ‖θ₁ - θ₂‖`. -/
theorem kuramotoFlow_dist_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : ℝ) (θ₁ θ₂ : Fin n → ℝ) :
    dist (kuramotoFlow G t θ₁) (kuramotoFlow G t θ₂) ≤
      Real.exp ((2 * n : ℝ) * |t|) * dist θ₁ θ₂ := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have h := dist_le_of_trajectories_ODE
      (v := fun _ => kuramotoField G) (K := ((2 * n : ℕ) : ℝ≥0)) (a := 0) (b := t) (δ := dist θ₁ θ₂)
      (fun _ => kuramotoField_lipschitz G)
      (HasDerivAt.continuousOn fun s _ => kuramotoFlow_hasDerivAt G θ₁ s)
      (fun s _ => (kuramotoFlow_hasDerivAt G θ₁ s).hasDerivWithinAt)
      (HasDerivAt.continuousOn fun s _ => kuramotoFlow_hasDerivAt G θ₂ s)
      (fun s _ => (kuramotoFlow_hasDerivAt G θ₂ s).hasDerivWithinAt)
      (by simp [kuramotoFlow_zero])
      t ⟨ht, le_rfl⟩
    have hK : (((2 * n : ℕ) : ℝ≥0) : ℝ) = (2 * n : ℝ) := by norm_cast
    rw [sub_zero, hK] at h
    linarith
  · rw [abs_of_neg ht]
    let f1 : ℝ → (Fin n → ℝ) := fun s => kuramotoFlow G (-s) θ₁
    let f2 : ℝ → (Fin n → ℝ) := fun s => kuramotoFlow G (-s) θ₂
    have hf1 : ∀ s, HasDerivAt f1 (-(kuramotoField G (f1 s))) s := fun s => by
      have h := (kuramotoFlow_hasDerivAt G θ₁ (-s)).scomp s (hasDerivAt_neg s)
      rw [neg_one_smul] at h
      exact h
    have hf2 : ∀ s, HasDerivAt f2 (-(kuramotoField G (f2 s))) s := fun s => by
      have h := (kuramotoFlow_hasDerivAt G θ₂ (-s)).scomp s (hasDerivAt_neg s)
      rw [neg_one_smul] at h
      exact h
    have hlip_neg : LipschitzWith ((2 * n : ℕ) : ℝ≥0) (fun x => -(kuramotoField G x)) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        simpa [dist_neg_neg] using (kuramotoField_lipschitz G).dist_le_mul x y
    have h := dist_le_of_trajectories_ODE
      (v := fun _ x => -(kuramotoField G x)) (K := ((2 * n : ℕ) : ℝ≥0)) (a := 0) (b := -t) (δ := dist θ₁ θ₂)
      (fun _ => hlip_neg)
      (HasDerivAt.continuousOn fun s _ => hf1 s)
      (fun s _ => (hf1 s).hasDerivWithinAt)
      (HasDerivAt.continuousOn fun s _ => hf2 s)
      (fun s _ => (hf2 s).hasDerivWithinAt)
      (by simp [f1, f2, kuramotoFlow_zero])
      (-t) ⟨by linarith, le_rfl⟩
    have hK : (((2 * n : ℕ) : ℝ≥0) : ℝ) = (2 * n : ℝ) := by norm_cast
    simp only [f1, f2, neg_neg, sub_zero, hK] at h
    linarith

lemma kuramotoFlow_lipschitz {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℝ) :
    LipschitzWith (Real.toNNReal (Real.exp ((2 * n : ℝ) * |t|))) (kuramotoFlow G t) := by
  refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ => ?_
  rw [Real.coe_toNNReal _ (le_of_lt (Real.exp_pos _))]
  exact kuramotoFlow_dist_le G t θ₁ θ₂

/-! ### Part 3: Locally Lipschitz Maps Preserve Lebesgue Null Sets (Vitali Covering) -/

/-- Any map `f : E → E` that is Lipschitz on a Lebesgue-null subset `s` (not necessarily measurable,
and without requiring `f` to be Lipschitz outside `s` or differentiable) maps `s` to a
Lebesgue-null set. Proved directly via Mathlib's Vitali closed-ball covering theorem and
`addHaar_closedBall`. -/
theorem lipschitzOnWith_addHaar_image_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {K : ℝ≥0} {f : E → E} {s : Set E}
    (hf : LipschitzOnWith K f s) (hs : μ s = 0) :
    μ (f '' s) = 0 := by
  by_cases hE : Subsingleton E
  · rcases eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    · exfalso
      have hs_univ : s = univ := eq_univ_of_forall fun y => by
        rw [Subsingleton.elim y x]; exact hx
      rw [hs_univ] at hs
      exact (isOpen_univ.measure_pos μ ⟨x, trivial⟩).ne' hs
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE
    let d : ℕ := Module.finrank ℝ E
    let M : ℝ := 5 * ((K : ℝ) + 1)
    have hM_pos : 0 < M := by positivity
    let C : ENNReal := ENNReal.ofReal (M ^ d)
    have hC_ne_top : C ≠ ⊤ := ENNReal.ofReal_ne_top
    have hC_pos : 0 < C := ENNReal.ofReal_pos.mpr (pow_pos hM_pos d)
    -- Show `μ (f '' s) ≤ C * ε` for every `ε > 0`!
    have hle : ∀ ε : ENNReal, 0 < ε → μ (f '' s) ≤ C * ε := by
      intro ε hε
      obtain ⟨V, hsV, hV_open, hV_lt⟩ := Set.exists_isOpen_lt_of_lt (μ := μ) s ε (by rw [hs]; exact hε)
      have hV_le : μ V ≤ ε := le_of_lt hV_lt
      -- For every `x ∈ s`, pick `0 < r x ≤ 1` with `closedBall x (5 * r x) ⊆ V`.
      have hex_r : ∀ x : E, ∃ r : ℝ, x ∈ s → 0 < r ∧ r ≤ 1 ∧ closedBall x (5 * r) ⊆ V := by
        intro x
        by_cases hx : x ∈ s
        · obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hV_open x (hsV hx)
          refine ⟨min 1 (δ / 6), fun _ => ⟨by positivity, min_le_left _ _, ?_⟩⟩
          intro y hy
          apply hball
          rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hy
          have h5 : 5 * min 1 (δ / 6) ≤ 5 * (δ / 6) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
          linarith
        · exact ⟨0, fun h => absurd h hx⟩
      choose r hr using hex_r
      -- Vitali covering theorem extracts a pairwise disjoint subfamily `u ⊆ s`!
      obtain ⟨u, hus, hu_disj, hu_cov⟩ :=
        Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
          s id r 1 (fun x hx => (hr x hx).2.1) 5 (by norm_num)
      -- `u` is countable because `ball x (r x)` (`x ∈ u`) are pairwise disjoint nonempty open sets!
      have hu_cnt : u.Countable := by
        have hdisj_ball : u.PairwiseDisjoint (fun x => ball x (r x)) :=
          hu_disj.mono fun x => ball_subset_closedBall
        exact hdisj_ball.countable_of_isOpen (fun _ _ => isOpen_ball)
          (fun x hx => nonempty_ball.mpr (hr x (hus hx)).1)
      -- `f '' s ⊆ ⋃ y ∈ u, closedBall (f y) (M * r y)`.
      have hcov_img : f '' s ⊆ ⋃ y ∈ u, closedBall (f y) (M * r y) := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨y, hyu, hxy_sub⟩ := hu_cov x hx
        have hys : y ∈ s := hus hyu
        have hrx_nn : 0 ≤ r x := le_of_lt (hr x hx).1
        have hx_in : x ∈ closedBall y (5 * r y) := hxy_sub (mem_closedBall_self hrx_nn)
        have hlip := hf.dist_le_mul x hx y hys
        have hdist_le : dist x y ≤ 5 * r y := mem_closedBall.mp hx_in
        refine Set.mem_biUnion hyu ?_
        rw [Metric.mem_closedBall]
        have hry_pos : 0 < r y := (hr y hys).1
        have hK_nn : (0 : ℝ) ≤ (K : ℝ) := NNReal.coe_nonneg K
        calc dist (f x) (f y) ≤ (K : ℝ) * dist x y := hlip
          _ ≤ (K : ℝ) * (5 * r y) := mul_le_mul_of_nonneg_left hdist_le hK_nn
          _ ≤ 5 * ((K : ℝ) + 1) * r y := by nlinarith
      -- Bound `μ (f '' s)` by `C * μ V ≤ C * ε`!
      have hball_scale : ∀ y ∈ u, μ (closedBall (f y) (M * r y)) = C * μ (closedBall y (r y)) := by
        intro y hyu
        have hry_nn : 0 ≤ r y := le_of_lt (hr y (hus hyu)).1
        rw [Measure.addHaar_closedBall μ (f y) (mul_nonneg (le_of_lt hM_pos) hry_nn),
          Measure.addHaar_closedBall μ y hry_nn]
        rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg (le_of_lt hM_pos) _), mul_assoc]
      have hsub_V : (⋃ y ∈ u, closedBall y (r y)) ⊆ V := by
        refine Set.iUnion₂_subset fun y hyu => ?_
        have hys : y ∈ s := hus hyu
        exact (closedBall_subset_closedBall (by linarith [(hr y hys).1])).trans (hr y hys).2.2
      have : Countable u := hu_cnt.to_subtype
      have hdisj_sub : Pairwise (Function.onFun Disjoint fun y : u => closedBall y.1 (r y.1)) := by
        intro y₁ y₂ hne
        exact hu_disj y₁.2 y₂.2 (Subtype.coe_ne_coe.mpr hne)
      calc μ (f '' s)
          ≤ μ (⋃ y ∈ u, closedBall (f y) (M * r y)) := measure_mono hcov_img
        _ = μ (⋃ y : u, closedBall (f y.1) (M * r y.1)) := by rw [Set.biUnion_eq_iUnion]
        _ ≤ ∑' y : u, μ (closedBall (f y.1) (M * r y.1)) := measure_iUnion_le _
        _ = ∑' y : u, C * μ (closedBall y.1 (r y.1)) := by
            refine tsum_congr fun y => hball_scale y.1 y.2
        _ = C * ∑' y : u, μ (closedBall y.1 (r y.1)) := ENNReal.tsum_mul_left
        _ = C * μ (⋃ y : u, closedBall y.1 (r y.1)) := by
            rw [measure_iUnion hdisj_sub (fun _ => measurableSet_closedBall)]
        _ = C * μ (⋃ y ∈ u, closedBall y (r y)) := by rw [Set.biUnion_eq_iUnion]
        _ ≤ C * μ V := by gcongr
        _ ≤ C * ε := by gcongr
    -- Since `μ (f '' s) ≤ C * ε` for all `ε > 0` and `C ≠ ⊤`, `μ (f '' s) = 0`!
    by_contra hne
    have hfin : μ (f '' s) ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top hC_ne_top ENNReal.one_ne_top) (hle 1 zero_lt_one)
    have h2C : 2 * C ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hC_ne_top
    have hε_pos : 0 < μ (f '' s) / (2 * C) := ENNReal.div_pos hne h2C
    have h1 := hle (μ (f '' s) / (2 * C)) hε_pos
    have hsimp : C * (μ (f '' s) / (2 * C)) = μ (f '' s) / 2 := by
      calc C * (μ (f '' s) / (2 * C))
          = (C * μ (f '' s)) / (C * 2) := by rw [mul_div_assoc, mul_comm 2 C]
        _ = μ (f '' s) / 2 := ENNReal.mul_div_mul_left _ _ hC_pos.ne' hC_ne_top
    rw [hsimp] at h1
    have hhalf_lt : μ (f '' s) / 2 < μ (f '' s) := ENNReal.half_lt_self hne hfin
    exact not_lt_of_ge h1 hhalf_lt

/-- Every globally Lipschitz map on `Fin n → ℝ` preserves Lebesgue null sets (`volume = 0`). -/
theorem lipschitzWith_volume_image_zero {n : ℕ} {K : ℝ≥0} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : LipschitzWith K f) {s : Set (Fin n → ℝ)} (hs : volume s = 0) :
    volume (f '' s) = 0 :=
  lipschitzOnWith_addHaar_image_zero volume hf.lipschitzOnWith hs

/-- If `h : E → E` maps `S` into a null set (`μ (h '' S) = 0`) and is bi-Lipschitz-from-below on `S`
(`dist x₁ x₂ ≤ K * dist (h x₁) (h x₂)` for all `x₁, x₂ ∈ S`), then `μ S = 0`. -/
theorem addHaar_zero_of_expansive_map_to_null {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {K : ℝ≥0} {h : E → E} {S : Set E}
    (hexp : ∀ x₁ ∈ S, ∀ x₂ ∈ S, dist x₁ x₂ ≤ (K : ℝ) * dist (h x₁) (h x₂))
    (hnull : μ (h '' S) = 0) :
    μ S = 0 := by
  classical
  let g : E → E := fun y => if hy : ∃ x ∈ S, h x = y then hy.choose else 0
  have hg_lip : LipschitzOnWith K g (h '' S) := by
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ => ?_
    have he1 : ∃ x ∈ S, h x = y₁ := hy₁
    have he2 : ∃ x ∈ S, h x = y₂ := hy₂
    have hg1 : g y₁ = he1.choose := dif_pos he1
    have hg2 : g y₂ = he2.choose := dif_pos he2
    rw [hg1, hg2]
    have h1 := hexp he1.choose he1.choose_spec.1 he2.choose he2.choose_spec.1
    rwa [he1.choose_spec.2, he2.choose_spec.2] at h1
  have hS_sub : S ⊆ g '' (h '' S) := by
    intro x hx
    refine ⟨h x, ⟨x, hx, rfl⟩, ?_⟩
    have he : ∃ x' ∈ S, h x' = h x := ⟨x, hx, rfl⟩
    have hgx : g (h x) = he.choose := dif_pos he
    rw [hgx]
    have hd := hexp he.choose he.choose_spec.1 x hx
    rw [he.choose_spec.2, dist_self, mul_zero] at hd
    exact dist_le_zero.mp hd
  exact measure_mono_null hS_sub (lipschitzOnWith_addHaar_image_zero μ hg_lip hnull)

/-- Every time-`t` map of the Kuramoto gradient flow pulls back Lebesgue null sets to null sets. -/
theorem kuramotoFlow_preimage_null {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : ℝ) {s : Set (Fin n → ℝ)} (hs : volume s = 0) :
    volume ((kuramotoFlow G t) ⁻¹' s) = 0 := by
  have hEq : (kuramotoFlow G t) ⁻¹' s = (kuramotoFlow G (-t)) '' s := by
    ext θ
    constructor
    · intro hmem
      exact ⟨kuramotoFlow G t θ, hmem, kuramotoFlow_neg_comp G t θ⟩
    · rintro ⟨θ', hθ', rfl⟩
      simpa only [mem_preimage, ← kuramotoFlow_add, add_neg_cancel, kuramotoFlow_zero] using hθ'
  rw [hEq]
  exact lipschitzWith_volume_image_zero (kuramotoFlow_lipschitz G (-t)) hs

/-! ### Part 4: Kuramoto Hessian Matrix & Quantitative Quadratic Remainder Bound -/

/-- Exact Hessian matrix `H(θ)` of `kuramotoEnergy G` at `θ`:
`H(θ)_{aa} = ∑_{b ~ a} cos(θ_a - θ_b)` and `H(θ)_{ab} = -cos(θ_a - θ_b)` for `a ~ b` (`0` else). -/
noncomputable def kuramotoHessianMat {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (θ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b =>
    if a = b then ∑ c : Fin n, if G.Adj a c then Real.cos (θ a - θ c) else 0
    else if G.Adj a b then -Real.cos (θ a - θ b) else 0

lemma kuramotoHessianMat_isSymm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (θ : Fin n → ℝ) :
    (kuramotoHessianMat G θ).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, kuramotoHessianMat]
  by_cases hab : a = b
  · subst hab; simp
  · have hba : b ≠ a := Ne.symm hab
    by_cases hadj : G.Adj a b
    · have hadj' : G.Adj b a := hadj.symm
      simp only [hab, hba, hadj, hadj', ↓reduceIte]
      rw [← Real.cos_neg]; congr 2; ring
    · have hadj' : ¬G.Adj b a := fun h => hadj h.symm
      simp [hab, hba, hadj, hadj']

/-- Exact matrix-vector action: `(H(θ) *ᵥ v) a = ∑_{b ~ a} cos(θ_a - θ_b) * (v a - v b)`. -/
lemma kuramotoHessianMat_mulVec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (θ v : Fin n → ℝ) (a : Fin n) :
    (kuramotoHessianMat G θ *ᵥ v) a =
      ∑ b : Fin n, if G.Adj a b then Real.cos (θ a - θ b) * (v a - v b) else 0 := by
  simp only [Matrix.mulVec, dotProduct, kuramotoHessianMat]
  have hsplit : (∑ b : Fin n, (if a = b then ∑ c : Fin n, if G.Adj a c then Real.cos (θ a - θ c) else 0
      else if G.Adj a b then -Real.cos (θ a - θ b) else 0) * v b) =
      (∑ c : Fin n, if G.Adj a c then Real.cos (θ a - θ c) else 0) * v a +
      ∑ b : Fin n, if G.Adj a b then -Real.cos (θ a - θ b) * v b else 0 := by
    have hpt : ∀ b : Fin n,
        (if a = b then ∑ c : Fin n, if G.Adj a c then Real.cos (θ a - θ c) else 0
          else if G.Adj a b then -Real.cos (θ a - θ b) else 0) * v b =
        (if a = b then (∑ c : Fin n, if G.Adj a c then Real.cos (θ a - θ c) else 0) * v a else 0) +
        (if G.Adj a b then -Real.cos (θ a - θ b) * v b else 0) := by
      intro b
      by_cases hab : a = b
      · subst hab; simp
      · by_cases hadj : G.Adj a b <;> simp [hab, hadj]
    simp_rw [hpt, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Ne.symm hba]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [hsplit, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> ring

/-- Exact identity connecting `kuramotoHessianMat` to `GlobalDynamics.kuramotoHessianQuad`:
`v ⬝ᵥ (H(θ) *ᵥ v) = kuramotoHessianQuad G θ v`. -/
lemma kuramotoHessianMat_quad {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (θ v : Fin n → ℝ) :
    dotProduct v (kuramotoHessianMat G θ *ᵥ v) = GlobalDynamics.kuramotoHessianQuad G θ v := by
  unfold dotProduct GlobalDynamics.kuramotoHessianQuad
  simp_rw [kuramotoHessianMat_mulVec, Finset.mul_sum]
  have hswap : (∑ a : Fin n, ∑ b : Fin n, v a * if G.Adj a b then Real.cos (θ a - θ b) * (v a - v b) else 0) =
      ∑ a : Fin n, ∑ b : Fin n, v b * if G.Adj a b then Real.cos (θ a - θ b) * (v b - v a) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : G.Adj a b
    · have hba : G.Adj b a := hab.symm
      have hcos : Real.cos (θ b - θ a) = Real.cos (θ a - θ b) := by
        rw [← Real.cos_neg]; congr 1; ring
      simp [hab, hba, hcos]
    · have hba : ¬G.Adj b a := fun h => hab h.symm
      simp [hab, hba]
  have h2 : 2 * (∑ a : Fin n, ∑ b : Fin n, v a * if G.Adj a b then Real.cos (θ a - θ b) * (v a - v b) else 0) =
      ∑ a : Fin n, ∑ b : Fin n, if G.Adj a b then Real.cos (θ a - θ b) * (v a - v b) ^ 2 else 0 := by
    rw [two_mul]
    conv_lhs => rhs; rw [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  have hsum : (∑ a : Fin n, ∑ b : Fin n, 1 / 2 * if G.Adj a b then Real.cos (θ a - θ b) * (v a - v b) ^ 2 else 0) =
      (1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n, if G.Adj a b then Real.cos (θ a - θ b) * (v a - v b) ^ 2 else 0 := by
    simp_rw [Finset.mul_sum]
  rw [hsum]; linarith

/-- Elementary 1D remainder bound for `sin`:
`|(sin x - sin y) - cos c * (x - y)| ≤ max |x - c| |y - c| * |x - y|`. -/
lemma abs_sin_sub_sub_cos_mul_le (x y c : ℝ) :
    |(Real.sin x - Real.sin y) - Real.cos c * (x - y)| ≤ max |x - c| |y - c| * |x - y| := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  · have hmv : ∃ ξ, ξ ∈ Set.uIoo x y ∧
        (Real.sin y - Real.sin x) / (y - x) = Real.cos ξ := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨ξ, hξ, heq⟩ := exists_deriv_eq_slope Real.sin hlt
          Real.continuous_sin.continuousOn (fun z _ => Real.differentiableAt_sin.differentiableWithinAt)
        exact ⟨ξ, by rw [Set.uIoo_of_lt hlt]; exact hξ, by simpa [Real.deriv_sin] using heq.symm⟩
      · obtain ⟨ξ, hξ, heq⟩ := exists_deriv_eq_slope Real.sin hgt
          Real.continuous_sin.continuousOn (fun z _ => Real.differentiableAt_sin.differentiableWithinAt)
        have hslope : (Real.sin y - Real.sin x) / (y - x) = (Real.sin x - Real.sin y) / (x - y) := by
          have h1 : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
          have h2 : x - y ≠ 0 := sub_ne_zero.mpr hne
          field_simp [h1, h2]; ring
        exact ⟨ξ, by rw [Set.uIoo_of_gt hgt]; exact hξ, by rw [hslope]; simpa [Real.deriv_sin] using heq.symm⟩
    obtain ⟨ξ, hξ, hslope⟩ := hmv
    have hdiff : Real.sin x - Real.sin y = Real.cos ξ * (x - y) := by
      have h1 : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have h2 : Real.sin y - Real.sin x = Real.cos ξ * (y - x) := by
        rw [← hslope, div_mul_cancel₀ _ h1]
      linarith
    have hrew : (Real.sin x - Real.sin y) - Real.cos c * (x - y) = (Real.cos ξ - Real.cos c) * (x - y) := by
      rw [hdiff]; ring
    rw [hrew, abs_mul]
    have hlip : |Real.cos ξ - Real.cos c| ≤ |ξ - c| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul ξ c
    have hξ_bound : |ξ - c| ≤ max |x - c| |y - c| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [Set.uIoo_of_lt hlt] at hξ
        rw [abs_le]
        constructor
        · have : -max |x - c| |y - c| ≤ -|x - c| := neg_le_neg (le_max_left _ _)
          have : -|x - c| ≤ x - c := neg_abs_le _
          linarith [hξ.1]
        · have : y - c ≤ |y - c| := le_abs_self _
          have : |y - c| ≤ max |x - c| |y - c| := le_max_right _ _
          linarith [hξ.2]
      · rw [Set.uIoo_of_gt hgt] at hξ
        rw [abs_le]
        constructor
        · have : -max |x - c| |y - c| ≤ -|y - c| := neg_le_neg (le_max_right _ _)
          have : -|y - c| ≤ y - c := neg_abs_le _
          linarith [hξ.1]
        · have : x - c ≤ |x - c| := le_abs_self _
          have : |x - c| ≤ max |x - c| |y - c| := le_max_left _ _
          linarith [hξ.2]
    exact mul_le_mul_of_nonneg_right (le_trans hlip hξ_bound) (abs_nonneg _)

/-- Quantitative first-order linearization remainder bound for `kuramotoField G` around `θ_star`:
`‖F(θ₁) - F(θ₂) + H(θ_star) *ᵥ (θ₁ - θ₂)‖ ≤ 4 n * max ‖θ₁ - θ_star‖ ‖θ₂ - θ_star‖ * ‖θ₁ - θ₂‖`. -/
theorem kuramotoField_firstOrder_diff_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (θ_star θ₁ θ₂ : Fin n → ℝ) :
    ‖kuramotoField G θ₁ - kuramotoField G θ₂ + kuramotoHessianMat G θ_star *ᵥ (θ₁ - θ₂)‖ ≤
      (4 * n : ℝ) * max ‖θ₁ - θ_star‖ ‖θ₂ - θ_star‖ * ‖θ₁ - θ₂‖ := by
  have hnn : 0 ≤ (4 * n : ℝ) * max ‖θ₁ - θ_star‖ ‖θ₂ - θ_star‖ * ‖θ₁ - θ₂‖ := by
    have : 0 ≤ max ‖θ₁ - θ_star‖ ‖θ₂ - θ_star‖ := le_trans (norm_nonneg _) (le_max_left _ _)
    positivity
  rw [pi_norm_le_iff_of_nonneg hnn]
  intro a
  have hcoord : (kuramotoField G θ₁ - kuramotoField G θ₂ + kuramotoHessianMat G θ_star *ᵥ (θ₁ - θ₂)) a =
      -(∑ b : Fin n, if G.Adj a b then
        ((Real.sin (θ₁ a - θ₁ b) - Real.sin (θ₂ a - θ₂ b)) -
          Real.cos (θ_star a - θ_star b) * ((θ₁ a - θ₁ b) - (θ₂ a - θ₂ b))) else 0) := by
    simp only [Pi.add_apply, Pi.sub_apply, kuramotoField, kuramotoHessianMat_mulVec, sub_neg_eq_add]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  rw [hcoord, norm_neg, Real.norm_eq_abs]
  calc |∑ b : Fin n, if G.Adj a b then
          ((Real.sin (θ₁ a - θ₁ b) - Real.sin (θ₂ a - θ₂ b)) -
            Real.cos (θ_star a - θ_star b) * ((θ₁ a - θ₁ b) - (θ₂ a - θ₂ b))) else 0|
      ≤ ∑ b : Fin n, |if G.Adj a b then
          ((Real.sin (θ₁ a - θ₁ b) - Real.sin (θ₂ a - θ₂ b)) -
            Real.cos (θ_star a - θ_star b) * ((θ₁ a - θ₁ b) - (θ₂ a - θ₂ b))) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : Fin n, 4 * max ‖θ₁ - θ_star‖ ‖θ₂ - θ_star‖ * ‖θ₁ - θ₂‖ := by
        refine Finset.sum_le_sum fun b _ => ?_
        split_ifs
        · have h1 := abs_sin_sub_sub_cos_mul_le (θ₁ a - θ₁ b) (θ₂ a - θ₂ b) (θ_star a - θ_star b)
          have h1a : |θ₁ a - θ_star a| ≤ ‖θ₁ - θ_star‖ := by
            simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (θ₁ - θ_star) a
          have h1b : |θ₁ b - θ_star b| ≤ ‖θ₁ - θ_star‖ := by
            simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (θ₁ - θ_star) b
          have h2a : |θ₂ a - θ_star a| ≤ ‖θ₂ - θ_star‖ := by
            simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (θ₂ - θ_star) a
          have h2b : |θ₂ b - θ_star b| ≤ ‖θ₂ - θ_star‖ := by
            simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (θ₂ - θ_star) b
          have hda : |θ₁ a - θ₂ a| ≤ ‖θ₁ - θ₂‖ := by
            simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (θ₁ - θ₂) a
          have hdb : |θ₁ b - θ₂ b| ≤ ‖θ₁ - θ₂‖ := by
            simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (θ₁ - θ₂) b
          have hx : |(θ₁ a - θ₁ b) - (θ_star a - θ_star b)| ≤ 2 * max ‖θ₁ - θ_star‖ ‖θ₂ - θ_star‖ := by
            have htri : |(θ₁ a - θ₁ b) - (θ_star a - θ_star b)| ≤ |θ₁ a - θ_star a| + |θ₁ b - θ_star b| := by
              calc |(θ₁ a - θ₁ b) - (θ_star a - θ_star b)| = |(θ₁ a - θ_star a) - (θ₁ b - θ_star b)| := by ring_nf
                _ ≤ |θ₁ a - θ_star a| + |θ₁ b - θ_star b| := abs_sub _ _
            have := le_max_left ‖θ₁ - θ_star‖ ‖θ₂ - θ_star‖
            linarith
          have hy : |(θ₂ a - θ₂ b) - (θ_star a - θ_star b)| ≤ 2 * max ‖θ₁ - θ_star‖ ‖θ₂ - θ_star‖ := by
            have htri : |(θ₂ a - θ₂ b) - (θ_star a - θ_star b)| ≤ |θ₂ a - θ_star a| + |θ₂ b - θ_star b| := by
              calc |(θ₂ a - θ₂ b) - (θ_star a - θ_star b)| = |(θ₂ a - θ_star a) - (θ₂ b - θ_star b)| := by ring_nf
                _ ≤ |θ₂ a - θ_star a| + |θ₂ b - θ_star b| := abs_sub _ _
            have := le_max_right ‖θ₁ - θ_star‖ ‖θ₂ - θ_star‖
            linarith
          have hxy : |(θ₁ a - θ₁ b) - (θ₂ a - θ₂ b)| ≤ 2 * ‖θ₁ - θ₂‖ := by
            have htri : |(θ₁ a - θ₁ b) - (θ₂ a - θ₂ b)| ≤ |θ₁ a - θ₂ a| + |θ₁ b - θ₂ b| := by
              calc |(θ₁ a - θ₁ b) - (θ₂ a - θ₂ b)| = |(θ₁ a - θ₂ a) - (θ₁ b - θ₂ b)| := by ring_nf
                _ ≤ |θ₁ a - θ₂ a| + |θ₁ b - θ₂ b| := abs_sub _ _
            linarith
          have hmax : max |(θ₁ a - θ₁ b) - (θ_star a - θ_star b)| |(θ₂ a - θ₂ b) - (θ_star a - θ_star b)| ≤
              2 * max ‖θ₁ - θ_star‖ ‖θ₂ - θ_star‖ := max_le hx hy
          have hprod : max |(θ₁ a - θ₁ b) - (θ_star a - θ_star b)| |(θ₂ a - θ₂ b) - (θ_star a - θ_star b)| *
              |(θ₁ a - θ₁ b) - (θ₂ a - θ₂ b)| ≤
              (2 * max ‖θ₁ - θ_star‖ ‖θ₂ - θ_star‖) * (2 * ‖θ₁ - θ₂‖) :=
            mul_le_mul hmax hxy (abs_nonneg _) (by
              have : 0 ≤ max ‖θ₁ - θ_star‖ ‖θ₂ - θ_star‖ := le_trans (norm_nonneg _) (le_max_left _ _)
              positivity)
          linarith
        · have : 0 ≤ max ‖θ₁ - θ_star‖ ‖θ₂ - θ_star‖ := le_trans (norm_nonneg _) (le_max_left _ _)
          positivity
    _ = (4 * n : ℝ) * max ‖θ₁ - θ_star‖ ‖θ₂ - θ_star‖ * ‖θ₁ - θ₂‖ := by simp; ring

end KuramotoSync.KuramotoODE
