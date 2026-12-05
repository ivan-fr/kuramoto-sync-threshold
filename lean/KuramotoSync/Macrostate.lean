import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Kuramoto Macrostates and Exact Graph-to-Macrostate Reduction

Defines:
- `kuramotoEnergy` and `IsLocalMinKuramoto` for any finite simple graph `G` on `Fin n`.
- `Macrostate m` (`x > 0`, `∑ x = 1`, `0 ≤ P ≤ 1`, `P` symmetric).
- Complex order parameters `ρ_k`, square-state distance `D4 = 1 - ‖ρ_4‖^2`, degree `deg`,
  equilibrium torque `torque`, microscopic stability `diagC`, and Hessian quadratic form `hessQ`.
- `LinearlyStable u T`.
- `graph_local_min_to_macrostate`: exact reduction from any local minimum of `kuramotoEnergy G`
  with `(G.degree v + 1) ≥ u * n` to a `LinearlyStable u` macrostate with identical `D4`.
-/

open scoped BigOperators
open Complex

namespace KuramotoSync

/-- Kuramoto energy on a finite simple graph `G` on `Fin n`:
`E_G(θ) = (1/2) ∑_{a,b} A_{ab} (1 - cos(θ_a - θ_b))`. -/
noncomputable def kuramotoEnergy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (θ : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n,
    if G.Adj a b then (1 - Real.cos (θ a - θ b)) else 0

/-- Local minimality of phase vector `θ` for the Kuramoto energy on `G`. -/
def IsLocalMinKuramoto {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (θ : Fin n → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ η : Fin n → ℝ, (∀ a, |η a| < ε) →
    kuramotoEnergy G θ ≤ kuramotoEnergy G (fun a => θ a + η a)

/-- A finite Kuramoto macrostate `(x, θ, P)` with `m` clusters. -/
structure Macrostate (m : ℕ) where
  x : Fin m → ℝ
  θ : Fin m → ℝ
  P : Fin m → Fin m → ℝ
  hx_pos : ∀ a, 0 < x a
  hx_sum : ∑ a : Fin m, x a = 1
  hP_nonneg : ∀ a b, 0 ≤ P a b
  hP_le_one : ∀ a b, P a b ≤ 1
  hP_symm : ∀ a b, P a b = P b a

namespace Macrostate

variable {m : ℕ} (T : Macrostate m)

lemma hx_nonneg (a : Fin m) : 0 ≤ T.x a := le_of_lt (T.hx_pos a)

lemma hx_le_one (a : Fin m) : T.x a ≤ 1 := by
  have h1 : T.x a ≤ ∑ b : Fin m, T.x b :=
    Finset.single_le_sum (fun b _ => T.hx_nonneg b) (Finset.mem_univ a)
  linarith [T.hx_sum]

/-- Ordered pair link mass `N_{ab} = x_a x_b P_{ab}`. -/
def N (a b : Fin m) : ℝ := T.x a * T.x b * T.P a b

lemma N_nonneg (a b : Fin m) : 0 ≤ T.N a b :=
  mul_nonneg (mul_nonneg (T.hx_nonneg a) (T.hx_nonneg b)) (T.hP_nonneg a b)

lemma N_le_mul (a b : Fin m) : T.N a b ≤ T.x a * T.x b := by
  unfold N
  have hxy : 0 ≤ T.x a * T.x b := mul_nonneg (T.hx_nonneg a) (T.hx_nonneg b)
  nlinarith [T.hP_le_one a b]

lemma N_symm (a b : Fin m) : T.N a b = T.N b a := by
  unfold N; rw [T.hP_symm a b]; ring

/-- `k`-th complex Kuramoto order parameter `ρ_k = ∑_a x_a e^{i k θ_a}`. -/
noncomputable def rho (k : ℤ) : ℂ :=
  ∑ a : Fin m, (T.x a : ℂ) * Complex.exp (Complex.I * ((k : ℝ) * T.θ a))

lemma norm_exp_I_mul_real (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  have h : Complex.I * (r : ℂ) = (r : ℂ) * Complex.I := mul_comm _ _
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma norm_rho_le_one (k : ℤ) : ‖T.rho k‖ ≤ 1 := by
  unfold rho
  calc ‖∑ a : Fin m, (T.x a : ℂ) * Complex.exp (Complex.I * ((k : ℝ) * T.θ a))‖
      ≤ ∑ a : Fin m, ‖(T.x a : ℂ) * Complex.exp (Complex.I * ((k : ℝ) * T.θ a))‖ :=
        norm_sum_le _ _
    _ = ∑ a : Fin m, T.x a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (T.hx_nonneg a)]
        have h1 : Complex.I * ((k : ℝ) * (T.θ a : ℂ)) = (((k : ℝ) * T.θ a : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h1, Complex.norm_exp_ofReal_mul_I, mul_one]
    _ = 1 := T.hx_sum

/-- Distance from square states: `D_4 = 1 - ‖ρ_4‖^2 ∈ [0, 1]`. -/
noncomputable def D4 : ℝ := 1 - ‖T.rho 4‖ ^ 2

lemma D4_nonneg : 0 ≤ T.D4 := by
  unfold D4
  have h := T.norm_rho_le_one 4
  have h0 : 0 ≤ ‖T.rho 4‖ := norm_nonneg _
  nlinarith

lemma D4_le_one : T.D4 ≤ 1 := by
  unfold D4
  nlinarith [sq_nonneg ‖T.rho 4‖]

/-- Fractional degree of cluster `a`. -/
def deg (a : Fin m) : ℝ := ∑ b : Fin m, T.x b * T.P a b

/-- Equilibrium torque on cluster `a`. -/
noncomputable def torque (a : Fin m) : ℝ :=
  ∑ b : Fin m, T.x b * T.P a b * Real.sin (T.θ a - T.θ b)

/-- Microscopic stability diagonal entry `c_a`. -/
noncomputable def diagC (a : Fin m) : ℝ :=
  ∑ b : Fin m, T.x b * T.P a b * Real.cos (T.θ a - T.θ b)

/-- Complex Hessian quadratic form `Q(f) = ∑_{a,b} N_{ab} cos(θ_a - θ_b) ‖f_a - f_b‖^2`. -/
noncomputable def hessQ (f : Fin m → ℂ) : ℝ :=
  ∑ a : Fin m, ∑ b : Fin m, T.N a b * Real.cos (T.θ a - T.θ b) * ‖f a - f b‖ ^ 2

/-- Real Hessian quadratic form `Q_ℝ(v) = ∑_{a,b} N_{ab} cos(θ_a - θ_b) (v_a - v_b)^2`. -/
noncomputable def hessQReal (v : Fin m → ℝ) : ℝ :=
  ∑ a : Fin m, ∑ b : Fin m, T.N a b * Real.cos (T.θ a - T.θ b) * (v a - v b) ^ 2

lemma hessQ_eq_re_add_im (f : Fin m → ℂ) :
    T.hessQ f = T.hessQReal (fun a => (f a).re) + T.hessQReal (fun a => (f a).im) := by
  unfold hessQ hessQReal
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hnorm : ‖f a - f b‖ ^ 2 = ((f a).re - (f b).re) ^ 2 + ((f a).im - (f b).im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  rw [hnorm]; ring

/-- Linear stability of macrostate `T` at minimum degree threshold `u`. -/
structure LinearlyStable (u : ℝ) (T : Macrostate m) : Prop where
  hdeg : ∀ a, u ≤ T.deg a
  heq : ∀ a, T.torque a = 0
  hdiag : ∀ a, 0 ≤ T.diagC a
  hhess : ∀ f : Fin m → ℂ, 0 ≤ T.hessQ f

/-- Uniform rotation `θ ↦ θ + α` preserves macrostate structure, `D4`, `‖ρ_k‖`, and `LinearlyStable`. -/
def rotate (α : ℝ) : Macrostate m where
  x := T.x
  θ := fun a => T.θ a + α
  P := T.P
  hx_pos := T.hx_pos
  hx_sum := T.hx_sum
  hP_nonneg := T.hP_nonneg
  hP_le_one := T.hP_le_one
  hP_symm := T.hP_symm

lemma rotate_rho (α : ℝ) (k : ℤ) :
    (T.rotate α).rho k = Complex.exp (Complex.I * ((k : ℝ) * α)) * T.rho k := by
  unfold rho rotate
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hexp : Complex.exp (Complex.I * ((k : ℝ) * (T.θ a + α : ℝ))) =
      Complex.exp (Complex.I * ((k : ℝ) * α)) * Complex.exp (Complex.I * ((k : ℝ) * T.θ a)) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hexp]; ring

lemma rotate_norm_rho (α : ℝ) (k : ℤ) : ‖(T.rotate α).rho k‖ = ‖T.rho k‖ := by
  rw [rotate_rho, norm_mul]
  have h1 : Complex.I * ((k : ℝ) * (α : ℂ)) = (((k : ℝ) * α : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma rotate_D4 (α : ℝ) : (T.rotate α).D4 = T.D4 := by
  unfold D4; rw [rotate_norm_rho]

lemma rotate_linearlyStable {u : ℝ} (hS : LinearlyStable u T) (α : ℝ) :
    LinearlyStable u (T.rotate α) := by
  refine ⟨hS.hdeg, ?_, ?_, ?_⟩
  · intro a; convert hS.heq a using 1
    unfold torque rotate; refine Finset.sum_congr rfl fun b _ => ?_; ring_nf
  · intro a; convert hS.hdiag a using 1
    unfold diagC rotate; refine Finset.sum_congr rfl fun b _ => ?_; ring_nf
  · intro f; convert hS.hhess f using 1
    unfold hessQ N rotate; refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_; ring_nf

end Macrostate

/-! ### Exact Graph-to-Macrostate Reduction -/

/-- Canonical uniform macrostate (with self-loops added) associated to a finite simple graph `G`
and phase vector `θ`. -/
noncomputable def graphMacrostate {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (θ : Fin n → ℝ) : Macrostate n where
  x := fun _ => (1 : ℝ) / n
  θ := θ
  P := fun a b => if a = b ∨ G.Adj a b then 1 else 0
  hx_pos := fun _ => div_pos one_pos (Nat.cast_pos.mpr (by omega))
  hx_sum := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [Finset.sum_const, nsmul_eq_mul, hn0]
  hP_nonneg := fun a b => by split_ifs <;> norm_num
  hP_le_one := fun a b => by split_ifs <;> norm_num
  hP_symm := fun a b => by
    have hiff : (a = b ∨ G.Adj a b) ↔ (b = a ∨ G.Adj b a) := by
      constructor <;> (rintro (rfl | h); exact Or.inl rfl; exact Or.inr h.symm)
    simp [hiff]

private lemma deriv_kuramotoSlice {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (θ v : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s => kuramotoEnergy G (fun a => θ a + s * v a))
      ((1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n,
        if G.Adj a b then Real.sin (θ a - θ b + t * (v a - v b)) * (v a - v b) else 0) t := by
  unfold kuramotoEnergy
  apply HasDerivAt.const_mul
  have houter : ∀ a ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt
        (fun s => ∑ b : Fin n, if G.Adj a b then 1 - Real.cos (θ a + s * v a - (θ b + s * v b)) else 0)
        (∑ b : Fin n, if G.Adj a b then Real.sin (θ a - θ b + t * (v a - v b)) * (v a - v b) else 0) t := by
    intro a _
    refine HasDerivAt.fun_sum fun b _ => ?_
    by_cases hab : G.Adj a b
    · simp only [hab, ↓reduceIte]
      have harg : HasDerivAt (fun s => θ a + s * v a - (θ b + s * v b)) (v a - v b) t := by
        have h1 := (hasDerivAt_const t (θ a)).add ((hasDerivAt_id' t).mul_const (v a))
        have h2 := (hasDerivAt_const t (θ b)).add ((hasDerivAt_id' t).mul_const (v b))
        convert h1.sub h2 using 1; ring
      have hcos := harg.cos
      have hsub := (hasDerivAt_const t (1 : ℝ)).sub hcos
      convert hsub using 1
      have heq : θ a + t * v a - (θ b + t * v b) = θ a - θ b + t * (v a - v b) := by ring
      rw [heq]; ring
    · simp only [hab, ↓reduceIte]
      exact hasDerivAt_const t (0 : ℝ)
  exact HasDerivAt.fun_sum houter

private lemma deriv2_kuramotoSlice {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (θ v : Fin n → ℝ) (t : ℝ) :
    HasDerivAt
      (fun s => (1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n,
        if G.Adj a b then Real.sin (θ a - θ b + s * (v a - v b)) * (v a - v b) else 0)
      ((1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n,
        if G.Adj a b then Real.cos (θ a - θ b + t * (v a - v b)) * (v a - v b) ^ 2 else 0) t := by
  apply HasDerivAt.const_mul
  have houter : ∀ a ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt
        (fun s => ∑ b : Fin n, if G.Adj a b then Real.sin (θ a - θ b + s * (v a - v b)) * (v a - v b) else 0)
        (∑ b : Fin n, if G.Adj a b then Real.cos (θ a - θ b + t * (v a - v b)) * (v a - v b) ^ 2 else 0) t := by
    intro a _
    refine HasDerivAt.fun_sum fun b _ => ?_
    by_cases hab : G.Adj a b
    · simp only [hab, ↓reduceIte]
      have harg : HasDerivAt (fun s => θ a - θ b + s * (v a - v b)) (v a - v b) t := by
        convert (hasDerivAt_const t (θ a - θ b)).add ((hasDerivAt_id' t).mul_const (v a - v b)) using 1; ring
      have hsin := harg.sin
      convert hsin.mul_const (v a - v b) using 1; ring
    · simp only [hab, ↓reduceIte]
      exact hasDerivAt_const t (0 : ℝ)
  exact HasDerivAt.fun_sum houter

private lemma second_deriv_nonneg_of_local_min {f f' f'' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    (hcont : Continuous f'')
    (hmin : ∃ δ > 0, ∀ t, |t| < δ → f 0 ≤ f t) :
    f' 0 = 0 ∧ 0 ≤ f'' 0 := by
  obtain ⟨δ, hδpos, hmin⟩ := hmin
  have hloc : IsLocalMin f 0 := by
    rw [IsLocalMin, IsMinFilter, Filter.eventually_iff_exists_mem]
    refine ⟨Metric.ball 0 δ, Metric.ball_mem_nhds 0 hδpos, fun t ht => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    exact hmin t ht
  have hf'0 : f' 0 = 0 := hloc.hasDerivAt_eq_zero (hf 0)
  refine ⟨hf'0, ?_⟩
  by_contra hneg
  push Not at hneg
  -- Since f'' is continuous and f'' 0 < 0, set c = -f'' 0 / 2 > 0 so f'' t ≤ -c on [0, η]!
  let c : ℝ := -f'' 0 / 2
  have hc_eq : c = -f'' 0 / 2 := rfl
  have hc_pos : 0 < c := by linarith
  have hev : ∀ᶠ t in nhds (0 : ℝ), f'' t < -c := hcont.continuousAt.eventually (gt_mem_nhds (by linarith))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hrpos, hr⟩ := hev
  let η : ℝ := min (δ / 2) (r / 2)
  have hηpos : 0 < η := lt_min (half_pos hδpos) (half_pos hrpos)
  have hη_lt_δ : η < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδpos)
  have hη_lt_r : η < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hrpos)
  have hf''_le : ∀ t ∈ Set.Icc (0 : ℝ) η, f'' t ≤ -c := by
    intro t ht
    apply le_of_lt; apply hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt ht.2 hη_lt_r
  -- g(t) = f'(t) + c*t has derivative f''(t) + c ≤ 0 on [0, η], so g is antitone!
  have hg_anti : AntitoneOn (fun t => f' t + c * t) (Set.Icc 0 η) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 η)
    · exact fun t _ => ((hf' t).continuousAt.add (continuousAt_const.mul continuousAt_id)).continuousWithinAt
    · exact fun t _ => ((hf' t).add ((hasDerivAt_id' t).const_mul c)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hd : HasDerivAt (fun s => f' s + c * s) (f'' t + c) t := by
        convert (hf' t).add ((hasDerivAt_id' t).const_mul c) using 1; ring
      rw [hd.deriv]
      linarith [hf''_le t (interior_subset ht)]
  -- h(t) = f(t) + (c/2)*t^2 has derivative f'(t) + c*t ≤ g(0) = 0 on [0, η], so h is antitone!
  have hh_anti : AntitoneOn (fun t => f t + (c / 2) * t ^ 2) (Set.Icc 0 η) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 η)
    · exact fun t _ => ((hf t).continuousAt.add (continuousAt_const.mul (continuousAt_id.pow 2))).continuousWithinAt
    · exact fun t _ => ((hf t).add (((hasDerivAt_pow 2 t).const_mul (c / 2)))).differentiableAt.differentiableWithinAt
    · intro t ht
      have hd : HasDerivAt (fun s => f s + (c / 2) * s ^ 2) (f' t + c * t) t := by
        convert (hf t).add ((hasDerivAt_pow 2 t).const_mul (c / 2)) using 1; ring
      rw [hd.deriv]
      have ht' := interior_subset ht
      have := hg_anti ⟨le_refl 0, le_of_lt hηpos⟩ ht' ht'.1
      linarith
  have hle : f η + (c / 2) * η ^ 2 ≤ f 0 + (c / 2) * 0 ^ 2 :=
    hh_anti ⟨le_refl 0, le_of_lt hηpos⟩ ⟨le_of_lt hηpos, le_refl η⟩ (le_of_lt hηpos)
  have hge : f 0 ≤ f η := hmin η (by rw [abs_of_pos hηpos]; exact hη_lt_δ)
  nlinarith [sq_pos_of_pos hηpos]

/-- Exact reduction: every local minimum `θ` of `kuramotoEnergy G` on a graph `G` with
`(G.degree v + 1) ≥ u * n` induces a `LinearlyStable u` macrostate `graphMacrostate hn G θ`. -/
theorem graph_local_min_to_macrostate {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u : ℝ} (hdeg : ∀ v : Fin n, u * n ≤ (G.degree v : ℝ) + 1)
    {θ : Fin n → ℝ} (hmin : IsLocalMinKuramoto G θ) :
    Macrostate.LinearlyStable u (graphMacrostate hn G θ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  -- First, establish first- and second-order slice conditions for every real direction v
  have hslice : ∀ v : Fin n → ℝ,
      ((1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n,
        if G.Adj a b then Real.sin (θ a - θ b) * (v a - v b) else 0) = 0 ∧
      0 ≤ (1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n,
        if G.Adj a b then Real.cos (θ a - θ b) * (v a - v b) ^ 2 else 0 := by
    intro v
    obtain ⟨ε, hεpos, hloc⟩ := hmin
    let Mv : ℝ := 1 + ∑ a : Fin n, |v a|
    have hMv_pos : 0 < Mv := by
      have : 0 ≤ ∑ a : Fin n, |v a| := Finset.sum_nonneg fun a _ => abs_nonneg _
      linarith
    have hkey := second_deriv_nonneg_of_local_min
      (f := fun s => kuramotoEnergy G (fun a => θ a + s * v a))
      (f' := fun s => (1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n,
        if G.Adj a b then Real.sin (θ a - θ b + s * (v a - v b)) * (v a - v b) else 0)
      (f'' := fun s => (1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n,
        if G.Adj a b then Real.cos (θ a - θ b + s * (v a - v b)) * (v a - v b) ^ 2 else 0)
      (deriv_kuramotoSlice G θ v)
      (deriv2_kuramotoSlice G θ v)
      (by
        have hsum_cont : ∀ {ι : Type} (s : Finset ι) (g : ι → ℝ → ℝ),
            (∀ i ∈ s, Continuous (g i)) → Continuous (fun t => ∑ i ∈ s, g i t) := by
          intro ι s
          classical
          induction s using Finset.induction_on with
          | empty => intro g _; simp [continuous_const]
          | insert a s ha ih =>
            intro g hg
            have hrew : (fun t => ∑ i ∈ insert a s, g i t) = fun t => g a t + ∑ i ∈ s, g i t := by
              ext t; exact Finset.sum_insert ha
            rw [hrew]
            exact (hg a (Finset.mem_insert_self a s)).add (ih g fun i hi => hg i (Finset.mem_insert_of_mem hi))
        apply continuous_const.mul
        refine hsum_cont Finset.univ (fun a t => ∑ b ∈ Finset.univ, if G.Adj a b then Real.cos (θ a - θ b + t * (v a - v b)) * (v a - v b) ^ 2 else 0) fun a _ =>
          hsum_cont Finset.univ (fun b t => if G.Adj a b then Real.cos (θ a - θ b + t * (v a - v b)) * (v a - v b) ^ 2 else 0) fun b _ => ?_
        by_cases hab : G.Adj a b
        · simp only [hab, ↓reduceIte]; fun_prop
        · simp only [hab, ↓reduceIte]; exact continuous_const)
      ⟨ε / Mv, div_pos hεpos hMv_pos, fun t ht => by
        have h0 : (fun a => θ a + 0 * v a) = θ := by ext a; simp
        rw [h0]
        apply hloc
        intro a
        rw [abs_mul]
        have hva : |v a| < Mv := by
          have hle : |v a| ≤ ∑ b : Fin n, |v b| :=
            Finset.single_le_sum (f := fun b => |v b|) (fun b _ => abs_nonneg _) (Finset.mem_univ a)
          linarith
        have h1 : |t| * |v a| ≤ |t| * Mv :=
          mul_le_mul_of_nonneg_left (le_of_lt hva) (abs_nonneg t)
        have h2 : |t| * Mv < ε := by
          rwa [lt_div_iff₀ hMv_pos] at ht
        linarith⟩
    simpa using hkey
  -- Helper: double sum of sin(θ_a - θ_b)*(v_a - v_b) equals 2 * ∑_a v_a ∑_{b~a} sin(θ_a - θ_b)
  have hsym_sin : ∀ v : Fin n → ℝ,
      (∑ a : Fin n, ∑ b : Fin n, if G.Adj a b then Real.sin (θ a - θ b) * (v a - v b) else 0) =
      2 * ∑ a : Fin n, v a * ∑ b : Fin n, if G.Adj a b then Real.sin (θ a - θ b) else 0 := by
    intro v
    have hsplit : (∑ a : Fin n, ∑ b : Fin n, if G.Adj a b then Real.sin (θ a - θ b) * (v a - v b) else 0) =
        (∑ a : Fin n, ∑ b : Fin n, if G.Adj a b then Real.sin (θ a - θ b) * v a else 0) -
        (∑ a : Fin n, ∑ b : Fin n, if G.Adj a b then Real.sin (θ a - θ b) * v b else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    have hswap : (∑ a : Fin n, ∑ b : Fin n, if G.Adj a b then Real.sin (θ a - θ b) * v b else 0) =
        -(∑ a : Fin n, ∑ b : Fin n, if G.Adj a b then Real.sin (θ a - θ b) * v a else 0) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : G.Adj a b
      · have hba : G.Adj b a := hab.symm
        simp only [hab, hba, ↓reduceIte]
        have hsin : Real.sin (θ b - θ a) = -Real.sin (θ a - θ b) := by
          rw [← Real.sin_neg]; congr 1; ring
        rw [hsin]; ring
      · have hba : ¬G.Adj b a := fun h => hab h.symm
        simp [hab, hba]
    rw [hsplit, hswap, sub_neg_eq_add, ← two_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Degree condition: deg a = (G.degree a + 1) / n ≥ u
    intro a
    unfold Macrostate.deg graphMacrostate
    simp only
    have hsum : (∑ b : Fin n, (1 : ℝ) / n * (if a = b ∨ G.Adj a b then (1 : ℝ) else 0)) =
        ((G.degree a : ℝ) + 1) / n := by
      rw [← Finset.mul_sum]
      have hcnt : (∑ b : Fin n, if a = b ∨ G.Adj a b then (1 : ℝ) else 0) = (G.degree a : ℝ) + 1 := by
        have hpart : ∀ b : Fin n,
            (if a = b ∨ G.Adj a b then (1 : ℝ) else 0) =
            (if a = b then (1 : ℝ) else 0) + (if G.Adj a b then (1 : ℝ) else 0) := by
          intro b
          by_cases heq : a = b
          · subst heq; simp
          · simp [heq]
        simp_rw [hpart, Finset.sum_add_distrib]
        have h1 : (∑ b : Fin n, if a = b then (1 : ℝ) else 0) = 1 := by simp
        have h2 : (∑ b : Fin n, if G.Adj a b then (1 : ℝ) else 0) = (G.degree a : ℝ) := by
          rw [← Finset.sum_filter]
          simp [SimpleGraph.degree, SimpleGraph.neighborFinset]
        linarith
      rw [hcnt]; ring
    rw [hsum, le_div_iff₀ hn_pos]
    exact hdeg a
  · -- Equilibrium: torque a = 0
    intro a
    have h1 := (hslice (Pi.single (M := fun _ => ℝ) a 1)).1
    rw [hsym_sin] at h1
    have hsingle : (∑ c : Fin n, (Pi.single (M := fun _ => ℝ) a (1 : ℝ) c) *
        ∑ b : Fin n, if G.Adj c b then Real.sin (θ c - θ b) else 0) =
        ∑ b : Fin n, if G.Adj a b then Real.sin (θ a - θ b) else 0 := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca; simp [Pi.single_eq_of_ne hca]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hsingle] at h1
    have hsin0 : (∑ b : Fin n, if G.Adj a b then Real.sin (θ a - θ b) else 0) = 0 := by linarith
    unfold Macrostate.torque graphMacrostate
    simp only
    have heq_sum : (∑ b : Fin n, (1 : ℝ) / n * (if a = b ∨ G.Adj a b then (1 : ℝ) else 0) * Real.sin (θ a - θ b)) =
        (1 / n : ℝ) * ∑ b : Fin n, if G.Adj a b then Real.sin (θ a - θ b) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases heq : a = b
      · subst heq; simp
      · by_cases hab : G.Adj a b <;> simp [heq, hab]
    rw [heq_sum, hsin0, mul_zero]
  · -- Microscopic stability: 0 ≤ diagC a
    intro a
    have h2 := (hslice (Pi.single (M := fun _ => ℝ) a 1)).2
    have hquad : (∑ c : Fin n, ∑ b : Fin n,
        if G.Adj c b then Real.cos (θ c - θ b) * (Pi.single (M := fun _ => ℝ) a (1 : ℝ) c - Pi.single (M := fun _ => ℝ) a (1 : ℝ) b) ^ 2 else 0) =
        2 * ∑ b : Fin n, if G.Adj a b then Real.cos (θ a - θ b) else 0 := by
      have hterm : ∀ c b : Fin n,
          (if G.Adj c b then Real.cos (θ c - θ b) * (Pi.single (M := fun _ => ℝ) a (1 : ℝ) c - Pi.single (M := fun _ => ℝ) a (1 : ℝ) b) ^ 2 else 0) =
          (if c = a ∧ G.Adj a b then Real.cos (θ a - θ b) else 0) +
          (if b = a ∧ G.Adj c a then Real.cos (θ c - θ a) else 0) := by
        intro c b
        by_cases hca : c = a <;> by_cases hba : b = a
        · subst hca; subst hba; simp
        · subst hca; simp [Pi.single_eq_of_ne hba]
        · subst hba; simp [Pi.single_eq_of_ne hca]
        · simp [hca, hba, Pi.single_eq_of_ne hca, Pi.single_eq_of_ne hba]
      simp_rw [hterm, Finset.sum_add_distrib]
      have s1 : (∑ c : Fin n, ∑ b : Fin n, if c = a ∧ G.Adj a b then Real.cos (θ a - θ b) else 0) =
          ∑ b : Fin n, if G.Adj a b then Real.cos (θ a - θ b) else 0 := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro c _ hca; simp [hca]
        · intro h; exact absurd (Finset.mem_univ a) h
      have s2 : (∑ c : Fin n, ∑ b : Fin n, if b = a ∧ G.Adj c a then Real.cos (θ c - θ a) else 0) =
          ∑ b : Fin n, if G.Adj a b then Real.cos (θ a - θ b) else 0 := by
        rw [Finset.sum_comm, Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun c _ => ?_
          have hiff : G.Adj c a ↔ G.Adj a c := ⟨fun h => h.symm, fun h => h.symm⟩
          by_cases hca : G.Adj a c
          · simp only [true_and, hiff.mpr hca, hca, ↓reduceIte]
            rw [← Real.cos_neg]; congr 1; ring
          · simp [hca, hiff]
        · intro b _ hba; simp [hba]
        · intro h; exact absurd (Finset.mem_univ a) h
      linarith
    rw [hquad] at h2
    have hcos_nonneg : 0 ≤ ∑ b : Fin n, if G.Adj a b then Real.cos (θ a - θ b) else 0 := by linarith
    unfold Macrostate.diagC graphMacrostate
    simp only
    have heq_diag : (∑ b : Fin n, (1 : ℝ) / n * (if a = b ∨ G.Adj a b then (1 : ℝ) else 0) * Real.cos (θ a - θ b)) =
        (1 / n : ℝ) * (1 + ∑ b : Fin n, if G.Adj a b then Real.cos (θ a - θ b) else 0) := by
      have hpart : ∀ b : Fin n,
          (1 : ℝ) / n * (if a = b ∨ G.Adj a b then (1 : ℝ) else 0) * Real.cos (θ a - θ b) =
          (1 / n : ℝ) * ((if a = b then (1 : ℝ) else 0) + if G.Adj a b then Real.cos (θ a - θ b) else 0) := by
        intro b
        by_cases heq : a = b
        · subst heq; simp
        · by_cases hab : G.Adj a b <;> simp [heq, hab]
      simp_rw [hpart, ← Finset.mul_sum, Finset.sum_add_distrib]
      have h1 : (∑ b : Fin n, if a = b then (1 : ℝ) else 0) = 1 := by simp
      rw [h1]
    rw [heq_diag]
    exact mul_nonneg (by positivity) (by linarith)
  · -- Complex Hessian Q(f) ≥ 0
    intro f
    rw [Macrostate.hessQ_eq_re_add_im]
    suffices hreal : ∀ v : Fin n → ℝ, 0 ≤ (graphMacrostate hn G θ).hessQReal v by
      exact add_nonneg (hreal _) (hreal _)
    intro v
    have h2 := (hslice v).2
    unfold Macrostate.hessQReal Macrostate.N graphMacrostate
    simp only
    have heq_q : (∑ a : Fin n, ∑ b : Fin n,
        (1 / n : ℝ) * (1 / n : ℝ) * (if a = b ∨ G.Adj a b then (1 : ℝ) else 0) *
          Real.cos (θ a - θ b) * (v a - v b) ^ 2) =
        (1 / n : ℝ) ^ 2 * ∑ a : Fin n, ∑ b : Fin n,
          if G.Adj a b then Real.cos (θ a - θ b) * (v a - v b) ^ 2 else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases heq : a = b
      · subst heq; simp
      · by_cases hab : G.Adj a b <;> simp [heq, hab] <;> ring
    rw [heq_q]
    exact mul_nonneg (sq_nonneg _) (by linarith)

end KuramotoSync
