import KuramotoSync.Macrostate
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Exact Square States Cubic Descent Theorem

Proves that at a local minimum `θ` of `kuramotoEnergy G` on any finite simple graph `G`
with minimum degree `(G.degree v + 1) > n / 2` (in particular, `≥ (713/1000) * n`),
if `D4 (graphMacrostate hn G θ) = 0`, then `θ` is globally synchronized:
`∀ u v, Real.cos (θ u - θ v) = 1`.
-/

open scoped BigOperators
open Complex

namespace KuramotoSync.SquareStates

/-- If `‖∑_a x_a z_a‖ = 1` with `x_a > 0`, `∑ x_a = 1`, `‖z_a‖ = 1`, then all `z_a` are equal. -/
lemma eq_of_norm_weighted_sum_unit {m : ℕ} {x : Fin m → ℝ} {z : Fin m → ℂ}
    (hx : ∀ a, 0 < x a) (hsum : ∑ a : Fin m, x a = 1)
    (hz : ∀ a, ‖z a‖ = 1) (hnorm : ‖∑ a : Fin m, (x a : ℂ) * z a‖ = 1) :
    ∀ a b : Fin m, z a = z b := by
  let S : ℂ := ∑ a : Fin m, (x a : ℂ) * z a
  have hS : ‖S‖ = 1 := hnorm
  -- For every a, Re(conj S * z a) ≤ ‖S‖ * ‖z a‖ = 1, and ∑ x_a * Re(conj S * z a) = ‖S‖^2 = 1.
  have hle : ∀ a, (starRingEnd ℂ S * z a).re ≤ 1 := by
    intro a
    calc (starRingEnd ℂ S * z a).re
        ≤ ‖starRingEnd ℂ S * z a‖ := Complex.re_le_norm _
      _ = ‖S‖ * ‖z a‖ := by rw [norm_mul, Complex.norm_conj]
      _ = 1 := by rw [hS, hz a, mul_one]
  have hsum_re : ∑ a : Fin m, x a * (1 - (starRingEnd ℂ S * z a).re) = 0 := by
    have h1 : ∑ a : Fin m, x a * (starRingEnd ℂ S * z a).re = (starRingEnd ℂ S * S).re := by
      have hmul : starRingEnd ℂ S * S = ∑ a : Fin m, (x a : ℂ) * (starRingEnd ℂ S * z a) := by
        simp only [S, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hmul, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => by simp
    have hSS : (starRingEnd ℂ S * S).re = 1 := by
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, hS, one_pow]
    calc ∑ a : Fin m, x a * (1 - (starRingEnd ℂ S * z a).re)
        = (∑ a : Fin m, x a) - ∑ a : Fin m, x a * (starRingEnd ℂ S * z a).re := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      _ = 1 - 1 := by rw [hsum, h1, hSS]
      _ = 0 := sub_self 1
  have hterm0 : ∀ a, x a * (1 - (starRingEnd ℂ S * z a).re) = 0 := by
    intro a
    have hnonneg : ∀ b ∈ (Finset.univ : Finset (Fin m)),
        0 ≤ x b * (1 - (starRingEnd ℂ S * z b).re) := fun b _ =>
      mul_nonneg (le_of_lt (hx b)) (sub_nonneg.mpr (hle b))
    exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_re a (Finset.mem_univ a)
  have heqS : ∀ a, z a = S := by
    intro a
    have hre1 : (starRingEnd ℂ S * z a).re = 1 := by
      have := mul_eq_zero.mp (hterm0 a)
      rcases this with h0 | h0
      · exact absurd h0 (ne_of_gt (hx a))
      · linarith
    -- ‖z a - S‖^2 = ‖z a‖^2 + ‖S‖^2 - 2 Re(conj S * z a) = 1 + 1 - 2 = 0
    have hdiff : ‖z a - S‖ ^ 2 = 0 := by
      have hns := Complex.normSq_sub (z a) S
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hns
      have hre : (z a * starRingEnd ℂ S).re = 1 := by rw [mul_comm]; exact hre1
      rw [hz a, hS, hre] at hns
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
  intro a b
  rw [heqS a, heqS b]

/-- For unit complex numbers `z_a = e^{i θ_a}` with identical 4th powers `z_a^4 = z_b^4`,
each `z_a / z_0 ∈ {1, i, -1, -i}`, giving a corner label `j a ∈ ZMod 4`. -/
lemma fourth_power_eq_cases {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h4 : u ^ 4 = v ^ 4) :
    u = v ∨ u = Complex.I * v ∨ u = -v ∨ u = -Complex.I * v := by
  have hfac : (u - v) * (u + v) * (u - Complex.I * v) * (u + Complex.I * v) = 0 := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc (u - v) * (u + v) * (u - Complex.I * v) * (u + Complex.I * v)
        = (u ^ 2 - v ^ 2) * (u ^ 2 - Complex.I ^ 2 * v ^ 2) := by ring
      _ = (u ^ 2 - v ^ 2) * (u ^ 2 + v ^ 2) := by rw [hI2]; ring
      _ = u ^ 4 - v ^ 4 := by ring
      _ = 0 := sub_eq_zero.mpr h4
  rcases mul_eq_zero.mp hfac with h1 | h4'
  · rcases mul_eq_zero.mp h1 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1' | h2'
      · exact Or.inl (sub_eq_zero.mp h1')
      · exact Or.inr (Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h2')))
    · exact Or.inr (Or.inl (sub_eq_zero.mp h3))
  · exact Or.inr (Or.inr (Or.inr (by linear_combination h4')))

set_option maxHeartbeats 800000 in
/-- Every connected graph with `D4 = 0` at a local minimum of `kuramotoEnergy` is synchronized. -/
theorem square_states_sync {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u : ℝ} (hu : (1 / 2 : ℝ) < u)
    (hdeg : ∀ v : Fin n, u * n ≤ (G.degree v : ℝ) + 1)
    {θ : Fin n → ℝ} (hmin : IsLocalMinKuramoto G θ)
    (hD4 : (graphMacrostate hn G θ).D4 = 0) :
    ∀ a b : Fin n, Real.cos (θ a - θ b) = 1 := by
  -- 1. D4 = 0 implies ‖ρ_4‖ = 1, so all e^{4i θ_a} coincide.
  have hnorm4 : ‖(graphMacrostate hn G θ).rho 4‖ = 1 := by
    unfold Macrostate.D4 at hD4
    have h0 : 0 ≤ ‖(graphMacrostate hn G θ).rho 4‖ := norm_nonneg _
    nlinarith
  have heq4 : ∀ a b : Fin n,
      Complex.exp (Complex.I * (4 * θ a)) = Complex.exp (Complex.I * (4 * θ b)) := by
    have h := eq_of_norm_weighted_sum_unit
      (x := (graphMacrostate hn G θ).x)
      (z := fun a => Complex.exp (Complex.I * ((4 : ℝ) * θ a)))
      (graphMacrostate hn G θ).hx_pos
      (graphMacrostate hn G θ).hx_sum
      (fun a => by
        have h1 : Complex.I * ((4 : ℝ) * (θ a : ℂ)) = (((4 : ℝ) * θ a : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h1, Complex.norm_exp_ofReal_mul_I])
      (by simpa [Macrostate.rho, graphMacrostate] using hnorm4)
    intro a b; exact h a b
  -- 2. Fix a reference vertex a0 : Fin n and classify every vertex into j ∈ Fin 4 via e^{i(θ_a - θ_a0)} = i^j!
  let a0 : Fin n := ⟨0, by omega⟩
  let z : Fin n → ℂ := fun a => Complex.exp (Complex.I * (θ a - θ a0 : ℝ))
  have hz_norm : ∀ a, ‖z a‖ = 1 := fun a => by
    simp only [z]
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hz4 : ∀ a, z a ^ 4 = 1 := fun a => by
    simp only [z, ← Complex.exp_nat_mul]
    have hmul : (4 : ℕ) * (Complex.I * ((θ a - θ a0 : ℝ) : ℂ)) =
        Complex.I * (4 * θ a) - Complex.I * (4 * θ a0) := by push_cast; ring
    rw [hmul, Complex.exp_sub, heq4 a a0, div_self (Complex.exp_ne_zero _)]
  have hz_cases : ∀ a, z a = 1 ∨ z a = Complex.I ∨ z a = -1 ∨ z a = -Complex.I := fun a => by
    have hfac : (z a - 1) * (z a - Complex.I) * (z a + 1) * (z a + Complex.I) = 0 := by
      have h4 := hz4 a
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      have hexp : (z a - 1) * (z a - Complex.I) * (z a + 1) * (z a + Complex.I) =
          z a ^ 4 - 1 - (z a ^ 2 - 1) * (Complex.I ^ 2 + 1) := by ring
      rw [hexp, h4, hI]; ring
    rcases mul_eq_zero.mp hfac with h123 | h4
    · rcases mul_eq_zero.mp h123 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
      · exact Or.inr (Or.inr (Or.inl (by linear_combination h3)))
    · exact Or.inr (Or.inr (Or.inr (by linear_combination h4)))
  -- Define group label g : Fin n → Fin 4
  classical
  let g : Fin n → Fin 4 := fun a =>
    if z a = 1 then 0 else if z a = Complex.I then 1 else if z a = -1 then 2 else 3
  -- Express cos(θ_a - θ_b) and sin(θ_a - θ_b) from g a and g b!
  have htrig : ∀ a b : Fin n,
      Complex.exp (Complex.I * ((θ a - θ b : ℝ) : ℂ)) = z a * (z b)⁻¹ := fun a b => by
    simp only [z, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hz_val : ∀ a, z a =
      match g a with | 0 => 1 | 1 => Complex.I | 2 => -1 | 3 => -Complex.I := fun a => by
    rcases hz_cases a with h0 | h1 | h2 | h3
    · simp [g, h0]
    · have hne0 : Complex.I ≠ 1 := by intro h; have := congr_arg Complex.im h; simp at this
      simp [g, h1, hne0]
    · have hne0 : (-1 : ℂ) ≠ 1 := by norm_num
      have hne1 : (-1 : ℂ) ≠ Complex.I := by intro h; have := congr_arg Complex.im h; simp at this
      simp [g, h2, hne0, hne1]
    · have hne0 : (-Complex.I) ≠ 1 := by intro h; have := congr_arg Complex.im h; simp at this
      have hne1 : (-Complex.I) ≠ Complex.I := by intro h; have := congr_arg Complex.im h; simp at this; linarith
      have hne2 : (-Complex.I) ≠ -1 := by intro h; have := congr_arg Complex.im h; simp at this
      simp [g, h3, hne0, hne1, hne2]
  have hcos_sin : ∀ a b : Fin n,
      (Real.cos (θ a - θ b) = (z a * (z b)⁻¹).re) ∧
      (Real.sin (θ a - θ b) = (z a * (z b)⁻¹).im) := fun a b => by
    have h := htrig a b
    constructor
    · rw [← h, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    · rw [← h, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  -- Specific cos/sin values by group pair!
  have hcos_same : ∀ a b, g a = g b → Real.cos (θ a - θ b) = 1 ∧ Real.sin (θ a - θ b) = 0 := by
    intro a b hgab
    obtain ⟨hc, hs⟩ := hcos_sin a b
    rw [hz_val a, hz_val b, hgab] at hc hs
    generalize g b = gb at hc hs
    fin_cases gb <;> simp_all
  have hcos_opp : ∀ a b, ((g a).val + (g b).val = 2 ∧ g a ≠ g b) ∨ ((g a).val + (g b).val = 4 ∧ g a ≠ g b) →
      Real.cos (θ a - θ b) = -1 ∧ Real.sin (θ a - θ b) = 0 := by
    intro a b hopp
    obtain ⟨hc, hs⟩ := hcos_sin a b
    rw [hz_val a, hz_val b] at hc hs
    generalize g a = ga at hc hs hopp
    generalize g b = gb at hc hs hopp
    fin_cases ga <;> fin_cases gb <;> simp_all <;> norm_num
  have hcos_adj : ∀ a b,
      ((g a = 0 ∧ g b = 1) ∨ (g a = 1 ∧ g b = 2) ∨ (g a = 2 ∧ g b = 3) ∨ (g a = 3 ∧ g b = 0)) →
      Real.cos (θ a - θ b) = 0 ∧ Real.sin (θ a - θ b) = -1 := by
    intro a b hadj
    obtain ⟨hc, hs⟩ := hcos_sin a b
    rw [hz_val a, hz_val b] at hc hs
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] at hc hs <;> simp [hc, hs]
  -- 3. Linear stability gives ZERO opposite edges!
  have hLS := graph_local_min_to_macrostate hn G hdeg hmin
  let edgeCnt (i j : Fin 4) : ℝ :=
    ∑ a : Fin n, ∑ b : Fin n, if G.Adj a b ∧ g a = i ∧ g b = j then 1 else 0
  have hedgeCnt_symm : ∀ i j, edgeCnt i j = edgeCnt j i := fun i j => by
    unfold edgeCnt; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hiff : (G.Adj b a ∧ g b = i ∧ g a = j) ↔ (G.Adj a b ∧ g a = j ∧ g b = i) := by
      constructor <;> (rintro ⟨h1, h2, h3⟩; exact ⟨h1.symm, h3, h2⟩)
    simp [hiff]
  have hedgeCnt_nonneg : ∀ i j, 0 ≤ edgeCnt i j := fun i j =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by split_ifs <;> norm_num
  have hno_opp : edgeCnt 0 2 = 0 ∧ edgeCnt 1 3 = 0 := by
    have htest : ∀ i j : Fin 4,
        ((i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3)) → edgeCnt i j = 0 := by
      intro i j hij
      let f : Fin n → ℂ := fun a => if g a = i then 1 else 0
      have hQ := hLS.hhess f
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hQ_eq : (graphMacrostate hn G θ).hessQ f =
          (1 / n : ℝ) ^ 2 * (-2 * edgeCnt i j) := by
        unfold Macrostate.hessQ Macrostate.N graphMacrostate edgeCnt
        simp only [f]
        have hterm : ∀ a b : Fin n,
            (1 / n : ℝ) * (1 / n : ℝ) * (if a = b ∨ G.Adj a b then (1 : ℝ) else 0) *
              Real.cos (θ a - θ b) * ‖(if g a = i then (1 : ℂ) else 0) - (if g b = i then 1 else 0)‖ ^ 2 =
            (1 / n : ℝ) ^ 2 * (-(if G.Adj a b ∧ g a = i ∧ g b = j then (1 : ℝ) else 0) -
              (if G.Adj a b ∧ g a = j ∧ g b = i then (1 : ℝ) else 0)) := by
          intro a b
          by_cases hga : g a = i <;> by_cases hgb : g b = i
          · simp [hga, hgb]
            rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hga, hgb]
          · have hne : a ≠ b := fun h => hgb (h ▸ hga)
            by_cases hab : G.Adj a b
            · simp only [hne, hab, false_or, ↓reduceIte, hga, hgb, sub_zero, norm_one, one_pow, mul_one]
              rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · have hgb_cases : g b = 1 ∨ g b = 2 ∨ g b = 3 := by
                  generalize g b = gb at hgb ⊢; fin_cases gb <;> simp_all
                rcases hgb_cases with h1 | h2 | h3
                · have hc := (hcos_adj a b (Or.inl ⟨hga, h1⟩)).1
                  simp [hga, h1, hc]
                · have hc := (hcos_opp a b (Or.inl ⟨by simp [hga, h2], by simp [hga, h2]⟩)).1
                  simp [hga, h2, hc]; ring
                · have hc := (hcos_adj b a (Or.inr (Or.inr (Or.inr ⟨h3, hga⟩)))).1
                  have hc' : Real.cos (θ a - θ b) = 0 := by rw [← Real.cos_neg]; convert hc using 2; ring
                  simp [hga, h3, hc']
              · have hgb_cases : g b = 0 ∨ g b = 2 ∨ g b = 3 := by
                  generalize g b = gb at hgb ⊢; fin_cases gb <;> simp_all
                rcases hgb_cases with h0 | h2 | h3
                · have hc := (hcos_adj b a (Or.inl ⟨h0, hga⟩)).1
                  have hc' : Real.cos (θ a - θ b) = 0 := by rw [← Real.cos_neg]; convert hc using 2; ring
                  simp [hga, h0, hc']
                · have hc := (hcos_adj a b (Or.inr (Or.inl ⟨hga, h2⟩))).1
                  simp [hga, h2, hc]
                · have hc := (hcos_opp a b (Or.inr ⟨by simp [hga, h3], by simp [hga, h3]⟩)).1
                  simp [hga, h3, hc]; ring
            · simp [hne, hab]
          · have hne : a ≠ b := fun h => hga (h.symm ▸ hgb)
            by_cases hab : G.Adj a b
            · simp only [hne, hab, false_or, ↓reduceIte, hga, hgb, zero_sub, norm_neg, norm_one, one_pow, mul_one]
              rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · have hga_cases : g a = 1 ∨ g a = 2 ∨ g a = 3 := by
                  generalize g a = ga at hga ⊢; fin_cases ga <;> simp_all
                rcases hga_cases with h1 | h2 | h3
                · have hc := (hcos_adj b a (Or.inl ⟨hgb, h1⟩)).1
                  have hc' : Real.cos (θ a - θ b) = 0 := by rw [← Real.cos_neg]; convert hc using 2; ring
                  simp [hgb, h1, hc']
                · have hc := (hcos_opp a b (Or.inl ⟨by simp [hgb, h2], by simp [hgb, h2]⟩)).1
                  simp [hgb, h2, hc]; ring
                · have hc := (hcos_adj a b (Or.inr (Or.inr (Or.inr ⟨h3, hgb⟩)))).1
                  simp [hgb, h3, hc]
              · have hga_cases : g a = 0 ∨ g a = 2 ∨ g a = 3 := by
                  generalize g a = ga at hga ⊢; fin_cases ga <;> simp_all
                rcases hga_cases with h0 | h2 | h3
                · have hc := (hcos_adj a b (Or.inl ⟨h0, hgb⟩)).1
                  simp [hgb, h0, hc]
                · have hc := (hcos_adj b a (Or.inr (Or.inl ⟨hgb, h2⟩))).1
                  have hc' : Real.cos (θ a - θ b) = 0 := by rw [← Real.cos_neg]; convert hc using 2; ring
                  simp [hgb, h2, hc']
                · have hc := (hcos_opp a b (Or.inr ⟨by simp [hgb, h3], by simp [hgb, h3]⟩)).1
                  simp [hgb, h3, hc]; ring
            · simp [hne, hab]
          · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hga, hgb]
        simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
        have hs := hedgeCnt_symm j i
        unfold edgeCnt at hs
        rw [hs]; ring
      rw [hQ_eq] at hQ
      have hne0 : (0 : ℝ) < (1 / n : ℝ) ^ 2 := by positivity
      have hle0 : edgeCnt i j ≤ 0 := by nlinarith
      exact le_antisymm hle0 (hedgeCnt_nonneg i j)
    exact ⟨htest 0 2 (Or.inl ⟨rfl, rfl⟩), htest 1 3 (Or.inr ⟨rfl, rfl⟩)⟩
  -- 4. Equilibrium equates all four adjacent cut counts: e01 = e12 = e23 = e30 =: e!
  have heq_adj : edgeCnt 0 1 = edgeCnt 3 0 ∧ edgeCnt 1 2 = edgeCnt 0 1 ∧ edgeCnt 2 3 = edgeCnt 1 2 := by
    have hbal : ∀ i iprev inext : Fin 4,
        ((i = 0 ∧ iprev = 3 ∧ inext = 1) ∨ (i = 1 ∧ iprev = 0 ∧ inext = 2) ∨ (i = 2 ∧ iprev = 1 ∧ inext = 3)) →
        edgeCnt i inext = edgeCnt iprev i := by
      intro i iprev inext htriple
      -- Sum torque over a with g a = i:
      have hsum0 : ∑ a : Fin n, (if g a = i then (graphMacrostate hn G θ).torque a else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => by split_ifs; exact hLS.heq a; rfl
      have hrew : (∑ a : Fin n, if g a = i then (graphMacrostate hn G θ).torque a else 0) =
          (1 / n : ℝ) * (edgeCnt iprev i - edgeCnt i inext) := by
        unfold Macrostate.torque graphMacrostate edgeCnt
        have h1 : ∀ a : Fin n,
            (if g a = i then ∑ b : Fin n, (1 / n : ℝ) * (if a = b ∨ G.Adj a b then 1 else 0) * Real.sin (θ a - θ b) else 0) =
            (1 / n : ℝ) * ∑ b : Fin n,
              ((if G.Adj a b ∧ g a = i ∧ g b = iprev then (1 : ℝ) else 0) -
               (if G.Adj a b ∧ g a = i ∧ g b = inext then (1 : ℝ) else 0)) := by
          intro a
          by_cases hga : g a = i
          · simp only [hga, ↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases heq : a = b
            · subst heq; simp
            · by_cases hab : G.Adj a b
              · simp only [heq, hab, false_or, ↓reduceIte, true_and, mul_one]
                rcases htriple with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
                · rcases (show g b = 0 ∨ g b = 1 ∨ g b = 2 ∨ g b = 3 by generalize g b = gb; fin_cases gb <;> simp) with hgb | hgb | hgb | hgb
                  · have hs := (hcos_same a b (by simp [hga, hgb])).2; simp [hgb, hs]
                  · have hs := (hcos_adj a b (Or.inl ⟨hga, hgb⟩)).2; simp [hgb, hs]
                  · have hs := (hcos_opp a b (Or.inl ⟨by simp [hga, hgb], by simp [hga, hgb]⟩)).2; simp [hgb, hs]
                  · have hs := (hcos_adj b a (Or.inr (Or.inr (Or.inr ⟨hgb, hga⟩)))).2
                    have hs' : Real.sin (θ a - θ b) = 1 := by
                      have := Real.sin_neg (θ a - θ b); rw [show -(θ a - θ b) = θ b - θ a by ring] at this; linarith
                    simp [hgb, hs']
                · rcases (show g b = 0 ∨ g b = 1 ∨ g b = 2 ∨ g b = 3 by generalize g b = gb; fin_cases gb <;> simp) with hgb | hgb | hgb | hgb
                  · have hs := (hcos_adj b a (Or.inl ⟨hgb, hga⟩)).2
                    have hs' : Real.sin (θ a - θ b) = 1 := by
                      have := Real.sin_neg (θ a - θ b); rw [show -(θ a - θ b) = θ b - θ a by ring] at this; linarith
                    simp [hgb, hs']
                  · have hs := (hcos_same a b (by simp [hga, hgb])).2; simp [hgb, hs]
                  · have hs := (hcos_adj a b (Or.inr (Or.inl ⟨hga, hgb⟩))).2; simp [hgb, hs]
                  · have hs := (hcos_opp a b (Or.inr ⟨by simp [hga, hgb], by simp [hga, hgb]⟩)).2; simp [hgb, hs]
                · rcases (show g b = 0 ∨ g b = 1 ∨ g b = 2 ∨ g b = 3 by generalize g b = gb; fin_cases gb <;> simp) with hgb | hgb | hgb | hgb
                  · have hs := (hcos_opp a b (Or.inl ⟨by simp [hga, hgb], by simp [hga, hgb]⟩)).2; simp [hgb, hs]
                  · have hs := (hcos_adj b a (Or.inr (Or.inl ⟨hgb, hga⟩))).2
                    have hs' : Real.sin (θ a - θ b) = 1 := by
                      have := Real.sin_neg (θ a - θ b); rw [show -(θ a - θ b) = θ b - θ a by ring] at this; linarith
                    simp [hgb, hs']
                  · have hs := (hcos_same a b (by simp [hga, hgb])).2; simp [hgb, hs]
                  · have hs := (hcos_adj a b (Or.inr (Or.inr (Or.inl ⟨hga, hgb⟩)))).2; simp [hgb, hs]
              · simp [heq, hab]
          · simp [hga]
        simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib]
        have hs := hedgeCnt_symm iprev i
        unfold edgeCnt at hs
        rw [hs]
      rw [hrew] at hsum0
      have hn_pos : (0 : ℝ) < (1 / n : ℝ) := div_pos one_pos (Nat.cast_pos.mpr (by omega))
      rcases mul_eq_zero.mp hsum0 with h0 | h0
      · exact absurd h0 (ne_of_gt hn_pos)
      · linarith
    exact ⟨hbal 0 3 1 (Or.inl ⟨rfl, rfl, rfl⟩),
           hbal 1 0 2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)),
           hbal 2 1 3 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩
  -- 5. Cubic descent: shift V_0 by +t, V_1 by -t, V_2 and V_3 by 0!
  --    Energy change = e * (2 * sin t - sin(2t)) = 2 * e * sin t * (1 - cos t) < 0 for small t < 0 unless e = 0!
  have he0 : edgeCnt 0 1 = 0 := by
    by_contra hne
    have hepos : 0 < edgeCnt 0 1 := lt_of_le_of_ne (hedgeCnt_nonneg 0 1) (Ne.symm hne)
    obtain ⟨ε, hεpos, hloc⟩ := hmin
    let t : ℝ := -min (ε / 2) 1
    have ht_neg : t < 0 := by
      have : 0 < min (ε / 2) 1 := lt_min (half_pos hεpos) one_pos
      linarith
    have ht_gt_neg_pi : -Real.pi < t := by
      have h1 : -1 ≤ t := by simp only [t]; linarith [min_le_right (ε / 2) 1]
      linarith [Real.pi_gt_three]
    have htabs : |t| < ε := by
      rw [abs_of_neg ht_neg]
      simp only [t, neg_neg]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hεpos)
    let η : Fin n → ℝ := fun a => if g a = 0 then t else if g a = 1 then -t else 0
    have hη : ∀ a, |η a| < ε := fun a => by
      simp only [η]; split_ifs <;> simp [htabs, hεpos]
    have hge := hloc η hη
    -- Compute kuramotoEnergy G (θ + η) - kuramotoEnergy G θ = edgeCnt 0 1 * (2 * sin t - sin (2 * t))!
    have hno02 : ∀ a b, G.Adj a b → ¬(g a = 0 ∧ g b = 2) := by
      intro a b hab ⟨hga, hgb⟩
      have hle : (1 : ℝ) ≤ edgeCnt 0 2 := by
        unfold edgeCnt
        have h1 : (if G.Adj a b ∧ g a = 0 ∧ g b = 2 then (1 : ℝ) else 0) ≤
            ∑ b' : Fin n, if G.Adj a b' ∧ g a = 0 ∧ g b' = 2 then 1 else 0 :=
          Finset.single_le_sum (f := fun b' => if G.Adj a b' ∧ g a = 0 ∧ g b' = 2 then (1 : ℝ) else 0)
            (fun b' _ => by split_ifs <;> norm_num) (Finset.mem_univ b)
        have h2 : (∑ b' : Fin n, if G.Adj a b' ∧ g a = 0 ∧ g b' = 2 then (1 : ℝ) else 0) ≤
            ∑ a' : Fin n, ∑ b' : Fin n, if G.Adj a' b' ∧ g a' = 0 ∧ g b' = 2 then 1 else 0 :=
          Finset.single_le_sum (f := fun a' => ∑ b' : Fin n, if G.Adj a' b' ∧ g a' = 0 ∧ g b' = 2 then (1 : ℝ) else 0)
            (fun a' _ => Finset.sum_nonneg fun b' _ => by split_ifs <;> norm_num) (Finset.mem_univ a)
        rw [if_pos ⟨hab, hga, hgb⟩] at h1
        linarith
      linarith [hno_opp.1]
    have hno13 : ∀ a b, G.Adj a b → ¬(g a = 1 ∧ g b = 3) := by
      intro a b hab ⟨hga, hgb⟩
      have hle : (1 : ℝ) ≤ edgeCnt 1 3 := by
        unfold edgeCnt
        have h1 : (if G.Adj a b ∧ g a = 1 ∧ g b = 3 then (1 : ℝ) else 0) ≤
            ∑ b' : Fin n, if G.Adj a b' ∧ g a = 1 ∧ g b' = 3 then 1 else 0 :=
          Finset.single_le_sum (f := fun b' => if G.Adj a b' ∧ g a = 1 ∧ g b' = 3 then (1 : ℝ) else 0)
            (fun b' _ => by split_ifs <;> norm_num) (Finset.mem_univ b)
        have h2 : (∑ b' : Fin n, if G.Adj a b' ∧ g a = 1 ∧ g b' = 3 then (1 : ℝ) else 0) ≤
            ∑ a' : Fin n, ∑ b' : Fin n, if G.Adj a' b' ∧ g a' = 1 ∧ g b' = 3 then 1 else 0 :=
          Finset.single_le_sum (f := fun a' => ∑ b' : Fin n, if G.Adj a' b' ∧ g a' = 1 ∧ g b' = 3 then (1 : ℝ) else 0)
            (fun a' _ => Finset.sum_nonneg fun b' _ => by split_ifs <;> norm_num) (Finset.mem_univ a)
        rw [if_pos ⟨hab, hga, hgb⟩] at h1
        linarith
      linarith [hno_opp.2]
    have hdiff : kuramotoEnergy G (fun a => θ a + η a) - kuramotoEnergy G θ =
        edgeCnt 0 1 * (2 * Real.sin t - Real.sin (2 * t)) := by
      unfold kuramotoEnergy
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have hinner : ∀ a : Fin n,
          (∑ b : Fin n, if G.Adj a b then 1 - Real.cos (θ a + η a - (θ b + η b)) else 0) -
          (∑ b : Fin n, if G.Adj a b then 1 - Real.cos (θ a - θ b) else 0) =
          ∑ b : Fin n,
            ((if G.Adj a b ∧ (g a = 0 ∧ g b = 1 ∨ g a = 1 ∧ g b = 0) then -Real.sin (2 * t) else 0) +
             (if G.Adj a b ∧ (g a = 1 ∧ g b = 2 ∨ g a = 2 ∧ g b = 1) then Real.sin t else 0) +
             (if G.Adj a b ∧ (g a = 3 ∧ g b = 0 ∨ g a = 0 ∧ g b = 3) then Real.sin t else 0)) := by
        intro a
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hab : G.Adj a b
        · simp only [hab, ↓reduceIte, true_and]
          have hcos_shift : ∀ s : ℝ,
              Real.cos (θ a - θ b + s) =
              Real.cos (θ a - θ b) * Real.cos s - Real.sin (θ a - θ b) * Real.sin s :=
            fun s => Real.cos_add (θ a - θ b) s
          have harg : θ a + η a - (θ b + η b) = θ a - θ b + (η a - η b) := by ring
          rw [harg, hcos_shift (η a - η b)]
          have hga_all : g a = 0 ∨ g a = 1 ∨ g a = 2 ∨ g a = 3 := by generalize g a = ga; fin_cases ga <;> simp
          have hgb_all : g b = 0 ∨ g b = 1 ∨ g b = 2 ∨ g b = 3 := by generalize g b = gb; fin_cases gb <;> simp
          rcases hga_all with hga | hga | hga | hga <;> rcases hgb_all with hgb | hgb | hgb | hgb
          -- 16 cases (4 same, 4 opposite ruled out by hno02/hno13, 8 adjacent!)
          · simp [η, hga, hgb]
          · have h01 := hcos_adj a b (Or.inl ⟨hga, hgb⟩)
            simp [η, hga, hgb, h01.1, h01.2]; rw [show t + t = 2 * t by ring]
          · exact absurd ⟨hga, hgb⟩ (hno02 a b hab)
          · have h30 := hcos_adj b a (Or.inr (Or.inr (Or.inr ⟨hgb, hga⟩)))
            have hc : Real.cos (θ a - θ b) = 0 := by rw [← Real.cos_neg]; convert h30.1 using 2; ring
            have hs : Real.sin (θ a - θ b) = 1 := by
              have := Real.sin_neg (θ a - θ b); rw [show -(θ a - θ b) = θ b - θ a by ring] at this; linarith [h30.2]
            simp [η, hga, hgb, hc, hs]
          · have h01 := hcos_adj b a (Or.inl ⟨hgb, hga⟩)
            have hc : Real.cos (θ a - θ b) = 0 := by rw [← Real.cos_neg]; convert h01.1 using 2; ring
            have hs : Real.sin (θ a - θ b) = 1 := by
              have := Real.sin_neg (θ a - θ b); rw [show -(θ a - θ b) = θ b - θ a by ring] at this; linarith [h01.2]
            simp [η, hga, hgb, hc, hs]; rw [show -t - t = -(2 * t) by ring, Real.sin_neg]
          · simp [η, hga, hgb]
          · have h12 := hcos_adj a b (Or.inr (Or.inl ⟨hga, hgb⟩))
            simp [η, hga, hgb, h12.1, h12.2, Real.sin_neg]
          · exact absurd ⟨hga, hgb⟩ (hno13 a b hab)
          · exact absurd ⟨hgb, hga⟩ (hno02 b a hab.symm)
          · have h12 := hcos_adj b a (Or.inr (Or.inl ⟨hgb, hga⟩))
            have hc : Real.cos (θ a - θ b) = 0 := by rw [← Real.cos_neg]; convert h12.1 using 2; ring
            have hs : Real.sin (θ a - θ b) = 1 := by
              have := Real.sin_neg (θ a - θ b); rw [show -(θ a - θ b) = θ b - θ a by ring] at this; linarith [h12.2]
            simp [η, hga, hgb, hc, hs]
          · simp [η, hga, hgb]
          · simp [η, hga, hgb]
          · have h30 := hcos_adj a b (Or.inr (Or.inr (Or.inr ⟨hga, hgb⟩)))
            simp [η, hga, hgb, h30.1, h30.2, Real.sin_neg]
          · exact absurd ⟨hgb, hga⟩ (hno13 b a hab.symm)
          · simp [η, hga, hgb]
          · simp [η, hga, hgb]
        · simp [hab]
      simp_rw [hinner, Finset.sum_add_distrib]
      have hpair : ∀ (i j : Fin 4) (hij : i ≠ j) (c : ℝ),
          (∑ a : Fin n, ∑ b : Fin n, if G.Adj a b ∧ (g a = i ∧ g b = j ∨ g a = j ∧ g b = i) then c else 0) =
          2 * edgeCnt i j * c := by
        intro i j hij c
        have hsplit : ∀ a b : Fin n,
            (if G.Adj a b ∧ (g a = i ∧ g b = j ∨ g a = j ∧ g b = i) then c else 0) =
            (if G.Adj a b ∧ g a = i ∧ g b = j then 1 else 0) * c +
            (if G.Adj a b ∧ g a = j ∧ g b = i then 1 else 0) * c := by
          intro a b
          by_cases h1 : G.Adj a b ∧ g a = i ∧ g b = j
          · have h2 : ¬(G.Adj a b ∧ g a = j ∧ g b = i) := fun h => hij (h1.2.1.symm.trans h.2.1)
            have hcond : G.Adj a b ∧ (g a = i ∧ g b = j ∨ g a = j ∧ g b = i) := ⟨h1.1, Or.inl h1.2⟩
            rw [if_pos hcond, if_pos h1, if_neg h2]; ring
          · by_cases h2 : G.Adj a b ∧ g a = j ∧ g b = i
            · have hcond : G.Adj a b ∧ (g a = i ∧ g b = j ∨ g a = j ∧ g b = i) := ⟨h2.1, Or.inr h2.2⟩
              rw [if_pos hcond, if_neg h1, if_pos h2]; ring
            · have hcond : ¬(G.Adj a b ∧ (g a = i ∧ g b = j ∨ g a = j ∧ g b = i)) := by
                rintro ⟨hab, ⟨hi, hj⟩ | ⟨hj, hi⟩⟩
                · exact h1 ⟨hab, hi, hj⟩
                · exact h2 ⟨hab, hj, hi⟩
              rw [if_neg hcond, if_neg h1, if_neg h2]; ring
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
        have hs := hedgeCnt_symm j i
        unfold edgeCnt at hs ⊢
        rw [hs]; ring
      rw [hpair 0 1 (by decide), hpair 1 2 (by decide), hpair 3 0 (by decide)]
      rw [← heq_adj.1, heq_adj.2.1]
      ring
    -- Now 2 * sin t - sin(2t) = 2 * sin t * (1 - cos t) < 0 since t ∈ (-π, 0)!
    have hsin_neg : Real.sin t < 0 := by
      have h := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -t) (by linarith)
      rw [Real.sin_neg] at h; linarith
    have hcos_lt : Real.cos t < 1 := by
      have h1 : Real.cos (-t) < 1 := by
        have hpos : 0 < -t := by linarith
        have hltpi : -t < Real.pi := by linarith
        have hsinpos := Real.sin_pos_of_pos_of_lt_pi hpos hltpi
        have hsq := Real.sin_sq_add_cos_sq (-t)
        nlinarith [Real.cos_le_one (-t)]
      rwa [Real.cos_neg] at h1
    have h2t : 2 * Real.sin t - Real.sin (2 * t) = 2 * Real.sin t * (1 - Real.cos t) := by
      rw [Real.sin_two_mul]; ring
    have hstrict : edgeCnt 0 1 * (2 * Real.sin t - Real.sin (2 * t)) < 0 := by
      rw [h2t]
      have hprod : 2 * Real.sin t * (1 - Real.cos t) < 0 := by nlinarith
      exact mul_neg_of_pos_of_neg hepos hprod
    linarith
  -- 6. Hence EVERY edge joins vertices in the same group (g a = g b)!
  have hadj_same : ∀ a b : Fin n, G.Adj a b → g a = g b := by
    intro a b hab
    have hzero : ∀ i j : Fin 4, i ≠ j → edgeCnt i j = 0 := by
      have h02 : edgeCnt 0 2 = 0 := hno_opp.1
      have h20 : edgeCnt 2 0 = 0 := by rw [hedgeCnt_symm]; exact h02
      have h13 : edgeCnt 1 3 = 0 := hno_opp.2
      have h31 : edgeCnt 3 1 = 0 := by rw [hedgeCnt_symm]; exact h13
      have h30 : edgeCnt 3 0 = 0 := by linarith [heq_adj.1, he0]
      have h03 : edgeCnt 0 3 = 0 := by rw [hedgeCnt_symm]; exact h30
      have h10 : edgeCnt 1 0 = 0 := by rw [hedgeCnt_symm]; exact he0
      have h12 : edgeCnt 1 2 = 0 := by linarith [heq_adj.2.1, he0]
      have h21 : edgeCnt 2 1 = 0 := by rw [hedgeCnt_symm]; exact h12
      have h23 : edgeCnt 2 3 = 0 := by linarith [heq_adj.2.2, h12]
      have h32 : edgeCnt 3 2 = 0 := by rw [hedgeCnt_symm]; exact h23
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption
    by_contra hne
    have hle : (1 : ℝ) ≤ edgeCnt (g a) (g b) := by
      unfold edgeCnt
      have h1 : (if G.Adj a b ∧ g a = g a ∧ g b = g b then (1 : ℝ) else 0) ≤
          ∑ b' : Fin n, if G.Adj a b' ∧ g a = g a ∧ g b' = g b then 1 else 0 :=
        Finset.single_le_sum (f := fun b' => if G.Adj a b' ∧ g a = g a ∧ g b' = g b then (1 : ℝ) else 0)
          (fun b' _ => by split_ifs <;> norm_num) (Finset.mem_univ b)
      have h2 : (∑ b' : Fin n, if G.Adj a b' ∧ g a = g a ∧ g b' = g b then (1 : ℝ) else 0) ≤
          ∑ a' : Fin n, ∑ b' : Fin n, if G.Adj a' b' ∧ g a' = g a ∧ g b' = g b then 1 else 0 :=
        Finset.single_le_sum (f := fun a' => ∑ b' : Fin n, if G.Adj a' b' ∧ g a' = g a ∧ g b' = g b then (1 : ℝ) else 0)
          (fun a' _ => Finset.sum_nonneg fun b' _ => by split_ifs <;> norm_num) (Finset.mem_univ a)
      rw [if_pos ⟨hab, rfl, rfl⟩] at h1
      linarith
    linarith [hzero (g a) (g b) hne]
  -- 7. Since (G.degree v + 1) > n/2 for all v, every pair of vertices is either equal,
  --    adjacent, or shares a common neighbor! Hence g a = g b for all a, b, so cos(θ_a - θ_b) = 1!
  intro a b
  suffices hgab : g a = g b from (hcos_same a b hgab).1
  by_cases heq : a = b
  · subst heq; rfl
  by_cases hab : G.Adj a b
  · exact hadj_same a b hab
  -- Pigeonhole: closed neighborhoods of a and b have total cardinality > n, so they intersect!
  let Na : Finset (Fin n) := insert a (G.neighborFinset a)
  let Nb : Finset (Fin n) := insert b (G.neighborFinset b)
  have hca : (Na.card : ℝ) = (G.degree a : ℝ) + 1 := by
    have hnot : a ∉ G.neighborFinset a := by simp [SimpleGraph.mem_neighborFinset]
    have hcard : Na.card = G.degree a + 1 := by
      rw [show Na = insert a (G.neighborFinset a) from rfl, Finset.card_insert_of_notMem hnot,
        SimpleGraph.card_neighborFinset_eq_degree]
    exact_mod_cast hcard
  have hcb : (Nb.card : ℝ) = (G.degree b : ℝ) + 1 := by
    have hnot : b ∉ G.neighborFinset b := by simp [SimpleGraph.mem_neighborFinset]
    have hcard : Nb.card = G.degree b + 1 := by
      rw [show Nb = insert b (G.neighborFinset b) from rfl, Finset.card_insert_of_notMem hnot,
        SimpleGraph.card_neighborFinset_eq_degree]
    exact_mod_cast hcard
  have hgt : n < Na.card + Nb.card := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hda := hdeg a; have hdb := hdeg b
    have hr : (n : ℝ) < (Na.card : ℝ) + (Nb.card : ℝ) := by nlinarith
    exact_mod_cast hr
  have hle_u : (Na ∪ Nb).card ≤ n := by
    calc (Na ∪ Nb).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  have hne_inter : (Na ∩ Nb).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard := Finset.card_union_add_card_inter Na Nb
    rw [hemp, Finset.card_empty, add_zero] at hcard
    omega
  obtain ⟨c, hc⟩ := hne_inter
  obtain ⟨hc1, hc2⟩ := Finset.mem_inter.mp hc
  have hca' : g a = g c := by
    rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hc1
    rcases hc1 with rfl | h
    · rfl
    · exact hadj_same a c h
  have hcb' : g b = g c := by
    rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hc2
    rcases hc2 with rfl | h
    · rfl
    · exact hadj_same b c h
  exact hca'.trans hcb'.symm

end KuramotoSync.SquareStates
