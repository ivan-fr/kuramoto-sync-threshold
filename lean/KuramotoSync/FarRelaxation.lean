import KuramotoSync.OrderBounds
import Mathlib.Tactic

/-!
# Far-Region Fourier Moment Relaxation & Exact Integer Farkas Verifier

Proves the complete soundness of our strengthened Far-Region moment relaxation:
1. Canonical moment keys `MomentKey` (`X` and `N`), evaluation `evalKey`, boundedness `|evalKey| ≤ 1`,
   and canonicalization invariance (sorting, dropping `0`, conjugation/negation, edge swap).
2. Soundness of every constraint family for any `LinearlyStable u T` with `D4 ∈ [d_lo, d_hi]`
   and `‖ρ_1‖ ∈ [l_1, h_1]`, `‖ρ_2‖ ≤ h_2`:
   - Mass Gram, Symmetric/Antisymmetric Edge & Complement Gram
   - Phase, Degree, Diagonal, and Hessian `Q` Gram
   - `D_4`-lower-localized Edge, Complement, Hessian, Degree, and Diagonal blocks
   - Equilibrium equalities
   - Phase & Toeplitz localizers, Pairwise scalar localizer products, and Quartic `C3_sq`
3. Purely computable integer-scaled Farkas accumulator using a balanced BST on `MomentKey`
   (`checkFarCert : FarSpec → List FarBlock → Bool`) and master theorem `far_leaf_sound`:
   `checkFarCert spec blocks = true → False`!
-/

open scoped BigOperators
open Complex

namespace KuramotoSync.FarRelaxation

/-! ### 1. Canonical Moment Keys and Evaluation -/

/-- Canonical moment key:
- `X ms` represents `Re (∏_{k ∈ ms} ρ_k)` (with `ms = []` representing `1`),
- `N a b ms` represents `Re ((∑_{p,q} N_{pq} e^{i(a θ_p + b θ_q)}) * ∏_{k ∈ ms} ρ_k)`. -/
inductive MomentKey : Type
  | X (ms : List Int)
  | N (a b : Int) (ms : List Int)
  deriving DecidableEq, Repr

/-- Total lexicographic order on `List Int`. -/
def cmpIntList : List Int → List Int → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match compare x y with
    | .eq => cmpIntList xs ys
    | o => o

/-- Total order on `MomentKey` for balanced BST accumulation. -/
def cmpKey : MomentKey → MomentKey → Ordering
  | .X ms1, .X ms2 => cmpIntList ms1 ms2
  | .X _, .N _ _ _ => .lt
  | .N _ _ _, .X _ => .gt
  | .N a1 b1 ms1, .N a2 b2 ms2 =>
    match compare a1 a2 with
    | .eq => match compare b1 b2 with
      | .eq => cmpIntList ms1 ms2
      | o => o
    | o => o

/-- Insertion sort for tiny lists (length ≤ 4) — fast and trivially provable permutation! -/
def insInt (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insInt x ys

def sortInts : List Int → List Int
  | [] => []
  | x :: xs => insInt x (sortInts xs)

/-- Remove zeros and sort. -/
def normList (ms : List Int) : List Int :=
  sortInts (ms.filter (· != 0))

/-- Negate every element and sort. -/
def negList (ms : List Int) : List Int :=
  sortInts (ms.map (- ·))

def minIntList (l1 l2 : List Int) : List Int :=
  match cmpIntList l1 l2 with
  | .gt => l2
  | _ => l1

/-- Canonical `X` key (modulo permutation, zeros, and global negation). -/
def canonX (ms : List Int) : MomentKey :=
  let nz := normList ms
  match nz with
  | [] => .X []
  | _ => .X (minIntList nz (negList nz))

def cmpTriple (t1 t2 : Int × Int × List Int) : Ordering :=
  match compare t1.1 t2.1 with
  | .eq => match compare t1.2.1 t2.2.1 with
    | .eq => cmpIntList t1.2.2 t2.2.2
    | o => o
  | o => o

def minTriple (t1 t2 : Int × Int × List Int) : Int × Int × List Int :=
  match cmpTriple t1 t2 with
  | .gt => t2
  | _ => t1

/-- Canonical `N` key (modulo edge swap `(a, b) ↔ (b, a)`, permutation/zeros of `ms`, and global negation). -/
def canonN (a b : Int) (ms : List Int) : MomentKey :=
  let nz := normList ms
  let nzn := negList nz
  let c1 : Int × Int × List Int := (a, b, nz)
  let c2 : Int × Int × List Int := (b, a, nz)
  let c3 : Int × Int × List Int := (-a, -b, nzn)
  let c4 : Int × Int × List Int := (-b, -a, nzn)
  let best := minTriple (minTriple c1 c2) (minTriple c3 c4)
  .N best.1 best.2.1 best.2.2

section Eval

variable {m : ℕ} (T : Macrostate m)

/-- Product of complex order parameters `∏_{k ∈ ms} ρ_k`. -/
noncomputable def prodRho : List Int → ℂ
  | [] => 1
  | k :: ks => T.rho k * prodRho ks

/-- Complex edge Fourier moment `n_{a,b} = ∑_{p,q} N_{pq} e^{i(a θ_p + b θ_q)}`. -/
noncomputable def edgeMom (a b : Int) : ℂ :=
  ∑ p : Fin m, ∑ q : Fin m,
    (T.N p q : ℂ) * Complex.exp (Complex.I * ((a : ℝ) * T.θ p + (b : ℝ) * T.θ q))

/-- Real evaluation of a `MomentKey` on macrostate `T`. -/
noncomputable def evalKey : MomentKey → ℝ
  | .X ms => (prodRho T ms).re
  | .N a b ms => (edgeMom T a b * prodRho T ms).re

lemma evalKey_X_nil : evalKey T (.X []) = 1 := by
  simp [evalKey, prodRho]

lemma norm_prodRho_le_one : ∀ ms : List Int, ‖prodRho T ms‖ ≤ 1
  | [] => by simp [prodRho]
  | k :: ks => by
    simp only [prodRho, norm_mul]
    have h1 := T.norm_rho_le_one k
    have h2 := norm_prodRho_le_one ks
    have h0 : 0 ≤ ‖T.rho k‖ := norm_nonneg _
    have h0' : 0 ≤ ‖prodRho T ks‖ := norm_nonneg _
    nlinarith

lemma norm_edgeMom_le_one (a b : Int) : ‖edgeMom T a b‖ ≤ 1 := by
  unfold edgeMom
  calc ‖∑ p : Fin m, ∑ q : Fin m,
        (T.N p q : ℂ) * Complex.exp (Complex.I * ((a : ℝ) * T.θ p + (b : ℝ) * T.θ q))‖
      ≤ ∑ p : Fin m, ‖∑ q : Fin m,
        (T.N p q : ℂ) * Complex.exp (Complex.I * ((a : ℝ) * T.θ p + (b : ℝ) * T.θ q))‖ := norm_sum_le _ _
    _ ≤ ∑ p : Fin m, ∑ q : Fin m,
        ‖(T.N p q : ℂ) * Complex.exp (Complex.I * ((a : ℝ) * T.θ p + (b : ℝ) * T.θ q))‖ :=
        Finset.sum_le_sum fun p _ => norm_sum_le _ _
    _ = ∑ p : Fin m, ∑ q : Fin m, T.N p q := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (T.N_nonneg p q)]
        have h1 : Complex.I * ((a : ℝ) * (T.θ p : ℂ) + (b : ℝ) * (T.θ q : ℂ)) =
            (((a : ℝ) * T.θ p + (b : ℝ) * T.θ q : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [h1, Complex.norm_exp_ofReal_mul_I, mul_one]
    _ ≤ ∑ p : Fin m, ∑ q : Fin m, T.x p * T.x q :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => T.N_le_mul p q
    _ = 1 := by
        simp_rw [← Finset.mul_sum, T.hx_sum, mul_one, T.hx_sum]

lemma abs_evalKey_le_one (k : MomentKey) : |evalKey T k| ≤ 1 := by
  cases k with
  | X ms =>
    unfold evalKey
    exact le_trans (Complex.abs_re_le_norm _) (norm_prodRho_le_one T ms)
  | N a b ms =>
    unfold evalKey
    calc |(edgeMom T a b * prodRho T ms).re|
        ≤ ‖edgeMom T a b * prodRho T ms‖ := Complex.abs_re_le_norm _
      _ = ‖edgeMom T a b‖ * ‖prodRho T ms‖ := norm_mul _ _
      _ ≤ 1 * 1 := mul_le_mul (norm_edgeMom_le_one T a b) (norm_prodRho_le_one T ms)
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

lemma rho_zero : T.rho 0 = 1 := by
  unfold Macrostate.rho
  simp only [Int.cast_zero, zero_mul, mul_zero, Complex.exp_zero, mul_one]
  exact_mod_cast T.hx_sum

lemma rho_neg (k : Int) : T.rho (-k) = starRingEnd ℂ (T.rho k) := by
  unfold Macrostate.rho
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Int.cast_neg]
  ring

lemma edgeMom_symm (a b : Int) : edgeMom T b a = edgeMom T a b := by
  unfold edgeMom
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [T.N_symm q p]; congr 2; ring

lemma edgeMom_neg (a b : Int) : edgeMom T (-a) (-b) = starRingEnd ℂ (edgeMom T a b) := by
  unfold edgeMom
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, map_add, Complex.conj_I, Complex.conj_ofReal, Int.cast_neg]
  ring

lemma prodRho_insInt (x : Int) : ∀ ys : List Int, prodRho T (insInt x ys) = T.rho x * prodRho T ys
  | [] => by simp [insInt, prodRho]
  | y :: ys => by
    unfold insInt
    split_ifs
    · rfl
    · simp only [prodRho, prodRho_insInt x ys]; ring

lemma prodRho_sortInts : ∀ ms : List Int, prodRho T (sortInts ms) = prodRho T ms
  | [] => rfl
  | x :: xs => by simp only [sortInts, prodRho_insInt, prodRho_sortInts xs, prodRho]

lemma prodRho_filter_ne_zero : ∀ ms : List Int, prodRho T (ms.filter (· != 0)) = prodRho T ms
  | [] => rfl
  | x :: xs => by
    by_cases hx : x = 0
    · subst hx; simp [prodRho, rho_zero, prodRho_filter_ne_zero xs]
    · have hne : (x != 0) = true := by simp [hx]
      simp [List.filter, hne, prodRho, prodRho_filter_ne_zero xs]

lemma prodRho_normList (ms : List Int) : prodRho T (normList ms) = prodRho T ms := by
  unfold normList; rw [prodRho_sortInts, prodRho_filter_ne_zero]

lemma prodRho_map_neg : ∀ ms : List Int, prodRho T (ms.map (- ·)) = starRingEnd ℂ (prodRho T ms)
  | [] => by simp [prodRho]
  | x :: xs => by simp [prodRho, rho_neg, prodRho_map_neg xs]

lemma prodRho_negList (ms : List Int) : prodRho T (negList ms) = starRingEnd ℂ (prodRho T ms) := by
  unfold negList; rw [prodRho_sortInts, prodRho_map_neg]

lemma evalKey_canonX (ms : List Int) : evalKey T (canonX ms) = (prodRho T ms).re := by
  unfold canonX
  cases hnz : normList ms with
  | nil =>
    have h1 := prodRho_normList T ms
    rw [hnz] at h1
    simp [evalKey, ← h1]
  | cons x xs =>
    unfold minIntList
    split
    · simp only [evalKey, prodRho_negList, Complex.conj_re]
      rw [← hnz, prodRho_normList]
    · simp only [evalKey]
      rw [← hnz, prodRho_normList]

lemma evalKey_canonN (a b : Int) (ms : List Int) :
    evalKey T (canonN a b ms) = (edgeMom T a b * prodRho T ms).re := by
  unfold canonN
  have h1 : (edgeMom T a b * prodRho T (normList ms)).re = (edgeMom T a b * prodRho T ms).re := by
    rw [prodRho_normList]
  have h2 : (edgeMom T b a * prodRho T (normList ms)).re = (edgeMom T a b * prodRho T ms).re := by
    rw [edgeMom_symm, prodRho_normList]
  have h3 : (edgeMom T (-a) (-b) * prodRho T (negList (normList ms))).re = (edgeMom T a b * prodRho T ms).re := by
    rw [edgeMom_neg, prodRho_negList, prodRho_normList, ← map_mul, Complex.conj_re]
  have h4 : (edgeMom T (-b) (-a) * prodRho T (negList (normList ms))).re = (edgeMom T a b * prodRho T ms).re := by
    rw [edgeMom_symm, edgeMom_neg, prodRho_negList, prodRho_normList, ← map_mul, Complex.conj_re]
  -- minTriple always returns one of its two arguments
  have hmin : ∀ p q : Int × Int × List Int, minTriple p q = p ∨ minTriple p q = q := fun p q => by
    unfold minTriple; split <;> simp
  set c1 : Int × Int × List Int := (a, b, normList ms)
  set c2 : Int × Int × List Int := (b, a, normList ms)
  set c3 : Int × Int × List Int := (-a, -b, negList (normList ms))
  set c4 : Int × Int × List Int := (-b, -a, negList (normList ms))
  rcases hmin (minTriple c1 c2) (minTriple c3 c4) with hL | hR
  · rw [hL]
    rcases hmin c1 c2 with h | h <;> rw [h]
    · exact h1
    · exact h2
  · rw [hR]
    rcases hmin c3 c4 with h | h <;> rw [h]
    · exact h3
    · exact h4

end Eval

/-! ### 2. Balanced BST Integer Accumulator on `MomentKey` -/

/-- Simple BST mapping `MomentKey` to accumulated `Int` coefficients. -/
inductive KeyMap : Type
  | empty
  | node (k : MomentKey) (v : Int) (l r : KeyMap)

/-- Add `(k, dv)` to `KeyMap` (no-op if `dv = 0`). -/
def KeyMap.add (k : MomentKey) (dv : Int) : KeyMap → KeyMap
  | .empty => if dv == 0 then .empty else .node k dv .empty .empty
  | .node k0 v0 l r =>
    if dv == 0 then .node k0 v0 l r
    else match cmpKey k k0 with
      | .lt => .node k0 v0 (l.add k dv) r
      | .gt => .node k0 v0 l (r.add k dv)
      | .eq => .node k0 (v0 + dv) l r

/-- Total real value represented by a `KeyMap`: `∑_{(k, v)} v * evalKey T k`. -/
noncomputable def KeyMap.eval {m : ℕ} (T : Macrostate m) : KeyMap → ℝ
  | .empty => 0
  | .node k v l r => (v : ℝ) * evalKey T k + l.eval T + r.eval T

/-- Constant term `b_0` (entry at `.X []`) plus `∑_{k ≠ .X []} |v|`. -/
def KeyMap.farkasScore : KeyMap → Int
  | .empty => 0
  | .node k v l r =>
    (match k with
     | .X [] => v
     | _ => Int.ofNat v.natAbs) + l.farkasScore + r.farkasScore

lemma cmpKey_eq_iff (k1 k2 : MomentKey) : cmpKey k1 k2 = .eq → k1 = k2 := by
  have hlist : ∀ l1 l2 : List Int, cmpIntList l1 l2 = .eq → l1 = l2 := by
    intro l1
    induction l1 with
    | nil => intro l2 h; cases l2 <;> simp [cmpIntList] at h ⊢
    | cons x xs ih =>
      intro l2 h
      cases l2 with
      | nil => simp [cmpIntList] at h
      | cons y ys =>
        simp only [cmpIntList] at h
        split at h
        · rename_i heq
          have hxy : x = y := compare_eq_iff_eq.mp heq
          rw [hxy, ih ys h]
        · contradiction
  cases k1 <;> cases k2 <;> simp only [cmpKey]
  · intro h; rw [hlist _ _ h]
  · intro h; contradiction
  · intro h; contradiction
  · intro h
    split at h
    · rename_i ha
      split at h
      · rename_i hb
        rw [compare_eq_iff_eq.mp ha, compare_eq_iff_eq.mp hb, hlist _ _ h]
      · contradiction
    · contradiction

lemma KeyMap.eval_add {m : ℕ} (T : Macrostate m) (k : MomentKey) (dv : Int) (t : KeyMap) :
    (t.add k dv).eval T = t.eval T + (dv : ℝ) * evalKey T k := by
  induction t with
  | empty =>
    unfold KeyMap.add
    by_cases h0 : dv == 0
    · have hdv : dv = 0 := beq_iff_eq.mp h0
      simp [h0, hdv, KeyMap.eval]
    · simp [h0, KeyMap.eval]
  | node k0 v0 l r ihl ihr =>
    unfold KeyMap.add
    by_cases h0 : dv == 0
    · have hdv : dv = 0 := beq_iff_eq.mp h0
      simp [h0, hdv, KeyMap.eval]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      split
      · simp only [KeyMap.eval, ihl]; ring
      · simp only [KeyMap.eval, ihr]; ring
      · rename_i heq
        have hk : k = k0 := cmpKey_eq_iff k k0 heq
        subst hk
        simp only [KeyMap.eval, Int.cast_add]; ring

lemma KeyMap.eval_le_farkasScore {m : ℕ} (T : Macrostate m) (t : KeyMap) :
    t.eval T ≤ (t.farkasScore : ℝ) := by
  induction t with
  | empty => simp [KeyMap.eval, KeyMap.farkasScore]
  | node k v l r ihl ihr =>
    simp only [KeyMap.eval, KeyMap.farkasScore, Int.cast_add]
    have hhead : (v : ℝ) * evalKey T k ≤
        ((match k with | .X [] => v | _ => Int.ofNat v.natAbs : Int) : ℝ) := by
      cases k with
      | X ms =>
        cases ms with
        | nil => simp [evalKey_X_nil]
        | cons x xs =>
          have hb := abs_evalKey_le_one T (.X (x :: xs))
          have h1 : (v : ℝ) * evalKey T (.X (x :: xs)) ≤ |(v : ℝ)| := by
            calc (v : ℝ) * evalKey T (.X (x :: xs))
                ≤ |(v : ℝ) * evalKey T (.X (x :: xs))| := le_abs_self _
              _ = |(v : ℝ)| * |evalKey T (.X (x :: xs))| := abs_mul _ _
              _ ≤ |(v : ℝ)| * 1 := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
              _ = |(v : ℝ)| := mul_one _
          have hcast : ((Int.ofNat v.natAbs : Int) : ℝ) = |(v : ℝ)| := by
            simp [Int.cast_natAbs]
          simpa [hcast] using h1
      | N a b ms =>
        have hb := abs_evalKey_le_one T (.N a b ms)
        have h1 : (v : ℝ) * evalKey T (.N a b ms) ≤ |(v : ℝ)| := by
          calc (v : ℝ) * evalKey T (.N a b ms)
              ≤ |(v : ℝ) * evalKey T (.N a b ms)| := le_abs_self _
            _ = |(v : ℝ)| * |evalKey T (.N a b ms)| := abs_mul _ _
            _ ≤ |(v : ℝ)| * 1 := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
            _ = |(v : ℝ)| := mul_one _
        have hcast : ((Int.ofNat v.natAbs : Int) : ℝ) = |(v : ℝ)| := by
          simp [Int.cast_natAbs]
        simpa [hcast] using h1
    linarith

/-! ### 3. Far-Region Band Specification and Scalar Localizers -/

/-- Exact rational parameters of a Far-Region leaf rectangle `(d_lo, d_hi, l1, h1)` at threshold `u`.
All fractions are stored as numerator/denominator pairs (`den > 0`), cleared to one common integer
scale `S_base` for pure integer accumulation! -/
structure FarSpec where
  uNum : Int
  uDen : Nat
  dLoNum : Int
  dLoDen : Nat
  dHiNum : Int
  dHiDen : Nat
  l1Num : Int
  l1Den : Nat
  h1Num : Int
  h1Den : Nat
  h2Num : Int
  h2Den : Nat
  deriving Repr

/-- Exact real value of a `FarSpec` rational. -/
def qVal (num : Int) (den : Nat) : ℝ := (num : ℝ) / (den : ℝ)

/-- Validity predicate linking a `FarSpec` to a macrostate `T`. -/
structure ValidFarState {m : ℕ} (spec : FarSpec) (T : Macrostate m) : Prop where
  huDen : 0 < spec.uDen
  hdLoDen : 0 < spec.dLoDen
  hdHiDen : 0 < spec.dHiDen
  hl1Den : 0 < spec.l1Den
  hh1Den : 0 < spec.h1Den
  hh2Den : 0 < spec.h2Den
  hu_gt_half : (1 / 2 : ℝ) < qVal spec.uNum spec.uDen
  hLS : Macrostate.LinearlyStable (qVal spec.uNum spec.uDen) T
  hD4_pos : 0 < T.D4
  hD4_lo : qVal spec.dLoNum spec.dLoDen ≤ T.D4
  hD4_hi : T.D4 ≤ qVal spec.dHiNum spec.dHiDen
  hr1_lo : qVal spec.l1Num spec.l1Den ≤ ‖T.rho 1‖
  hr1_hi : ‖T.rho 1‖ ≤ qVal spec.h1Num spec.h1Den
  hr2_hi : ‖T.rho 2‖ ≤ qVal spec.h2Num spec.h2Den
  hl1_nn : 0 ≤ qVal spec.l1Num spec.l1Den
  hh1_nn : 0 ≤ qVal spec.h1Num spec.h1Den
  hh2_nn : 0 ≤ qVal spec.h2Num spec.h2Den

/-- The 6 scalar localizer types `S_loc(ρ) = b_0 + ∑_k w_k |ρ_k|^2 ≥ 0`. -/
inductive LocKind : Type
  | dLo  -- (1 - d_lo) - |ρ_4|^2 ≥ 0
  | dHi  -- |ρ_4|^2 - (1 - d_hi) ≥ 0
  | h1   -- h1^2 - |ρ_1|^2 ≥ 0
  | l1   -- |ρ_1|^2 - l1^2 ≥ 0
  | lin  -- B0 - 2 |ρ_1|^2 - A0 |ρ_2|^2 ≥ 0
  | h2   -- h2^2 - |ρ_2|^2 ≥ 0
  deriving DecidableEq, Repr

/-- Real value of a scalar localizer on macrostate `T`. -/
noncomputable def evalLoc {m : ℕ} (T : Macrostate m) (spec : FarSpec) : LocKind → ℝ
  | .dLo => (1 - qVal spec.dLoNum spec.dLoDen) - ‖T.rho 4‖ ^ 2
  | .dHi => ‖T.rho 4‖ ^ 2 - (1 - qVal spec.dHiNum spec.dHiDen)
  | .h1  => (qVal spec.h1Num spec.h1Den) ^ 2 - ‖T.rho 1‖ ^ 2
  | .l1  => ‖T.rho 1‖ ^ 2 - (qVal spec.l1Num spec.l1Den) ^ 2
  | .lin =>
      let a0 := 1 - qVal spec.uNum spec.uDen
      (16 * a0 ^ 2 - 1) - 2 * ‖T.rho 1‖ ^ 2 - (2 - 12 * a0 ^ 2) * ‖T.rho 2‖ ^ 2
  | .h2  => (qVal spec.h2Num spec.h2Den) ^ 2 - ‖T.rho 2‖ ^ 2

lemma evalLoc_nonneg {m : ℕ} {spec : FarSpec} {T : Macrostate m}
    (hV : ValidFarState spec T) (loc : LocKind) :
    0 ≤ evalLoc T spec loc := by
  cases loc with
  | dLo =>
    unfold evalLoc; unfold Macrostate.D4 at hV
    linarith [hV.hD4_lo]
  | dHi =>
    unfold evalLoc; unfold Macrostate.D4 at hV
    linarith [hV.hD4_hi]
  | h1 =>
    unfold evalLoc
    have := hV.hr1_hi
    have h0 := norm_nonneg (T.rho 1)
    nlinarith [hV.hh1_nn]
  | l1 =>
    unfold evalLoc
    have := hV.hr1_lo
    have h0 := norm_nonneg (T.rho 1)
    nlinarith [hV.hl1_nn]
  | lin =>
    unfold evalLoc
    have hlin := OrderBounds.linear_order_bound hV.hu_gt_half T hV.hLS hV.hD4_pos
    linarith
  | h2 =>
    unfold evalLoc
    have := hV.hr2_hi
    have h0 := norm_nonneg (T.rho 2)
    nlinarith [hV.hh2_nn]

/-- Exact norm-squared identity `‖ρ_k‖^2 = (prodRho T [k, -k]).re`. -/
lemma norm_rho_sq_eq_evalX {m : ℕ} (T : Macrostate m) (k : Int) :
    ‖T.rho k‖ ^ 2 = evalKey T (canonX [k, -k]) := by
  rw [evalKey_canonX]
  simp only [prodRho, mul_one, rho_neg, Complex.mul_conj', Complex.ofReal_re]

/-! ### 4. Typed Dual Blocks, Exact Integer Expansion, and Soundness Proofs -/

/-- Exact rational linear combination of `MomentKey`s stored as integer-scaled `(key, num)` with
denominator `den > 0`. To keep the inner kernel loop 100% pure `Int` with ZERO `Rat` GCDs,
each `FarBlock` carries its own positive rational scale factor cleared to a leaf-wide integer
denominator `D_leaf : Nat` (so every accumulated term has exact weight `1 / D_leaf`!). -/
structure ScaledSpec where
  spec : FarSpec
  D : Nat             -- common positive integer denominator clearing ALL rational coefficients
  hD : 0 < D
  -- Pre-scaled exact integers: `uS = D * u`, `dLoS = D * (1 - d_lo)`, etc.
  uS : Int
  dLoS : Int          -- D * (1 - d_lo)
  dHiS : Int          -- D * (-(1 - d_hi))
  h1SqS : Int         -- D * h1^2
  l1SqS : Int         -- D * (-l1^2)
  h2SqS : Int         -- D * h2^2
  A0S : Int           -- D * (2 - 12 * (1 - u)^2)
  B0S : Int           -- D * (16 * (1 - u)^2 - 1)
  c3_1S : Int         -- D * (4 - 8 * (1 - h2))

/-- Exact compatibility predicate checking that `ScaledSpec` integers equal `D * real_coeff`.
Proved once per leaf by `norm_num` (or pure integer arithmetic)! -/
structure ValidScaledSpec (ss : ScaledSpec) : Prop where
  hu : (ss.uS : ℝ) = (ss.D : ℝ) * qVal ss.spec.uNum ss.spec.uDen
  hdLo : (ss.dLoS : ℝ) = (ss.D : ℝ) * (1 - qVal ss.spec.dLoNum ss.spec.dLoDen)
  hdHi : (ss.dHiS : ℝ) = (ss.D : ℝ) * (-(1 - qVal ss.spec.dHiNum ss.spec.dHiDen))
  hh1 : (ss.h1SqS : ℝ) = (ss.D : ℝ) * (qVal ss.spec.h1Num ss.spec.h1Den) ^ 2
  hl1 : (ss.l1SqS : ℝ) = (ss.D : ℝ) * (-((qVal ss.spec.l1Num ss.spec.l1Den) ^ 2))
  hh2 : (ss.h2SqS : ℝ) = (ss.D : ℝ) * (qVal ss.spec.h2Num ss.spec.h2Den) ^ 2
  hA0 : (ss.A0S : ℝ) = (ss.D : ℝ) * (2 - 12 * (1 - qVal ss.spec.uNum ss.spec.uDen) ^ 2)
  hB0 : (ss.B0S : ℝ) = (ss.D : ℝ) * (16 * (1 - qVal ss.spec.uNum ss.spec.uDen) ^ 2 - 1)
  hc3 : (ss.c3_1S : ℝ) = (ss.D : ℝ) * (4 - 8 * (1 - qVal ss.spec.h2Num ss.spec.h2Den))

/-- Helper: integer representation `(b0, [(k, wk)])` of `D * evalLoc T spec loc`. -/
def locScaledTerms (ss : ScaledSpec) : LocKind → Int × List (Int × Int)
  | .dLo => (ss.dLoS, [(4, -(ss.D : Int))])
  | .dHi => (ss.dHiS, [(4, (ss.D : Int))])
  | .h1  => (ss.h1SqS, [(1, -(ss.D : Int))])
  | .l1  => (ss.l1SqS, [(1, (ss.D : Int))])
  | .lin => (ss.B0S, [(1, -2 * (ss.D : Int)), (2, -ss.A0S)])
  | .h2  => (ss.h2SqS, [(2, -(ss.D : Int))])

lemma locScaledTerms_eq {m : ℕ} (T : Macrostate m) {ss : ScaledSpec} (hSS : ValidScaledSpec ss)
    (loc : LocKind) :
    let (b0, ws) := locScaledTerms ss loc
    (b0 : ℝ) + (ws.map fun (k, wk) => (wk : ℝ) * ‖T.rho k‖ ^ 2).sum =
      (ss.D : ℝ) * evalLoc T ss.spec loc := by
  cases loc <;> simp [locScaledTerms, evalLoc, hSS.hdLo, hSS.hdHi, hSS.hh1, hSS.hl1, hSS.hB0, hSS.hA0, hSS.hh2] <;> ring

/-- Generic rank-1 sum-of-squares PSD matrix `Y = ∑_{(w, u)} w * (u u^T)` represented by
a list of `(w : Nat, u : List Int)` terms (so `Y ⪰ 0` by construction!). -/
abbrev Rank1Terms := List (Nat × List Int)

/-- Accumulate `c * u_j` into a row list (100% structural recursion, zero `getD`!). -/
def addRowProd (c : Int) : List Int → List Int → List Int
  | [], acc => acc
  | uj :: us, [] => (c * uj) :: addRowProd c us []
  | uj :: us, a :: acc => (a + c * uj) :: addRowProd c us acc

/-- Accumulate `w * (u_i * u_j)` (with off-diagonal factor `2`) into an upper-triangular
`List (List Int)` with zero indexing and skipping zero entries `u_i = 0`. -/
def addOuterUpper (w : Int) : List Int → List (List Int) → List (List Int)
  | [], acc => acc
  | ui :: us, [] =>
    if ui == 0 then [] :: addOuterUpper w us []
    else
      let wui := w * ui
      (wui * ui :: addRowProd (2 * wui) us []) :: addOuterUpper w us []
  | ui :: us, row :: rows =>
    if ui == 0 then row :: addOuterUpper w us rows
    else
      let wui := w * ui
      let row' := match row with
        | [] => wui * ui :: addRowProd (2 * wui) us []
        | a :: rest => (a + wui * ui) :: addRowProd (2 * wui) us rest
      row' :: addOuterUpper w us rows

/-- Build the upper-triangular sum `Y_{ij} = (1 if i=j else 2) * ∑_{(w,u)} w * u_i * u_j`. -/
def buildUpperTri (terms : Rank1Terms) : List (List Int) :=
  terms.foldl (fun acc (w, u) => addOuterUpper (w : Int) u acc) []

/-- Fold a single upper-triangle row starting at column `j`. -/
def foldUpperRow {α : Type} (n i j : Nat) (f : Nat → Nat → Int → α → α) :
    List Int → α → α
  | [], acc => acc
  | mult :: ms, acc =>
    if j < n then
      let acc' := if mult == 0 then acc else f i j mult acc
      foldUpperRow n i (j + 1) f ms acc'
    else acc

/-- Fold an upper-triangular `List (List Int)` starting at row `i`. -/
def foldUpperMat {α : Type} (n i : Nat) (f : Nat → Nat → Int → α → α) :
    List (List Int) → α → α
  | [], acc => acc
  | row :: rows, acc =>
    if i < n then
      foldUpperMat n (i + 1) f rows (foldUpperRow n i i f row acc)
    else acc

/-- Accumulate `Y_{ij} = ∑_{(w, u) ∈ terms} w * u_i * u_j` for upper-triangle pairs `i ≤ j`,
calling `f i j yij` with `yij = (if i = j then 1 else 2) * Y_{ij}`! -/
def foldUpperTri {α : Type} (n : Nat) (terms : Rank1Terms)
    (f : Nat → Nat → Int → α → α) (acc : α) : α :=
  foldUpperMat n 0 f (buildUpperTri terms) acc

/-- Exact list of typed Far-Region dual blocks whose sum is provably `≥ 0` (scaled by `2 * D^2`). -/
inductive FarBlock : Type
  | massGram (basis : List (Int × Int)) (terms : Rank1Terms)
  | edgeSymGram (isOdd : Bool) (basis : List (Int × Int × Int)) (terms : Rank1Terms)
  | compSymGram (isOdd : Bool) (basis : List (Int × Int × Int)) (terms : Rank1Terms)
  | phaseGram (basis : List (Int × Int)) (terms : Rank1Terms)
  | degGram (basis : List (Int × Int)) (terms : Rank1Terms)
  | diagGram (basis : List (Int × Int)) (terms : Rank1Terms)
  | hessGram (basis : List (Int × Int)) (terms : Rank1Terms)
  | dloEdgeSym (isOdd : Bool) (basis : List (Int × Int)) (terms : Rank1Terms)
  | dloCompSym (isOdd : Bool) (basis : List (Int × Int)) (terms : Rank1Terms)
  | dloHess1 (w : Nat) (k : Int)
  | dloDeg0 (w : Nat)
  | dloDiag0 (w : Nat)
  | toeplitzLoc (loc : LocKind) (n : Nat) (terms : Rank1Terms)
  | phaseLoc (w : Nat) (loc : LocKind) (j : Int)
  | pairLoc (w : Nat) (loc1 loc2 : LocKind)
  | quarticC3 (w : Nat)
  | eqBal (c : Int) (r s : Int)

/-- Helper sign `epsOf isOdd = if isOdd then -1 else 1`. -/
def epsOf (isOdd : Bool) : Int := if isOdd then -1 else 1

/-- Accumulate a single `FarBlock` into `KeyMap`, with uniform factor `2 * D^2` so EVERY
single block (including `pairLoc` and `dloDeg0`!) has pure exact `Int` coefficients! -/
def addFarBlock (ss : ScaledSpec) (blk : FarBlock) (mp : KeyMap) : KeyMap :=
  let D : Int := ss.D
  let D2 : Int := D * D
  let twoD2 : Int := 2 * D2
  match blk with
  | .massGram basis terms =>
    let arr := basis.toArray
    foldUpperTri arr.size terms (fun i j mult m =>
      let (a, b) := arr.getD i (0, 0)
      let (c, d) := arr.getD j (0, 0)
      m.add (canonX [-a, -b, c, d]) (twoD2 * mult)) mp
  | .edgeSymGram isOdd basis terms =>
    let eps := epsOf isOdd
    let arr := basis.toArray
    foldUpperTri arr.size terms (fun i j mult m =>
      let (a, b, r) := arr.getD i (0, 0, 0)
      let (c, d, s) := arr.getD j (0, 0, 0)
      let m := m.add (canonN (c - a) (d - b) [-r, s]) (D2 * mult)
      m.add (canonN (d - a) (c - b) [-r, s]) (D2 * eps * mult)) mp
  | .compSymGram isOdd basis terms =>
    let eps := epsOf isOdd
    let arr := basis.toArray
    foldUpperTri arr.size terms (fun i j mult m =>
      let (a, b, r) := arr.getD i (0, 0, 0)
      let (c, d, s) := arr.getD j (0, 0, 0)
      let m := m.add (canonX [c - a, d - b, -r, s]) (D2 * mult)
      let m := m.add (canonX [d - a, c - b, -r, s]) (D2 * eps * mult)
      let m := m.add (canonN (c - a) (d - b) [-r, s]) (-D2 * mult)
      m.add (canonN (d - a) (c - b) [-r, s]) (-D2 * eps * mult)) mp
  | .phaseGram basis terms =>
    let arr := basis.toArray
    foldUpperTri arr.size terms (fun i j mult m =>
      let (k, r) := arr.getD i (0, 0)
      let (l, s) := arr.getD j (0, 0)
      m.add (canonX [l - k, -r, s]) (twoD2 * mult)) mp
  | .degGram basis terms =>
    let arr := basis.toArray
    foldUpperTri arr.size terms (fun i j mult m =>
      let (k, r) := arr.getD i (0, 0)
      let (l, s) := arr.getD j (0, 0)
      let m := m.add (canonN (l - k) 0 [-r, s]) (twoD2 * mult)
      m.add (canonX [l - k, -r, s]) (-2 * D * ss.uS * mult)) mp
  | .diagGram basis terms =>
    let arr := basis.toArray
    foldUpperTri arr.size terms (fun i j mult m =>
      let (k, r) := arr.getD i (0, 0)
      let (l, s) := arr.getD j (0, 0)
      let m := m.add (canonN (l - k + 1) (-1) [-r, s]) (D2 * mult)
      m.add (canonN (l - k - 1) 1 [-r, s]) (D2 * mult)) mp
  | .hessGram basis terms =>
    let arr := basis.toArray
    foldUpperTri arr.size terms (fun i j mult m =>
      let (k, r) := arr.getD i (0, 0)
      let (l, s) := arr.getD j (0, 0)
      let m := m.add (canonN (l - k + 1) (-1) [-r, s]) (D2 * mult)
      let m := m.add (canonN (-k + 1) (l - 1) [-r, s]) (-D2 * mult)
      let m := m.add (canonN (l - k - 1) 1 [-r, s]) (D2 * mult)
      m.add (canonN (-k - 1) (l + 1) [-r, s]) (-D2 * mult)) mp
  | .dloEdgeSym isOdd basis terms =>
    let eps := epsOf isOdd
    let arr := basis.toArray
    foldUpperTri arr.size terms (fun i j mult m =>
      let (a, b) := arr.getD i (0, 0)
      let (c, d) := arr.getD j (0, 0)
      let b0 := ss.dLoS
      let m := m.add (canonN (c - a) (d - b) []) (D * b0 * mult)
      let m := m.add (canonN (d - a) (c - b) []) (D * eps * b0 * mult)
      let m := m.add (canonN (c - a) (d - b) [4, -4]) (-D2 * mult)
      m.add (canonN (d - a) (c - b) [4, -4]) (-D2 * eps * mult)) mp
  | .dloCompSym isOdd basis terms =>
    let eps := epsOf isOdd
    let arr := basis.toArray
    foldUpperTri arr.size terms (fun i j mult m =>
      let (a, b) := arr.getD i (0, 0)
      let (c, d) := arr.getD j (0, 0)
      let b0 := ss.dLoS
      let m := m.add (canonX [c - a, d - b]) (D * b0 * mult)
      let m := m.add (canonX [d - a, c - b]) (D * eps * b0 * mult)
      let m := m.add (canonN (c - a) (d - b) []) (-D * b0 * mult)
      let m := m.add (canonN (d - a) (c - b) []) (-D * eps * b0 * mult)
      let m := m.add (canonX [c - a, d - b, 4, -4]) (-D2 * mult)
      let m := m.add (canonX [d - a, c - b, 4, -4]) (-D2 * eps * mult)
      let m := m.add (canonN (c - a) (d - b) [4, -4]) (D2 * mult)
      m.add (canonN (d - a) (c - b) [4, -4]) (D2 * eps * mult)) mp
  | .dloHess1 w k =>
    let wi : Int := w
    let b0 := ss.dLoS
    let m := mp.add (canonN 1 (-1) []) (D * b0 * wi)
    let m := m.add (canonN (-k + 1) (k - 1) []) (-D * b0 * wi)
    let m := m.add (canonN (-1) 1 []) (D * b0 * wi)
    let m := m.add (canonN (-k - 1) (k + 1) []) (-D * b0 * wi)
    let m := m.add (canonN 1 (-1) [4, -4]) (-D2 * wi)
    let m := m.add (canonN (-k + 1) (k - 1) [4, -4]) (D2 * wi)
    let m := m.add (canonN (-1) 1 [4, -4]) (-D2 * wi)
    m.add (canonN (-k - 1) (k + 1) [4, -4]) (D2 * wi)
  | .dloDeg0 w =>
    let wi : Int := w
    let b0 := ss.dLoS
    let m := mp.add (canonN 0 0 []) (2 * D * b0 * wi)
    let m := m.add (.X []) (-2 * ss.uS * b0 * wi)
    let m := m.add (canonN 0 0 [4, -4]) (-twoD2 * wi)
    m.add (canonX [4, -4]) (2 * D * ss.uS * wi)
  | .dloDiag0 w =>
    let wi : Int := w
    let b0 := ss.dLoS
    let m := mp.add (canonN 1 (-1) []) (2 * D * b0 * wi)
    m.add (canonN 1 (-1) [4, -4]) (-twoD2 * wi)
  | .toeplitzLoc loc n terms =>
    let (b0, ws) := locScaledTerms ss loc
    foldUpperTri n terms (fun i j mult m =>
      let diff : Int := (j : Int) - (i : Int)
      let m := m.add (canonX [diff, -diff]) (2 * D * b0 * mult)
      ws.foldl (fun acc (k, wk) => acc.add (canonX [diff, -diff, k, -k]) (2 * D * wk * mult)) m) mp
  | .phaseLoc w loc j =>
    let wi : Int := w
    let (b0, ws) := locScaledTerms ss loc
    let m := mp.add (canonX [j, -j]) (2 * D * b0 * wi)
    ws.foldl (fun acc (k, wk) => acc.add (canonX [j, -j, k, -k]) (2 * D * wk * wi)) m
  | .pairLoc w loc1 loc2 =>
    let wi : Int := w
    let (b1, w1) := locScaledTerms ss loc1
    let (b2, w2) := locScaledTerms ss loc2
    let m := mp.add (.X []) (2 * b1 * b2 * wi)
    let m := w1.foldl (fun acc (m1, c1) => acc.add (canonX [m1, -m1]) (2 * c1 * b2 * wi)) m
    let m := w2.foldl (fun acc (m2, c2) => acc.add (canonX [m2, -m2]) (2 * b1 * c2 * wi)) m
    w1.foldl (fun acc (m1, c1) =>
      w2.foldl (fun acc2 (m2, c2) => acc2.add (canonX [m1, -m1, m2, -m2]) (2 * c1 * c2 * wi)) acc) m
  | .quarticC3 w =>
    let wi : Int := w
    let m := mp.add (.X []) (2 * D * ss.B0S * wi)
    let m := m.add (canonX [1, -1]) (2 * D * ss.c3_1S * wi)
    let m := m.add (canonX [2, -2]) (-4 * D2 * wi)
    let m := m.add (canonX [1, -1, 1, -1]) (-8 * D2 * wi)
    let m := m.add (canonX [1, -1, 2, -2]) (8 * D2 * wi)
    m.add (canonX [2, -2, 2, -2]) (-2 * D2 * wi)
  | .eqBal c r s =>
    let m_freq := -r - s
    let m := mp.add (canonN (m_freq + 1) (-1) [r, s]) (twoD2 * c)
    m.add (canonN (m_freq - 1) 1 [r, s]) (-twoD2 * c)

/-- Top-level computable boolean Farkas certificate checker for ONE Far-Region leaf! -/
def checkFarCert (ss : ScaledSpec) (blocks : List FarBlock) : Bool :=
  let finalMap := blocks.foldl (fun m blk => addFarBlock ss blk m) .empty
  finalMap.farkasScore < 0

/-! ### 4b. Pure GMP-Nat Bit-Packed Stream Decoder for Far Certificates -/

def unzigzag (z : Nat) : Int :=
  if z % 2 == 0 then Int.ofNat (z / 2) else Int.negSucc (z / 2)

/-- Unpack `k` 48-bit zigzagged signed integers from a `Nat` word (MSB-first in `w`). -/
def unpackWord48 : Nat → Nat → List Int → List Int
  | 0, _, acc => acc
  | k + 1, w, acc =>
    unpackWord48 k (w / 281474976710656) (unzigzag (w % 281474976710656) :: acc)

def unpackInts48 (chunks : List (Nat × Nat)) : List Int :=
  chunks.foldr (fun (k, w) acc => unpackWord48 k w acc) []

def locOfInt (x : Int) : LocKind :=
  if x == 0 then .dLo
  else if x == 1 then .dHi
  else if x == 2 then .h1
  else if x == 3 then .l1
  else if x == 4 then .lin
  else .h2

def takeIntsAux : Nat → List Int → List Int → List Int × List Int
  | 0, xs, acc => (acc.reverse, xs)
  | _ + 1, [], acc => (acc.reverse, [])
  | n + 1, x :: xs, acc => takeIntsAux n xs (x :: acc)

def takePairsAux : Nat → List Int → List (Int × Int) → List (Int × Int) × List Int
  | 0, xs, acc => (acc.reverse, xs)
  | n + 1, a :: b :: xs, acc => takePairsAux n xs ((a, b) :: acc)
  | _ + 1, _, acc => (acc.reverse, [])

def takeTriplesAux : Nat → List Int → List (Int × Int × Int) → List (Int × Int × Int) × List Int
  | 0, xs, acc => (acc.reverse, xs)
  | n + 1, a :: b :: r :: xs, acc => takeTriplesAux n xs ((a, b, r) :: acc)
  | _ + 1, _, acc => (acc.reverse, [])

def takeTermsAux (dim : Nat) : Nat → List Int → Rank1Terms → Rank1Terms × List Int
  | 0, xs, acc => (acc.reverse, xs)
  | n + 1, w :: xs, acc =>
    let (u, rest) := takeIntsAux dim xs []
    takeTermsAux dim n rest ((w.toNat, u) :: acc)
  | _ + 1, [], acc => (acc.reverse, [])

def decodeBlocksLoop (suSq : Nat) : Nat → List Int → List FarBlock → List FarBlock
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | fuel + 1, tag :: xs, acc =>
    if tag == 0 then
      match xs with
      | nb :: r1 =>
        let dim := nb.toNat
        let (bas, r2) := takePairsAux dim r1 []
        match r2 with
        | nt :: r3 =>
          let (ts, r4) := takeTermsAux dim nt.toNat r3 []
          decodeBlocksLoop suSq fuel r4 (.massGram bas ts :: acc)
        | [] => acc.reverse
      | [] => acc.reverse
    else if tag == 1 || tag == 2 then
      match xs with
      | odd :: nb :: r1 =>
        let dim := nb.toNat
        let (bas, r2) := takeTriplesAux dim r1 []
        match r2 with
        | nt :: r3 =>
          let (ts, r4) := takeTermsAux dim nt.toNat r3 []
          let blk := if tag == 1 then .edgeSymGram (odd != 0) bas ts else .compSymGram (odd != 0) bas ts
          decodeBlocksLoop suSq fuel r4 (blk :: acc)
        | [] => acc.reverse
      | _ => acc.reverse
    else if tag == 3 || tag == 4 || tag == 5 || tag == 6 then
      match xs with
      | nb :: r1 =>
        let dim := nb.toNat
        let (bas, r2) := takePairsAux dim r1 []
        match r2 with
        | nt :: r3 =>
          let (ts, r4) := takeTermsAux dim nt.toNat r3 []
          let blk :=
            if tag == 3 then .phaseGram bas ts
            else if tag == 4 then .degGram bas ts
            else if tag == 5 then .diagGram bas ts
            else .hessGram bas ts
          decodeBlocksLoop suSq fuel r4 (blk :: acc)
        | [] => acc.reverse
      | [] => acc.reverse
    else if tag == 7 || tag == 8 then
      match xs with
      | odd :: nb :: r1 =>
        let dim := nb.toNat
        let (bas, r2) := takePairsAux dim r1 []
        match r2 with
        | nt :: r3 =>
          let (ts, r4) := takeTermsAux dim nt.toNat r3 []
          let blk := if tag == 7 then .dloEdgeSym (odd != 0) bas ts else .dloCompSym (odd != 0) bas ts
          decodeBlocksLoop suSq fuel r4 (blk :: acc)
        | [] => acc.reverse
      | _ => acc.reverse
    else if tag == 9 then
      match xs with
      | w :: k :: r1 => decodeBlocksLoop suSq fuel r1 (.dloHess1 (w.toNat * suSq) k :: acc)
      | _ => acc.reverse
    else if tag == 10 then
      match xs with
      | w :: r1 => decodeBlocksLoop suSq fuel r1 (.dloDeg0 (w.toNat * suSq) :: acc)
      | _ => acc.reverse
    else if tag == 11 then
      match xs with
      | w :: r1 => decodeBlocksLoop suSq fuel r1 (.dloDiag0 (w.toNat * suSq) :: acc)
      | _ => acc.reverse
    else if tag == 12 then
      match xs with
      | loc :: n :: nt :: r1 =>
        let dim := n.toNat
        let (ts, r2) := takeTermsAux dim nt.toNat r1 []
        decodeBlocksLoop suSq fuel r2 (.toeplitzLoc (locOfInt loc) dim ts :: acc)
      | _ => acc.reverse
    else if tag == 13 then
      match xs with
      | w :: loc :: j :: r1 => decodeBlocksLoop suSq fuel r1 (.phaseLoc (w.toNat * suSq) (locOfInt loc) j :: acc)
      | _ => acc.reverse
    else if tag == 14 then
      match xs with
      | w :: l1 :: l2 :: r1 => decodeBlocksLoop suSq fuel r1 (.pairLoc (w.toNat * suSq) (locOfInt l1) (locOfInt l2) :: acc)
      | _ => acc.reverse
    else if tag == 15 then
      match xs with
      | w :: r1 => decodeBlocksLoop suSq fuel r1 (.quarticC3 (w.toNat * suSq) :: acc)
      | _ => acc.reverse
    else if tag == 16 then
      match xs with
      | c :: r :: s :: r1 => decodeBlocksLoop suSq fuel r1 (.eqBal (c * (suSq : Int)) r s :: acc)
      | _ => acc.reverse
    else acc.reverse

/-- Decode a 48-bit-packed `List (Nat × Nat)` Far certificate into `List FarBlock`.
Note: not in the trusted computing base — `far_leaf_sound` verifies the decoded blocks directly! -/
def decodeFarBlocks (su : Nat) (chunks : List (Nat × Nat)) : List FarBlock :=
  let xs := unpackInts48 chunks
  decodeBlocksLoop (su * su) (xs.length + 1) xs []

/-! ### 5. Soundness Proofs for Every Block Family -/

/-- Upper-triangle matrix entry lookup `(rows.getD i []).getD (j - i) 0`. -/
def matGet (rows : List (List Int)) (i j : Nat) : Int :=
  (rows.getD i []).getD (j - i) 0

lemma addRowProd_getD (c : Int) (us acc : List Int) (k : Nat) :
    (addRowProd c us acc).getD k 0 = acc.getD k 0 + c * us.getD k 0 := by
  induction us generalizing acc k with
  | nil => simp [addRowProd]
  | cons uj us ih =>
    cases acc with
    | nil =>
      cases k with
      | zero => simp [addRowProd]
      | succ k' => simp [addRowProd, ih]
    | cons a rest =>
      cases k with
      | zero => simp [addRowProd]
      | succ k' => simp [addRowProd, ih]

lemma addOuterUpper_getD (w : Int) (us : List Int) (acc : List (List Int)) (i j : Nat) (hij : i ≤ j) :
    matGet (addOuterUpper w us acc) i j =
      matGet acc i j + (if i = j then 1 else 2) * w * us.getD i 0 * us.getD j 0 := by
  induction us generalizing acc i j with
  | nil => simp [addOuterUpper, matGet]
  | cons ui us ih =>
    cases acc with
    | nil =>
      by_cases hui : ui == 0
      · have hui0 : ui = 0 := beq_iff_eq.mp hui
        cases i with
        | zero => simp [addOuterUpper, hui, hui0, matGet]
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            simp only [addOuterUpper, hui, ↓reduceIte, matGet, List.getD_cons_succ,
              Nat.succ_sub_succ_eq_sub, Nat.succ.injEq]
            simpa [matGet] using ih [] i' j' (by omega)
      · cases i with
        | zero =>
          cases j with
          | zero => simp [addOuterUpper, hui, matGet]; ring
          | succ j' =>
            simp only [addOuterUpper, hui, Bool.false_eq_true, ↓reduceIte, matGet,
              List.getD_cons_zero, Nat.sub_zero, List.getD_cons_succ, List.getD_nil,
              Nat.zero_ne_add_one, addRowProd_getD]
            ring
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            simp only [addOuterUpper, hui, Bool.false_eq_true, ↓reduceIte, matGet,
              List.getD_cons_succ, Nat.succ_sub_succ_eq_sub, Nat.succ.injEq]
            simpa [matGet] using ih [] i' j' (by omega)
    | cons row rows =>
      by_cases hui : ui == 0
      · have hui0 : ui = 0 := beq_iff_eq.mp hui
        cases i with
        | zero => simp [addOuterUpper, hui, hui0, matGet]
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            simp only [addOuterUpper, hui, ↓reduceIte, matGet, List.getD_cons_succ,
              Nat.succ_sub_succ_eq_sub, Nat.succ.injEq]
            simpa [matGet] using ih rows i' j' (by omega)
      · cases i with
        | zero =>
          cases j with
          | zero =>
            cases row with
            | nil => simp [addOuterUpper, hui, matGet]; ring
            | cons a rest => simp [addOuterUpper, hui, matGet]; ring
          | succ j' =>
            cases row with
            | nil =>
              simp only [addOuterUpper, hui, Bool.false_eq_true, ↓reduceIte, matGet,
                List.getD_cons_zero, Nat.sub_zero, List.getD_cons_succ, List.getD_nil,
                Nat.zero_ne_add_one, addRowProd_getD]
              ring
            | cons a rest =>
              simp only [addOuterUpper, hui, Bool.false_eq_true, ↓reduceIte, matGet,
                List.getD_cons_zero, Nat.sub_zero, List.getD_cons_succ,
                Nat.zero_ne_add_one, addRowProd_getD]
              ring
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            simp only [addOuterUpper, hui, Bool.false_eq_true, ↓reduceIte, matGet,
              List.getD_cons_succ, Nat.succ_sub_succ_eq_sub, Nat.succ.injEq]
            simpa [matGet] using ih rows i' j' (by omega)

lemma buildUpperTri_getD (terms : Rank1Terms) (i j : Nat) (hij : i ≤ j) :
    ((matGet (buildUpperTri terms) i j : Int) : ℝ) =
      (if i = j then (1 : ℝ) else 2) *
        (terms.map fun (w, u) =>
          (w : ℝ) * ((u.getD i 0 : Int) : ℝ) * ((u.getD j 0 : Int) : ℝ)).sum := by
  have hfold : ∀ (ts : Rank1Terms) (acc : List (List Int)),
      ((matGet (ts.foldl (fun a (w, u) => addOuterUpper (w : Int) u a) acc) i j : Int) : ℝ) =
      ((matGet acc i j : Int) : ℝ) +
        (if i = j then (1 : ℝ) else 2) *
          (ts.map fun (w, u) =>
            (w : ℝ) * ((u.getD i 0 : Int) : ℝ) * ((u.getD j 0 : Int) : ℝ)).sum := by
    intro ts
    induction ts with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      rcases hd with ⟨w, u⟩
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, addOuterUpper_getD _ _ _ i j hij]
      by_cases heq : i = j
      · simp [heq]; ring
      · simp [heq]; ring
  unfold buildUpperTri
  simpa [matGet] using hfold terms []

/-- Generic upper-triangle folding identity:
for ANY symmetric real matrix `M i j = M j i`, adding `mult * M i j` over `i ≤ j`
with `mult = (1 if i=j else 2) * ∑_{(w,u)} w * u_i * u_j` increases `eval` by
`∑_{(w,u)} w * ∑_{i,j} u_i * u_j * M i j`! -/
lemma foldUpperTri_eval {m : ℕ} (T : Macrostate m) (n : Nat) (terms : Rank1Terms)
    (M : Nat → Nat → ℝ) (hMsym : ∀ i j, M i j = M j i)
    (f : Nat → Nat → Int → KeyMap → KeyMap)
    (hf : ∀ i j mult mp, (f i j mult mp).eval T = mp.eval T + (mult : ℝ) * M i j)
    (mp : KeyMap) :
    (foldUpperTri n terms f mp).eval T =
      mp.eval T + (terms.map fun (w, u) =>
        (w : ℝ) * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          ((u.getD i 0 : Int) : ℝ) * ((u.getD j 0 : Int) : ℝ) * M i j).sum := by
  have hrow : ∀ (i : Nat) (row : List Int) (j : Nat) (hj : j ≤ n) (acc : KeyMap),
      (foldUpperRow n i j f row acc).eval T =
      acc.eval T + ∑ k ∈ Finset.Ico j n, ((row.getD (k - j) 0 : Int) : ℝ) * M i k := by
    intro i row
    induction row with
    | nil => intro j hj acc; simp [foldUpperRow]
    | cons mult ms ih =>
      intro j hj acc
      by_cases hlt : j < n
      · unfold foldUpperRow
        simp only [hlt, ↓reduceIte]
        rw [ih (j + 1) (by omega)]
        have hstep : ((if mult == 0 then acc else f i j mult acc)).eval T =
            acc.eval T + (mult : ℝ) * M i j := by
          by_cases hm0 : mult == 0
          · have hm0' : mult = 0 := beq_iff_eq.mp hm0
            simp [hm0, hm0']
          · simp [hm0, hf]
        rw [hstep, Finset.sum_eq_sum_Ico_succ_bot hlt]
        simp only [Nat.sub_self, List.getD_cons_zero]
        have htail : ∑ k ∈ Finset.Ico (j + 1) n, (((mult :: ms).getD (k - j) 0 : Int) : ℝ) * M i k =
            ∑ k ∈ Finset.Ico (j + 1) n, ((ms.getD (k - (j + 1)) 0 : Int) : ℝ) * M i k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkj : j + 1 ≤ k := (Finset.mem_Ico.mp hk).1
          have hsub : k - j = (k - (j + 1)) + 1 := by omega
          rw [hsub, List.getD_cons_succ]
        rw [htail]; ring
      · have hjn : j = n := by omega
        subst hjn
        simp [foldUpperRow]
  have hmat : ∀ (rows : List (List Int)) (i : Nat) (hi : i ≤ n) (acc : KeyMap),
      (foldUpperMat n i f rows acc).eval T =
      acc.eval T + ∑ r ∈ Finset.Ico i n, ∑ c ∈ Finset.Ico r n,
        (((rows.getD (r - i) []).getD (c - r) 0 : Int) : ℝ) * M r c := by
    intro rows
    induction rows with
    | nil => intro i hi acc; simp [foldUpperMat]
    | cons row rows ih =>
      intro i hi acc
      by_cases hlt : i < n
      · unfold foldUpperMat
        simp only [hlt, ↓reduceIte]
        rw [ih (i + 1) (by omega), hrow i row i (le_of_lt hlt) acc, Finset.sum_eq_sum_Ico_succ_bot hlt]
        simp only [Nat.sub_self, List.getD_cons_zero]
        have htail : ∑ r ∈ Finset.Ico (i + 1) n, ∑ c ∈ Finset.Ico r n,
              ((((row :: rows).getD (r - i) []).getD (c - r) 0 : Int) : ℝ) * M r c =
            ∑ r ∈ Finset.Ico (i + 1) n, ∑ c ∈ Finset.Ico r n,
              (((rows.getD (r - (i + 1)) []).getD (c - r) 0 : Int) : ℝ) * M r c := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hri : i + 1 ≤ r := (Finset.mem_Ico.mp hr).1
          have hsub : r - i = (r - (i + 1)) + 1 := by omega
          rw [hsub, List.getD_cons_succ]
        rw [htail]; ring
      · have hin : i = n := by omega
        subst hin
        simp [foldUpperMat]
  unfold foldUpperTri
  rw [hmat (buildUpperTri terms) 0 (Nat.zero_le n) mp]
  congr 1
  have hrew : (∑ i ∈ Finset.Ico 0 n, ∑ j ∈ Finset.Ico i n,
      ((((buildUpperTri terms).getD (i - 0) []).getD (j - i) 0 : Int) : ℝ) * M i j) =
      ∑ i ∈ Finset.Ico 0 n, ∑ j ∈ Finset.Ico i n,
        (if i = j then (1 : ℝ) else 2) *
        (terms.map fun (w, u) => (w : ℝ) * ((u.getD i 0 : Int) : ℝ) * ((u.getD j 0 : Int) : ℝ)).sum * M i j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≤ j := (Finset.mem_Ico.mp hj).1
    simp only [Nat.sub_zero]
    rw [show (((buildUpperTri terms).getD i []).getD (j - i) 0) = matGet (buildUpperTri terms) i j from rfl]
    rw [buildUpperTri_getD terms i j hij]
  rw [hrew]
  -- Swap sum over terms with upper-triangle sum and unfold symmetry M i j = M j i!
  have hsym_sum : ∀ (u : List Int),
      (∑ i ∈ Finset.Ico 0 n, ∑ j ∈ Finset.Ico i n,
        (if i = j then (1 : ℝ) else 2) * (((u.getD i 0 : Int) : ℝ) * ((u.getD j 0 : Int) : ℝ)) * M i j) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ((u.getD i 0 : Int) : ℝ) * ((u.getD j 0 : Int) : ℝ) * M i j := by
    intro u
    let g : Nat → Nat → ℝ := fun i j => ((u.getD i 0 : Int) : ℝ) * ((u.getD j 0 : Int) : ℝ) * M i j
    have hgsym : ∀ i j, g i j = g j i := fun i j => by simp only [g, hMsym i j]; ring
    have h1 : ∀ i ∈ Finset.range n,
        (∑ j ∈ Finset.Ico i n, (if i = j then (1 : ℝ) else 2) * g i j) =
        g i i + 2 * ∑ j ∈ Finset.Ico (i + 1) n, g i j := by
      intro i hi
      have hlt : i < n := Finset.mem_range.mp hi
      rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
      simp only [↓reduceIte, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : i ≠ j := by have := (Finset.mem_Ico.mp hj).1; omega
      simp [hne]
    have hlhs : (∑ i ∈ Finset.Ico 0 n, ∑ j ∈ Finset.Ico i n, (if i = j then (1 : ℝ) else 2) * g i j) =
        (∑ i ∈ Finset.range n, g i i) + 2 * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ico (i + 1) n, g i j := by
      rw [Nat.Ico_zero_eq_range]
      calc (∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ico i n, (if i = j then (1 : ℝ) else 2) * g i j)
          = ∑ i ∈ Finset.range n, (g i i + 2 * ∑ j ∈ Finset.Ico (i + 1) n, g i j) :=
            Finset.sum_congr rfl h1
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    -- Split range n × range n into i = j, i < j, j < i!
    have hrhs : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, g i j) =
        (∑ i ∈ Finset.range n, g i i) +
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ico (i + 1) n, g i j) +
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, g i j) := by
      have hrow : ∀ i ∈ Finset.range n,
          (∑ j ∈ Finset.range n, g i j) =
          g i i + (∑ j ∈ Finset.Ico (i + 1) n, g i j) + (∑ j ∈ Finset.range i, g i j) := by
        intro i hi
        have hlt : i < n := Finset.mem_range.mp hi
        have hsp1 := Finset.sum_range_add_sum_Ico (f := fun j => g i j) (le_of_lt hlt)
        rw [Finset.sum_eq_sum_Ico_succ_bot hlt] at hsp1
        linarith
      calc (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, g i j)
          = ∑ i ∈ Finset.range n, (g i i + (∑ j ∈ Finset.Ico (i + 1) n, g i j) + ∑ j ∈ Finset.range i, g i j) :=
            Finset.sum_congr rfl hrow
        _ = _ := by simp_rw [Finset.sum_add_distrib]
    have hlower : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, g i j) =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ico (i + 1) n, g i j := by
      -- Both equal ∑_{p ∈ (range n ×ˢ range n).filter (fun p => p.1 < p.2)} g p.1 p.2 (after swapping on LHS)
      have hL : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, g i j) =
          ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if j < i then g i j else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hlt : i < n := Finset.mem_range.mp hi
        rw [← Finset.sum_filter]
        congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      have hR : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ico (i + 1) n, g i j) =
          ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i < j then g i j else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter]
        congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hL, hR, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hgsym j i]
    linarith
  -- Induct on terms list to swap ∑_terms with ∑_{i,j}
  clear hloopI hloopJ hfold hf
  induction terms with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨w, u⟩
    simp only [List.map_cons, List.sum_cons]
    have hsplit : (∑ i ∈ Finset.Ico 0 n, ∑ j ∈ Finset.Ico i n,
        (if i = j then (1 : ℝ) else 2) *
          ((w : ℝ) * ((u.getD i 0 : Int) : ℝ) * ((u.getD j 0 : Int) : ℝ) +
            (tl.map fun x => (x.1 : ℝ) * ((x.2.getD i 0 : Int) : ℝ) * ((x.2.getD j 0 : Int) : ℝ)).sum) * M i j) =
        (w : ℝ) * (∑ i ∈ Finset.Ico 0 n, ∑ j ∈ Finset.Ico i n,
          (if i = j then (1 : ℝ) else 2) * (((u.getD i 0 : Int) : ℝ) * ((u.getD j 0 : Int) : ℝ)) * M i j) +
        (∑ i ∈ Finset.Ico 0 n, ∑ j ∈ Finset.Ico i n,
          (if i = j then (1 : ℝ) else 2) *
            (tl.map fun x => (x.1 : ℝ) * ((x.2.getD i 0 : Int) : ℝ) * ((x.2.getD j 0 : Int) : ℝ)).sum * M i j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, hsym_sum u, ih]

/-- Helper: `∑_i ∑_j u_i u_j (conj (z i) * z j).re = ‖∑_i u_i z_i‖^2 ≥ 0` for real `u_i`! -/
lemma gram_re_nonneg {n : Nat} (u : Nat → ℝ) (z : Nat → ℂ) :
    0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, u i * u j * (starRingEnd ℂ (z i) * z j).re := by
  have heq : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, u i * u j * (starRingEnd ℂ (z i) * z j).re) =
      ‖∑ i ∈ Finset.range n, (u i : ℂ) * z i‖ ^ 2 := by
    have hns : (‖∑ i ∈ Finset.range n, (u i : ℂ) * z i‖ ^ 2 : ℝ) =
        (starRingEnd ℂ (∑ i ∈ Finset.range n, (u i : ℂ) * z i) *
          (∑ j ∈ Finset.range n, (u j : ℂ) * z j)).re := by
      rw [mul_comm, Complex.mul_conj', Complex.ofReal_re]
    rw [hns, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Complex.conj_ofReal]
    have hmul : (u i : ℂ) * starRingEnd ℂ (z i) * ((u j : ℂ) * z j) =
        ((u i * u j : ℝ) : ℂ) * (starRingEnd ℂ (z i) * z j) := by push_cast; ring
    rw [hmul, Complex.re_ofReal_mul]
  rw [heq]; exact sq_nonneg _

/-- Helper: symmetry `(conj (z i) * z j).re = (conj (z j) * z i).re`. -/
lemma conj_mul_re_symm (z1 z2 : ℂ) :
    (starRingEnd ℂ z1 * z2).re = (starRingEnd ℂ z2 * z1).re := by
  have h : starRingEnd ℂ (starRingEnd ℂ z1 * z2) = starRingEnd ℂ z2 * z1 := by
    rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  rw [← h, Complex.conj_re]

/-- Helper: `∑_a ∑_b N_{ab} cos(θ_a - θ_b) = Re(n_{1, -1})`. -/
lemma diag_sum_eq_edgeMom {m : ℕ} (T : Macrostate m) :
    ∑ p : Fin m, T.x p * T.diagC p = (edgeMom T 1 (-1)).re := by
  unfold Macrostate.diagC edgeMom
  simp_rw [Finset.mul_sum]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold Macrostate.N
  have hexp : Complex.exp (Complex.I * (((1 : Int) : ℝ) * (T.θ p : ℂ) + ((-1 : Int) : ℝ) * (T.θ q : ℂ))) =
      Complex.exp (((T.θ p - T.θ q : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
  rw [hexp, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]; ring

/-- Helper: `(1/2) * Q(e^{i k θ}) = (1/2) * Re(n_{1,-1} - n_{-k+1, k-1} + n_{-1,1} - n_{-k-1, k+1})`. -/
lemma hessQ_single_mode {m : ℕ} (T : Macrostate m) (k : Int) :
    T.hessQ (fun p => Complex.exp (Complex.I * ((k : ℝ) * T.θ p))) =
      ((edgeMom T 1 (-1) - edgeMom T (-k + 1) (k - 1)) +
       (edgeMom T (-1) 1 - edgeMom T (-k - 1) (k + 1))).re := by
  unfold Macrostate.hessQ edgeMom
  have hcos : ∀ p q : Fin m,
      2 * Real.cos (T.θ p - T.θ q) *
        ‖Complex.exp (Complex.I * ((k : ℝ) * T.θ p)) - Complex.exp (Complex.I * ((k : ℝ) * T.θ q))‖ ^ 2 =
      ((Complex.exp (Complex.I * (T.θ p - T.θ q : ℝ)) + Complex.exp (Complex.I * (-(T.θ p - T.θ q) : ℝ))) *
        (2 - Complex.exp (Complex.I * ((k : ℝ) * (T.θ p - T.θ q))) -
             Complex.exp (Complex.I * (-(k : ℝ) * (T.θ p - T.θ q))))).re := by
    intro p q
    have hnorm : ‖Complex.exp (Complex.I * ((k : ℝ) * T.θ p)) - Complex.exp (Complex.I * ((k : ℝ) * T.θ q))‖ ^ 2 =
        2 - 2 * Real.cos ((k : ℝ) * (T.θ p - T.θ q)) := by
      have hns := Complex.normSq_sub (Complex.exp (Complex.I * ((k : ℝ) * T.θ p)))
        (Complex.exp (Complex.I * ((k : ℝ) * T.θ q)))
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hns
      have h1 : ‖Complex.exp (Complex.I * ((k : ℝ) * (T.θ p : ℂ)))‖ = 1 := by
        have : Complex.I * ((k : ℝ) * (T.θ p : ℂ)) = (((k : ℝ) * T.θ p : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      have h2 : ‖Complex.exp (Complex.I * ((k : ℝ) * (T.θ q : ℂ)))‖ = 1 := by
        have : Complex.I * ((k : ℝ) * (T.θ q : ℂ)) = (((k : ℝ) * T.θ q : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      have hre : (Complex.exp (Complex.I * ((k : ℝ) * (T.θ p : ℂ))) *
          starRingEnd ℂ (Complex.exp (Complex.I * ((k : ℝ) * (T.θ q : ℂ))))).re =
          Real.cos ((k : ℝ) * (T.θ p - T.θ q)) := by
        rw [← Complex.exp_conj]
        have hc : starRingEnd ℂ (Complex.I * ((k : ℝ) * (T.θ q : ℂ))) = -(Complex.I * ((k : ℝ) * (T.θ q : ℂ))) := by
          simp [map_mul, Complex.conj_I]
        rw [hc, ← Complex.exp_add]
        have harg : Complex.I * ((k : ℝ) * (T.θ p : ℂ)) + -(Complex.I * ((k : ℝ) * (T.θ q : ℂ))) =
            (((k : ℝ) * (T.θ p - T.θ q) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_mul_I]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
      rw [h1, h2, hre] at hns; linarith
    rw [hnorm]
    have he1 : Complex.exp (Complex.I * (T.θ p - T.θ q : ℝ)) + Complex.exp (Complex.I * (-(T.θ p - T.θ q) : ℝ)) =
        ((2 * Real.cos (T.θ p - T.θ q) : ℝ) : ℂ) := by
      have ha : Complex.I * ((T.θ p - T.θ q : ℝ) : ℂ) = ((T.θ p - T.θ q : ℝ) : ℂ) * Complex.I := mul_comm _ _
      have hb : Complex.I * ((-(T.θ p - T.θ q) : ℝ) : ℂ) = ((-(T.θ p - T.θ q) : ℝ) : ℂ) * Complex.I := mul_comm _ _
      rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I]
      apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Real.cos_neg, Real.sin_neg] <;> ring
    have he2 : 2 - Complex.exp (Complex.I * ((k : ℝ) * (T.θ p - T.θ q))) -
        Complex.exp (Complex.I * (-(k : ℝ) * (T.θ p - T.θ q))) =
        ((2 - 2 * Real.cos ((k : ℝ) * (T.θ p - T.θ q)) : ℝ) : ℂ) := by
      have ha : Complex.I * ((k : ℝ) * ((T.θ p : ℂ) - (T.θ q : ℂ))) = (((k : ℝ) * (T.θ p - T.θ q) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hb : Complex.I * (-(k : ℝ) * ((T.θ p : ℂ) - (T.θ q : ℂ))) = ((-((k : ℝ) * (T.θ p - T.θ q)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I]
      apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Real.cos_neg, Real.sin_neg] <;> ring
    rw [he1, he2, ← Complex.ofReal_mul, Complex.ofReal_re]
  -- Now match sums via symmetry N_{pq} = N_{qp} (which identifies (k+1,-k-1) with (-k-1,k+1), etc.)
  have h2 : 2 * ∑ p : Fin m, ∑ q : Fin m,
      T.N p q * Real.cos (T.θ p - T.θ q) *
        ‖Complex.exp (Complex.I * ((k : ℝ) * T.θ p)) - Complex.exp (Complex.I * ((k : ℝ) * T.θ q))‖ ^ 2 =
      2 * ((edgeMom T 1 (-1) - edgeMom T (-k + 1) (k - 1)) +
           (edgeMom T (-1) 1 - edgeMom T (-k - 1) (k + 1))).re := by
    have hsym_e : ∀ a b : Int, edgeMom T b a = edgeMom T a b := edgeMom_symm T
    -- Expand RHS into 4 sums and match term-by-term after symmetrizing!
    have hpair : (edgeMom T 1 (-1) - edgeMom T (-k + 1) (k - 1)) +
        (edgeMom T (-1) 1 - edgeMom T (-k - 1) (k + 1)) =
        (edgeMom T 1 (-1) + edgeMom T (-1) 1) -
        ((edgeMom T (-k + 1) (k - 1) + edgeMom T (k + 1) (-k - 1)) / 2 +
         (edgeMom T (-k - 1) (k + 1) + edgeMom T (k - 1) (-k + 1)) / 2) := by
      have hs1 : edgeMom T (k - 1) (-k + 1) = edgeMom T (-k + 1) (k - 1) := hsym_e (-k + 1) (k - 1)
      have hs2 : edgeMom T (k + 1) (-k - 1) = edgeMom T (-k - 1) (k + 1) := hsym_e (-k - 1) (k + 1)
      rw [hs1, hs2]; ring
    rw [hpair]
    have hlhs : 2 * ∑ p : Fin m, ∑ q : Fin m,
        T.N p q * Real.cos (T.θ p - T.θ q) *
          ‖Complex.exp (Complex.I * ((k : ℝ) * T.θ p)) - Complex.exp (Complex.I * ((k : ℝ) * T.θ q))‖ ^ 2 =
        (∑ p : Fin m, ∑ q : Fin m, (T.N p q : ℂ) *
          ((Complex.exp (Complex.I * (T.θ p - T.θ q : ℝ)) + Complex.exp (Complex.I * (-(T.θ p - T.θ q) : ℝ))) *
           (2 - Complex.exp (Complex.I * ((k : ℝ) * (T.θ p - T.θ q))) -
                Complex.exp (Complex.I * (-(k : ℝ) * (T.θ p - T.θ q)))))).re := by
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Complex.re_ofReal_mul, ← hcos p q]; ring
    rw [hlhs]
    have hmul2 : 2 * ((edgeMom T 1 (-1) + edgeMom T (-1) 1) -
        ((edgeMom T (-k + 1) (k - 1) + edgeMom T (k + 1) (-k - 1)) / 2 +
         (edgeMom T (-k - 1) (k + 1) + edgeMom T (k - 1) (-k + 1)) / 2)).re =
        (2 * (edgeMom T 1 (-1) + edgeMom T (-1) 1) -
         (edgeMom T (-k + 1) (k - 1) + edgeMom T (k + 1) (-k - 1) +
          edgeMom T (-k - 1) (k + 1) + edgeMom T (k - 1) (-k + 1))).re := by
      have : (2 : ℂ) * ((edgeMom T 1 (-1) + edgeMom T (-1) 1) -
          ((edgeMom T (-k + 1) (k - 1) + edgeMom T (k + 1) (-k - 1)) / 2 +
           (edgeMom T (-k - 1) (k + 1) + edgeMom T (k - 1) (-k + 1)) / 2)) =
          2 * (edgeMom T 1 (-1) + edgeMom T (-1) 1) -
          (edgeMom T (-k + 1) (k - 1) + edgeMom T (k + 1) (-k - 1) +
           edgeMom T (-k - 1) (k + 1) + edgeMom T (k - 1) (-k + 1)) := by ring
      rw [← this]; simp
    rw [hmul2]
    congr 1
    unfold edgeMom
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have e1 : Complex.exp (Complex.I * ((T.θ p : ℂ) - (T.θ q : ℂ))) *
        Complex.exp (Complex.I * ((k : ℝ) * ((T.θ p : ℂ) - (T.θ q : ℂ)))) =
        Complex.exp (Complex.I * ((((k + 1 : Int) : ℝ) * T.θ p) + (((-k - 1 : Int) : ℝ) * T.θ q))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp (Complex.I * ((T.θ p : ℂ) - (T.θ q : ℂ))) *
        Complex.exp (Complex.I * (-(k : ℝ) * ((T.θ p : ℂ) - (T.θ q : ℂ)))) =
        Complex.exp (Complex.I * ((((-k + 1 : Int) : ℝ) * T.θ p) + (((k - 1 : Int) : ℝ) * T.θ q))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e3 : Complex.exp (Complex.I * -((T.θ p : ℂ) - (T.θ q : ℂ))) *
        Complex.exp (Complex.I * ((k : ℝ) * ((T.θ p : ℂ) - (T.θ q : ℂ)))) =
        Complex.exp (Complex.I * ((((k - 1 : Int) : ℝ) * T.θ p) + (((-k + 1 : Int) : ℝ) * T.θ q))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e4 : Complex.exp (Complex.I * -((T.θ p : ℂ) - (T.θ q : ℂ))) *
        Complex.exp (Complex.I * (-(k : ℝ) * ((T.θ p : ℂ) - (T.θ q : ℂ)))) =
        Complex.exp (Complex.I * ((((-k - 1 : Int) : ℝ) * T.θ p) + (((k + 1 : Int) : ℝ) * T.θ q))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have ep : Complex.exp (Complex.I * ((T.θ p : ℂ) - (T.θ q : ℂ))) =
        Complex.exp (Complex.I * ((((1 : Int) : ℝ) * T.θ p) + (((-1 : Int) : ℝ) * T.θ q))) := by
      congr 1; push_cast; ring
    have em : Complex.exp (Complex.I * -((T.θ p : ℂ) - (T.θ q : ℂ))) =
        Complex.exp (Complex.I * ((((-1 : Int) : ℝ) * T.θ p) + (((1 : Int) : ℝ) * T.θ q))) := by
      congr 1; push_cast; ring
    calc (T.N p q : ℂ) * ((Complex.exp (Complex.I * ((T.θ p - T.θ q : ℝ) : ℂ)) +
            Complex.exp (Complex.I * ((-(T.θ p - T.θ q) : ℝ) : ℂ))) *
          (2 - Complex.exp (Complex.I * ((k : ℝ) * (T.θ p - T.θ q))) -
               Complex.exp (Complex.I * (-(k : ℝ) * (T.θ p - T.θ q)))))
        = (T.N p q : ℂ) * (2 * (Complex.exp (Complex.I * ((T.θ p : ℂ) - (T.θ q : ℂ))) +
            Complex.exp (Complex.I * -((T.θ p : ℂ) - (T.θ q : ℂ)))) -
          (Complex.exp (Complex.I * ((T.θ p : ℂ) - (T.θ q : ℂ))) *
            Complex.exp (Complex.I * ((k : ℝ) * ((T.θ p : ℂ) - (T.θ q : ℂ)))) +
           Complex.exp (Complex.I * ((T.θ p : ℂ) - (T.θ q : ℂ))) *
            Complex.exp (Complex.I * (-(k : ℝ) * ((T.θ p : ℂ) - (T.θ q : ℂ)))) +
           Complex.exp (Complex.I * -((T.θ p : ℂ) - (T.θ q : ℂ))) *
            Complex.exp (Complex.I * ((k : ℝ) * ((T.θ p : ℂ) - (T.θ q : ℂ)))) +
           Complex.exp (Complex.I * -((T.θ p : ℂ) - (T.θ q : ℂ))) *
            Complex.exp (Complex.I * (-(k : ℝ) * ((T.θ p : ℂ) - (T.θ q : ℂ)))))) := by push_cast; ring
      _ = _ := by rw [e1, e2, e3, e4, ep, em]; ring
  linarith

/-- Generic nonnegative weighted Gram matrix lemma:
if `0 ≤ c` and `∀ x, 0 ≤ w x`, then `∑_{i,j} u_i u_j (c * ∑_x w x * Re(conj(g x i) * g x j)) ≥ 0`. -/
lemma weighted_gram_nonneg {ι : Type*} [Fintype ι] {n : Nat} {c : ℝ} (hc : 0 ≤ c)
    (w : ι → ℝ) (hw : ∀ x, 0 ≤ w x) (g : ι → Nat → ℂ) (u : Nat → ℝ) :
    0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      u i * u j * (c * ∑ x : ι, w x * (starRingEnd ℂ (g x i) * g x j).re) := by
  have hrew : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      u i * u j * (c * ∑ x : ι, w x * (starRingEnd ℂ (g x i) * g x j).re)) =
      c * ∑ x : ι, w x * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        u i * u j * (starRingEnd ℂ (g x i) * g x j).re := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    -- Push sums inside and commute
    have h1 : ∀ i j : Nat,
        u i * u j * (c * ∑ x : ι, w x * (starRingEnd ℂ (g x i) * g x j).re) =
        ∑ x : ι, c * (w x * (u i * u j * (starRingEnd ℂ (g x i) * g x j).re)) := fun i j => by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hrew]
  exact mul_nonneg hc (Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (gram_re_nonneg u (g x)))

lemma weighted_gram_symm {ι : Type*} [Fintype ι] (c : ℝ) (w : ι → ℝ) (g : ι → Nat → ℂ) (i j : Nat) :
    (c * ∑ x : ι, w x * (starRingEnd ℂ (g x i) * g x j).re) =
    (c * ∑ x : ι, w x * (starRingEnd ℂ (g x j) * g x i).re) := by
  congr 1; refine Finset.sum_congr rfl fun x _ => by rw [conj_mul_re_symm]

/-- Helper: symmetrized edge feature `g(p,q) = (e^{i(a θ_p + b θ_q)} + ε e^{i(b θ_p + a θ_q)}) / 2 * ρ_r`
has Gram entry against symmetric weights `W(p,q) = W(q,p)` equal to
`(1/2) * Re((∑ W e^{i((c-a)θ_p + (d-b)θ_q)} + ε ∑ W e^{i((d-a)θ_p + (c-b)θ_q)}) * ρ_{-r} ρ_s)`. -/
lemma sym_edge_gram_entry {m : ℕ} (T : Macrostate m) (W : Fin m → Fin m → ℝ)
    (hWsym : ∀ p q, W p q = W q p) (isOdd : Bool) (a b r c d s : Int) :
    let eps : ℝ := (epsOf isOdd : ℝ)
    let f1 : Fin m × Fin m → ℂ := fun pq =>
      ((Complex.exp (Complex.I * ((a : ℝ) * T.θ pq.1 + (b : ℝ) * T.θ pq.2)) +
        (eps : ℂ) * Complex.exp (Complex.I * ((b : ℝ) * T.θ pq.1 + (a : ℝ) * T.θ pq.2))) / 2) * T.rho r
    let f2 : Fin m × Fin m → ℂ := fun pq =>
      ((Complex.exp (Complex.I * ((c : ℝ) * T.θ pq.1 + (d : ℝ) * T.θ pq.2)) +
        (eps : ℂ) * Complex.exp (Complex.I * ((d : ℝ) * T.θ pq.1 + (c : ℝ) * T.θ pq.2))) / 2) * T.rho s
    (∑ pq : Fin m × Fin m, W pq.1 pq.2 * (starRingEnd ℂ (f1 pq) * f2 pq).re) =
    (1 / 2 : ℝ) *
      (((∑ p : Fin m, ∑ q : Fin m, (W p q : ℂ) * Complex.exp (Complex.I * (((c - a : Int) : ℝ) * T.θ p + ((d - b : Int) : ℝ) * T.θ q))) *
        (T.rho (-r) * T.rho s)).re +
       eps * ((∑ p : Fin m, ∑ q : Fin m, (W p q : ℂ) * Complex.exp (Complex.I * (((d - a : Int) : ℝ) * T.θ p + ((c - b : Int) : ℝ) * T.θ q))) *
        (T.rho (-r) * T.rho s)).re) := by
  intro eps f1 f2
  have heps2 : (eps : ℂ) ^ 2 = 1 := by
    cases isOdd <;> simp [eps, epsOf]
  have heps_conj : starRingEnd ℂ (eps : ℂ) = (eps : ℂ) := Complex.conj_ofReal eps
  have hexp_mul : ∀ x1 y1 x2 y2 : Int, ∀ p q : Fin m,
      starRingEnd ℂ (Complex.exp (Complex.I * ((x1 : ℝ) * T.θ p + (y1 : ℝ) * T.θ q))) *
        Complex.exp (Complex.I * ((x2 : ℝ) * T.θ p + (y2 : ℝ) * T.θ q)) =
      Complex.exp (Complex.I * (((x2 - x1 : Int) : ℝ) * T.θ p + ((y2 - y1 : Int) : ℝ) * T.θ q)) := by
    intro x1 y1 x2 y2 p q
    rw [← Complex.exp_conj]
    have hc : starRingEnd ℂ (Complex.I * ((x1 : ℝ) * (T.θ p : ℂ) + (y1 : ℝ) * (T.θ q : ℂ))) =
        -(Complex.I * ((x1 : ℝ) * (T.θ p : ℂ) + (y1 : ℝ) * (T.θ q : ℂ))) := by
      simp [map_mul, map_add, Complex.conj_I, Complex.conj_ofReal]
    rw [hc, ← Complex.exp_add]; congr 1; push_cast; ring
  have hswap : ∀ x y : Int,
      (∑ p : Fin m, ∑ q : Fin m, (W p q : ℂ) * Complex.exp (Complex.I * ((x : ℝ) * T.θ p + (y : ℝ) * T.θ q))) =
      ∑ p : Fin m, ∑ q : Fin m, (W p q : ℂ) * Complex.exp (Complex.I * ((y : ℝ) * T.θ p + (x : ℝ) * T.θ q)) := by
    intro x y
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hWsym q p]; congr 2; ring
  -- Expand LHS over Fin m × Fin m as double sum
  rw [Fintype.sum_prod_type]
  have hpt : ∀ p q : Fin m,
      starRingEnd ℂ (f1 (p, q)) * f2 (p, q) =
      (1 / 4 : ℂ) *
        (Complex.exp (Complex.I * (((c - a : Int) : ℝ) * T.θ p + ((d - b : Int) : ℝ) * T.θ q)) +
         (eps : ℂ) * Complex.exp (Complex.I * (((d - a : Int) : ℝ) * T.θ p + ((c - b : Int) : ℝ) * T.θ q)) +
         (eps : ℂ) * Complex.exp (Complex.I * (((c - b : Int) : ℝ) * T.θ p + ((d - a : Int) : ℝ) * T.θ q)) +
         Complex.exp (Complex.I * (((d - b : Int) : ℝ) * T.θ p + ((c - a : Int) : ℝ) * T.θ q))) *
        (T.rho (-r) * T.rho s) := by
    intro p q
    simp only [f1, f2, map_mul, map_div₀, map_add, map_ofNat, heps_conj, ← rho_neg]
    have h1 := hexp_mul a b c d p q
    have h2 := hexp_mul a b d c p q
    have h3 := hexp_mul b a c d p q
    have h4 := hexp_mul b a d c p q
    linear_combination
      (1 / 4 : ℂ) * (T.rho (-r) * T.rho s) * h1 +
      (1 / 4 : ℂ) * (eps : ℂ) * (T.rho (-r) * T.rho s) * h2 +
      (1 / 4 : ℂ) * (eps : ℂ) * (T.rho (-r) * T.rho s) * h3 +
      (1 / 4 : ℂ) * (eps : ℂ) ^ 2 * (T.rho (-r) * T.rho s) * h4 +
      (1 / 4 : ℂ) * (Complex.exp (Complex.I * (((d - b : Int) : ℝ) * T.θ p + ((c - a : Int) : ℝ) * T.θ q))) *
        (T.rho (-r) * T.rho s) * heps2
  have hlhs_re : (∑ p : Fin m, ∑ q : Fin m, W p q * (starRingEnd ℂ (f1 (p, q)) * f2 (p, q)).re) =
      (∑ p : Fin m, ∑ q : Fin m, (W p q : ℂ) * (starRingEnd ℂ (f1 (p, q)) * f2 (p, q))).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ => by rw [Complex.re_ofReal_mul]
  rw [hlhs_re]
  simp_rw [hpt]
  -- Collect the 4 double sums and merge swapped pairs via hswap!
  have hsum4 : (∑ p : Fin m, ∑ q : Fin m, (W p q : ℂ) *
      ((1 / 4 : ℂ) *
        (Complex.exp (Complex.I * (((c - a : Int) : ℝ) * T.θ p + ((d - b : Int) : ℝ) * T.θ q)) +
         (eps : ℂ) * Complex.exp (Complex.I * (((d - a : Int) : ℝ) * T.θ p + ((c - b : Int) : ℝ) * T.θ q)) +
         (eps : ℂ) * Complex.exp (Complex.I * (((c - b : Int) : ℝ) * T.θ p + ((d - a : Int) : ℝ) * T.θ q)) +
         Complex.exp (Complex.I * (((d - b : Int) : ℝ) * T.θ p + ((c - a : Int) : ℝ) * T.θ q))) *
        (T.rho (-r) * T.rho s))) =
      ((1 / 2 : ℝ) : ℂ) *
        (((∑ p : Fin m, ∑ q : Fin m, (W p q : ℂ) * Complex.exp (Complex.I * (((c - a : Int) : ℝ) * T.θ p + ((d - b : Int) : ℝ) * T.θ q))) *
          (T.rho (-r) * T.rho s)) +
         (eps : ℂ) * ((∑ p : Fin m, ∑ q : Fin m, (W p q : ℂ) * Complex.exp (Complex.I * (((d - a : Int) : ℝ) * T.θ p + ((c - b : Int) : ℝ) * T.θ q))) *
          (T.rho (-r) * T.rho s))) := by
    have hs1 : (∑ p : Fin m, ∑ q : Fin m, (W p q : ℂ) *
        ((1 / 4 : ℂ) *
          (Complex.exp (Complex.I * (((c - a : Int) : ℝ) * T.θ p + ((d - b : Int) : ℝ) * T.θ q)) +
           (eps : ℂ) * Complex.exp (Complex.I * (((d - a : Int) : ℝ) * T.θ p + ((c - b : Int) : ℝ) * T.θ q)) +
           (eps : ℂ) * Complex.exp (Complex.I * (((c - b : Int) : ℝ) * T.θ p + ((d - a : Int) : ℝ) * T.θ q)) +
           Complex.exp (Complex.I * (((d - b : Int) : ℝ) * T.θ p + ((c - a : Int) : ℝ) * T.θ q))) *
          (T.rho (-r) * T.rho s))) =
        (1 / 4 : ℂ) *
          ((∑ p : Fin m, ∑ q : Fin m, (W p q : ℂ) * Complex.exp (Complex.I * (((c - a : Int) : ℝ) * T.θ p + ((d - b : Int) : ℝ) * T.θ q))) +
           (eps : ℂ) * (∑ p : Fin m, ∑ q : Fin m, (W p q : ℂ) * Complex.exp (Complex.I * (((d - a : Int) : ℝ) * T.θ p + ((c - b : Int) : ℝ) * T.θ q))) +
           (eps : ℂ) * (∑ p : Fin m, ∑ q : Fin m, (W p q : ℂ) * Complex.exp (Complex.I * (((c - b : Int) : ℝ) * T.θ p + ((d - a : Int) : ℝ) * T.θ q))) +
           (∑ p : Fin m, ∑ q : Fin m, (W p q : ℂ) * Complex.exp (Complex.I * (((d - b : Int) : ℝ) * T.θ p + ((c - a : Int) : ℝ) * T.θ q)))) *
          (T.rho (-r) * T.rho s) := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [hs1, hswap (d - b) (c - a), hswap (c - b) (d - a)]
    push_cast; ring
  rw [hsum4, Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul]

/-- Complete-pair Fourier product `∑_{p,q} x_p x_q e^{i(a θ_p + b θ_q)} = ρ_a * ρ_b`. -/
lemma sum_xx_exp_eq_rho_mul {m : ℕ} (T : Macrostate m) (a b : Int) :
    (∑ p : Fin m, ∑ q : Fin m, ((T.x p * T.x q : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((a : ℝ) * T.θ p + (b : ℝ) * T.θ q))) =
    T.rho a * T.rho b := by
  unfold Macrostate.rho
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hexp : Complex.exp (Complex.I * ((a : ℝ) * T.θ p + (b : ℝ) * T.θ q)) =
      Complex.exp (Complex.I * ((a : ℝ) * T.θ p)) * Complex.exp (Complex.I * ((b : ℝ) * T.θ q)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp]; push_cast; ring

/-- Helper: general Hessian `Q(∑ u_i g_i)` expansion! -/
lemma hessQ_linear_comb {m : ℕ} (T : Macrostate m) {n : Nat} (u : Nat → ℝ) (g : Nat → Fin m → ℂ) :
    T.hessQ (fun p => ∑ i ∈ Finset.range n, (u i : ℂ) * g i p) =
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, u i * u j *
      (∑ p : Fin m, ∑ q : Fin m, T.N p q * Real.cos (T.θ p - T.θ q) *
        (starRingEnd ℂ (g i p - g i q) * (g j p - g j q)).re) := by
  unfold Macrostate.hessQ
  have hpt : ∀ p q : Fin m,
      ‖(∑ i ∈ Finset.range n, (u i : ℂ) * g i p) - (∑ i ∈ Finset.range n, (u i : ℂ) * g i q)‖ ^ 2 =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, u i * u j *
        (starRingEnd ℂ (g i p - g i q) * (g j p - g j q)).re := by
    intro p q
    have hsub : (∑ i ∈ Finset.range n, (u i : ℂ) * g i p) - (∑ i ∈ Finset.range n, (u i : ℂ) * g i q) =
        ∑ i ∈ Finset.range n, (u i : ℂ) * (g i p - g i q) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsub]
    have hns : (‖∑ i ∈ Finset.range n, (u i : ℂ) * (g i p - g i q)‖ ^ 2 : ℝ) =
        (starRingEnd ℂ (∑ i ∈ Finset.range n, (u i : ℂ) * (g i p - g i q)) *
         (∑ j ∈ Finset.range n, (u j : ℂ) * (g j p - g j q))).re := by
      rw [mul_comm, Complex.mul_conj', Complex.ofReal_re]
    rw [hns, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Complex.conj_ofReal]
    have hm : (u i : ℂ) * starRingEnd ℂ (g i p - g i q) * ((u j : ℂ) * (g j p - g j q)) =
        ((u i * u j : ℝ) : ℂ) * (starRingEnd ℂ (g i p - g i q) * (g j p - g j q)) := by push_cast; ring
    rw [hm, Complex.re_ofReal_mul]
  simp_rw [hpt, Finset.mul_sum]
  -- Commute ∑_p ∑_q with ∑_i ∑_j
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext q
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext p
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => by ring

/-- Exact Fourier formula for the `(k, r), (l, s)` entry of the Hessian Gram matrix! -/
lemma hess_gram_entry {m : ℕ} (T : Macrostate m) (k r l s : Int) :
    (1 / 2 : ℝ) * (∑ p : Fin m, ∑ q : Fin m, T.N p q * Real.cos (T.θ p - T.θ q) *
      (starRingEnd ℂ (Complex.exp (Complex.I * ((k : ℝ) * T.θ p)) * T.rho r -
                      Complex.exp (Complex.I * ((k : ℝ) * T.θ q)) * T.rho r) *
       (Complex.exp (Complex.I * ((l : ℝ) * T.θ p)) * T.rho s -
        Complex.exp (Complex.I * ((l : ℝ) * T.θ q)) * T.rho s)).re) =
    (1 / 2 : ℝ) * (evalKey T (canonN (l - k + 1) (-1) [-r, s]) - evalKey T (canonN (-k + 1) (l - 1) [-r, s]) +
                   evalKey T (canonN (l - k - 1) 1 [-r, s]) - evalKey T (canonN (-k - 1) (l + 1) [-r, s])) := by
  simp only [evalKey_canonN, prodRho, mul_one]
  have hcos : ∀ p q : Fin m, (Real.cos (T.θ p - T.θ q) : ℂ) =
      (Complex.exp (Complex.I * (T.θ p - T.θ q : ℝ)) + Complex.exp (Complex.I * (-(T.θ p - T.θ q) : ℝ))) / 2 := by
    intro p q
    have ha : Complex.I * ((T.θ p - T.θ q : ℝ) : ℂ) = ((T.θ p - T.θ q : ℝ) : ℂ) * Complex.I := mul_comm _ _
    have hb : Complex.I * ((-(T.θ p - T.θ q) : ℝ) : ℂ) = ((-(T.θ p - T.θ q) : ℝ) : ℂ) * Complex.I := mul_comm _ _
    rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I]
    apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Real.cos_neg, Real.sin_neg] <;> ring
  have hmul_exp : ∀ a b : Int, ∀ t1 t2 : ℝ,
      starRingEnd ℂ (Complex.exp (Complex.I * ((a : ℝ) * t1))) * Complex.exp (Complex.I * ((b : ℝ) * t2)) =
      Complex.exp (Complex.I * (((-a : Int) : ℝ) * t1 + (b : ℝ) * t2)) := by
    intro a b t1 t2
    rw [← Complex.exp_conj]
    have hc : starRingEnd ℂ (Complex.I * ((a : ℝ) * (t1 : ℂ))) = -(Complex.I * ((a : ℝ) * (t1 : ℂ))) := by
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [hc, ← Complex.exp_add]; congr 1; push_cast; ring
  have hlhs_re : (∑ p : Fin m, ∑ q : Fin m, T.N p q * Real.cos (T.θ p - T.θ q) *
      (starRingEnd ℂ (Complex.exp (Complex.I * ((k : ℝ) * T.θ p)) * T.rho r -
                      Complex.exp (Complex.I * ((k : ℝ) * T.θ q)) * T.rho r) *
       (Complex.exp (Complex.I * ((l : ℝ) * T.θ p)) * T.rho s -
        Complex.exp (Complex.I * ((l : ℝ) * T.θ q)) * T.rho s)).re) =
      (∑ p : Fin m, ∑ q : Fin m, ((T.N p q : ℂ) * (Real.cos (T.θ p - T.θ q) : ℂ)) *
        (starRingEnd ℂ (Complex.exp (Complex.I * ((k : ℝ) * T.θ p)) * T.rho r -
                        Complex.exp (Complex.I * ((k : ℝ) * T.θ q)) * T.rho r) *
         (Complex.exp (Complex.I * ((l : ℝ) * T.θ p)) * T.rho s -
          Complex.exp (Complex.I * ((l : ℝ) * T.θ q)) * T.rho s))).re := by
    rw [Complex.re_sum]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.re_sum]; refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]
  rw [hlhs_re]
  congr 1
  -- Expand into 8 edgeMom terms and collapse 4 symmetric pairs via edgeMom_symm!
  have hsum_eq : (∑ p : Fin m, ∑ q : Fin m, ((T.N p q : ℂ) * (Real.cos (T.θ p - T.θ q) : ℂ)) *
        (starRingEnd ℂ (Complex.exp (Complex.I * ((k : ℝ) * T.θ p)) * T.rho r -
                        Complex.exp (Complex.I * ((k : ℝ) * T.θ q)) * T.rho r) *
         (Complex.exp (Complex.I * ((l : ℝ) * T.θ p)) * T.rho s -
          Complex.exp (Complex.I * ((l : ℝ) * T.θ q)) * T.rho s))) =
      (edgeMom T (l - k + 1) (-1) - edgeMom T (-k + 1) (l - 1) +
       edgeMom T (l - k - 1) 1 - edgeMom T (-k - 1) (l + 1)) * (T.rho (-r) * T.rho s) := by
    have h8 : (∑ p : Fin m, ∑ q : Fin m, ((T.N p q : ℂ) * (Real.cos (T.θ p - T.θ q) : ℂ)) *
          (starRingEnd ℂ (Complex.exp (Complex.I * ((k : ℝ) * T.θ p)) * T.rho r -
                          Complex.exp (Complex.I * ((k : ℝ) * T.θ q)) * T.rho r) *
           (Complex.exp (Complex.I * ((l : ℝ) * T.θ p)) * T.rho s -
            Complex.exp (Complex.I * ((l : ℝ) * T.θ q)) * T.rho s))) =
        (1 / 2 : ℂ) *
          ((edgeMom T (l - k + 1) (-1) - edgeMom T (-k + 1) (l - 1) - edgeMom T (l + 1) (-k - 1) + edgeMom T 1 (l - k - 1)) +
           (edgeMom T (l - k - 1) 1 - edgeMom T (-k - 1) (l + 1) - edgeMom T (l - 1) (-k + 1) + edgeMom T (-1) (l - k + 1))) *
          (T.rho (-r) * T.rho s) := by
      unfold edgeMom
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [hcos p q, map_sub, map_mul, map_mul, ← rho_neg]
      have hpp := hmul_exp k l (T.θ p) (T.θ p)
      have hpq := hmul_exp k l (T.θ p) (T.θ q)
      have hqp := hmul_exp k l (T.θ q) (T.θ p)
      have hqq := hmul_exp k l (T.θ q) (T.θ q)
      -- Combine with exp(±i(θ_p - θ_q))
      have combine : ∀ (v : Int) (x y : Int),
          Complex.exp (Complex.I * ((v : ℝ) * ((T.θ p : ℂ) - (T.θ q : ℂ)))) *
            Complex.exp (Complex.I * ((x : ℝ) * T.θ p + (y : ℝ) * T.θ q)) =
          Complex.exp (Complex.I * (((x + v : Int) : ℝ) * T.θ p + ((y - v : Int) : ℝ) * T.θ q)) := by
        intro v x y; rw [← Complex.exp_add]; congr 1; push_cast; ring
      have epp_p : Complex.exp (Complex.I * ((T.θ p - T.θ q : ℝ) : ℂ)) *
          (starRingEnd ℂ (Complex.exp (Complex.I * ((k : ℝ) * T.θ p))) * Complex.exp (Complex.I * ((l : ℝ) * T.θ p))) =
          Complex.exp (Complex.I * (((l - k + 1 : Int) : ℝ) * T.θ p + ((-1 : Int) : ℝ) * T.θ q)) := by
        rw [hpp, ← Complex.exp_add]; congr 1; push_cast; ring
      have epp_m : Complex.exp (Complex.I * ((-(T.θ p - T.θ q) : ℝ) : ℂ)) *
          (starRingEnd ℂ (Complex.exp (Complex.I * ((k : ℝ) * T.θ p))) * Complex.exp (Complex.I * ((l : ℝ) * T.θ p))) =
          Complex.exp (Complex.I * (((l - k - 1 : Int) : ℝ) * T.θ p + ((1 : Int) : ℝ) * T.θ q)) := by
        rw [hpp, ← Complex.exp_add]; congr 1; push_cast; ring
      have epq_p : Complex.exp (Complex.I * ((T.θ p - T.θ q : ℝ) : ℂ)) *
          (starRingEnd ℂ (Complex.exp (Complex.I * ((k : ℝ) * T.θ p))) * Complex.exp (Complex.I * ((l : ℝ) * T.θ q))) =
          Complex.exp (Complex.I * (((-k + 1 : Int) : ℝ) * T.θ p + ((l - 1 : Int) : ℝ) * T.θ q)) := by
        rw [hpq, ← Complex.exp_add]; congr 1; push_cast; ring
      have epq_m : Complex.exp (Complex.I * ((-(T.θ p - T.θ q) : ℝ) : ℂ)) *
          (starRingEnd ℂ (Complex.exp (Complex.I * ((k : ℝ) * T.θ p))) * Complex.exp (Complex.I * ((l : ℝ) * T.θ q))) =
          Complex.exp (Complex.I * (((-k - 1 : Int) : ℝ) * T.θ p + ((l + 1 : Int) : ℝ) * T.θ q)) := by
        rw [hpq, ← Complex.exp_add]; congr 1; push_cast; ring
      have eqp_p : Complex.exp (Complex.I * ((T.θ p - T.θ q : ℝ) : ℂ)) *
          (starRingEnd ℂ (Complex.exp (Complex.I * ((k : ℝ) * T.θ q))) * Complex.exp (Complex.I * ((l : ℝ) * T.θ p))) =
          Complex.exp (Complex.I * (((l + 1 : Int) : ℝ) * T.θ p + ((-k - 1 : Int) : ℝ) * T.θ q)) := by
        rw [hqp, ← Complex.exp_add]; congr 1; push_cast; ring
      have eqp_m : Complex.exp (Complex.I * ((-(T.θ p - T.θ q) : ℝ) : ℂ)) *
          (starRingEnd ℂ (Complex.exp (Complex.I * ((k : ℝ) * T.θ q))) * Complex.exp (Complex.I * ((l : ℝ) * T.θ p))) =
          Complex.exp (Complex.I * (((l - 1 : Int) : ℝ) * T.θ p + ((-k + 1 : Int) : ℝ) * T.θ q)) := by
        rw [hqp, ← Complex.exp_add]; congr 1; push_cast; ring
      have eqq_p : Complex.exp (Complex.I * ((T.θ p - T.θ q : ℝ) : ℂ)) *
          (starRingEnd ℂ (Complex.exp (Complex.I * ((k : ℝ) * T.θ q))) * Complex.exp (Complex.I * ((l : ℝ) * T.θ q))) =
          Complex.exp (Complex.I * (((1 : Int) : ℝ) * T.θ p + ((l - k - 1 : Int) : ℝ) * T.θ q)) := by
        rw [hqq, ← Complex.exp_add]; congr 1; push_cast; ring
      have eqq_m : Complex.exp (Complex.I * ((-(T.θ p - T.θ q) : ℝ) : ℂ)) *
          (starRingEnd ℂ (Complex.exp (Complex.I * ((k : ℝ) * T.θ q))) * Complex.exp (Complex.I * ((l : ℝ) * T.θ q))) =
          Complex.exp (Complex.I * (((-1 : Int) : ℝ) * T.θ p + ((l - k + 1 : Int) : ℝ) * T.θ q)) := by
        rw [hqq, ← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination
        (1 / 2 : ℂ) * (T.N p q : ℂ) * (T.rho (-r) * T.rho s) *
          (epp_p - epq_p - eqp_p + eqq_p + epp_m - epq_m - eqp_m + eqq_m)
    rw [h8, edgeMom_symm T (l + 1) (-k - 1), edgeMom_symm T 1 (l - k - 1),
        edgeMom_symm T (l - 1) (-k + 1), edgeMom_symm T (-1) (l - k + 1)]
    ring
  rw [hsum_eq]
  simp only [add_mul, sub_mul, Complex.add_re, Complex.sub_re]

/-- Helper: equilibrium equality `evalKey (canonN (m+1) (-1) [r, s]) - evalKey (canonN (m-1) 1 [r, s]) = 0`. -/
lemma equilibrium_moment_zero {m : ℕ} (T : Macrostate m) (heq : ∀ p, T.torque p = 0) (mf r s : Int) :
    evalKey T (canonN (mf + 1) (-1) [r, s]) - evalKey T (canonN (mf - 1) 1 [r, s]) = 0 := by
  rw [evalKey_canonN, evalKey_canonN]
  suffices h0 : edgeMom T (mf + 1) (-1) - edgeMom T (mf - 1) 1 = 0 by
    have : edgeMom T (mf + 1) (-1) * prodRho T [r, s] - edgeMom T (mf - 1) 1 * prodRho T [r, s] = 0 := by
      rw [← sub_mul, h0, zero_mul]
    have hre := congr_arg Complex.re this
    simpa using hre
  unfold edgeMom
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [← Finset.sum_sub_distrib]
  have hfac : (∑ q : Fin m, ((T.N p q : ℂ) * Complex.exp (Complex.I * (((mf + 1 : Int) : ℝ) * T.θ p + ((-1 : Int) : ℝ) * T.θ q)) -
      (T.N p q : ℂ) * Complex.exp (Complex.I * (((mf - 1 : Int) : ℝ) * T.θ p + ((1 : Int) : ℝ) * T.θ q)))) =
      (2 * Complex.I * (T.x p : ℂ) * Complex.exp (Complex.I * ((mf : ℝ) * T.θ p))) * (T.torque p : ℂ) := by
    unfold Macrostate.torque Macrostate.N
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hsin : (2 * Complex.I * (Real.sin (T.θ p - T.θ q) : ℂ)) =
        Complex.exp (Complex.I * ((T.θ p - T.θ q : ℝ) : ℂ)) - Complex.exp (Complex.I * (-(T.θ p - T.θ q : ℝ) : ℂ)) := by
      have ha : Complex.I * ((T.θ p - T.θ q : ℝ) : ℂ) = ((T.θ p - T.θ q : ℝ) : ℂ) * Complex.I := mul_comm _ _
      have hb : Complex.I * ((-(T.θ p - T.θ q) : ℝ) : ℂ) = ((-(T.θ p - T.θ q) : ℝ) : ℂ) * Complex.I := mul_comm _ _
      rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I]
      apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Real.cos_neg, Real.sin_neg] <;> ring
    have he1 : Complex.exp (Complex.I * ((mf : ℝ) * T.θ p)) * Complex.exp (Complex.I * ((T.θ p - T.θ q : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (((mf + 1 : Int) : ℝ) * T.θ p + ((-1 : Int) : ℝ) * T.θ q)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (Complex.I * ((mf : ℝ) * T.θ p)) * Complex.exp (Complex.I * (-(T.θ p - T.θ q : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (((mf - 1 : Int) : ℝ) * T.θ p + ((1 : Int) : ℝ) * T.θ q)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination
      (T.x p : ℂ) * (T.x q : ℂ) * (T.P p q : ℂ) * Complex.exp (Complex.I * ((mf : ℝ) * T.θ p)) * (-hsin) +
      (T.x p : ℂ) * (T.x q : ℂ) * (T.P p q : ℂ) * he1 -
      (T.x p : ℂ) * (T.x q : ℂ) * (T.P p q : ℂ) * he2
  rw [hfac, heq p, Complex.ofReal_zero, mul_zero]

/-- Helper: folding `ws : List (Int × Int)` with `canonX [a, -a, k, -k]` adds `(∑ wk * |ρ_k|^2) * |ρ_a|^2`. -/
lemma foldl_loc_prod_eval {m : ℕ} (T : Macrostate m) (c : Int) (j : Int)
    (ws : List (Int × Int)) (mp : KeyMap) :
    (ws.foldl (fun acc (k, wk) => acc.add (canonX [j, -j, k, -k]) (c * wk)) mp).eval T =
      mp.eval T + (c : ℝ) * ‖T.rho j‖ ^ 2 * (ws.map fun (k, wk) => (wk : ℝ) * ‖T.rho k‖ ^ 2).sum := by
  induction ws generalizing mp with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨k, wk⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, KeyMap.eval_add, evalKey_canonX]
    have hprod : (prodRho T [j, -j, k, -k]).re = ‖T.rho j‖ ^ 2 * ‖T.rho k‖ ^ 2 := by
      have h1 : prodRho T [j, -j, k, -k] = ((‖T.rho j‖ ^ 2 * ‖T.rho k‖ ^ 2 : ℝ) : ℂ) := by
        simp only [prodRho, rho_neg, mul_one]
        have hj : T.rho j * starRingEnd ℂ (T.rho j) = ((‖T.rho j‖ ^ 2 : ℝ) : ℂ) := Complex.mul_conj' _
        have hk : T.rho k * starRingEnd ℂ (T.rho k) = ((‖T.rho k‖ ^ 2 : ℝ) : ℂ) := Complex.mul_conj' _
        calc T.rho j * (starRingEnd ℂ (T.rho j) * (T.rho k * starRingEnd ℂ (T.rho k)))
            = (T.rho j * starRingEnd ℂ (T.rho j)) * (T.rho k * starRingEnd ℂ (T.rho k)) := by ring
          _ = ((‖T.rho j‖ ^ 2 : ℝ) : ℂ) * ((‖T.rho k‖ ^ 2 : ℝ) : ℂ) := by rw [hj, hk]
          _ = _ := by push_cast; ring
      rw [h1, Complex.ofReal_re]
    rw [hprod]; push_cast; ring

/-- Master per-block soundness theorem: EVERY `FarBlock` adds a NONNEGATIVE real amount to `mp.eval T`! -/
theorem addFarBlock_nonneg {m : ℕ} {ss : ScaledSpec} {T : Macrostate m}
    (hSS : ValidScaledSpec ss) (hV : ValidFarState ss.spec T)
    (blk : FarBlock) (mp : KeyMap) :
    mp.eval T ≤ (addFarBlock ss blk mp).eval T := by
  have hD_nn : (0 : ℝ) ≤ (ss.D : ℝ) := Nat.cast_nonneg _
  have hD2_nn : (0 : ℝ) ≤ (ss.D : ℝ) ^ 2 := sq_nonneg _
  have hdlo_nn : 0 ≤ evalLoc T ss.spec .dLo := evalLoc_nonneg hV .dLo
  -- Reusable helper: a nonnegative Rank1Terms sum is ≥ 0!
  have hterms_nn : ∀ {n : Nat} (terms : Rank1Terms) (M : Nat → Nat → ℝ),
      (∀ u : Nat → ℝ, 0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, u i * u j * M i j) →
      0 ≤ (terms.map fun (w, u) =>
        (w : ℝ) * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          ((u.getD i 0 : Int) : ℝ) * ((u.getD j 0 : Int) : ℝ) * M i j).sum := by
    intro n terms M hM
    apply List.sum_nonneg
    intro x hx; rw [List.mem_map] at hx; obtain ⟨⟨w, u⟩, _, rfl⟩ := hx
    exact mul_nonneg (Nat.cast_nonneg w) (hM fun i => ((u.getD i 0 : Int) : ℝ))
  cases blk with
  | massGram basis terms =>
    unfold addFarBlock; set arr := basis.toArray
    let z : Nat → ℂ := fun i => let (a, b) := arr.getD i (0, 0); T.rho a * T.rho b
    rw [foldUpperTri_eval T arr.size terms
      (M := fun i j => 2 * (ss.D : ℝ) ^ 2 * (starRingEnd ℂ (z i) * z j).re)
      (fun i j => by rw [conj_mul_re_symm])
      _ (fun i j mult mp' => by
        rw [KeyMap.eval_add, evalKey_canonX]
        have hprod : prodRho T [-(arr.getD i (0, 0)).1, -(arr.getD i (0, 0)).2,
            (arr.getD j (0, 0)).1, (arr.getD j (0, 0)).2] = starRingEnd ℂ (z i) * z j := by
          simp only [prodRho, z, rho_neg, map_mul, mul_one]; ring
        rw [hprod]; push_cast; ring)]
    have hnn := hterms_nn (n := arr.size) terms _ (fun u => by
      have hfac : (∑ i ∈ Finset.range arr.size, ∑ j ∈ Finset.range arr.size,
          u i * u j * (2 * (ss.D : ℝ) ^ 2 * (starRingEnd ℂ (z i) * z j).re)) =
          2 * (ss.D : ℝ) ^ 2 * ∑ i ∈ Finset.range arr.size, ∑ j ∈ Finset.range arr.size,
            u i * u j * (starRingEnd ℂ (z i) * z j).re := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfac]; exact mul_nonneg (by positivity) (gram_re_nonneg u z))
    linarith

  | edgeSymGram isOdd basis terms =>
    unfold addFarBlock; set arr := basis.toArray
    let eps : ℝ := (epsOf isOdd : ℝ)
    let g : Fin m × Fin m → Nat → ℂ := fun pq i =>
      let (a, b, r) := arr.getD i (0, 0, 0)
      ((Complex.exp (Complex.I * ((a : ℝ) * T.θ pq.1 + (b : ℝ) * T.θ pq.2)) +
        (eps : ℂ) * Complex.exp (Complex.I * ((b : ℝ) * T.θ pq.1 + (a : ℝ) * T.θ pq.2))) / 2) * T.rho r
    rw [foldUpperTri_eval T arr.size terms
      (M := fun i j => 2 * (ss.D : ℝ) ^ 2 * ∑ pq : Fin m × Fin m, T.N pq.1 pq.2 * (starRingEnd ℂ (g pq i) * g pq j).re)
      (weighted_gram_symm _ _ _)
      _ (fun i j mult mp' => by
        rw [KeyMap.eval_add, KeyMap.eval_add, evalKey_canonN, evalKey_canonN]
        have he := sym_edge_gram_entry T T.N T.N_symm isOdd
          (arr.getD i (0, 0, 0)).1 (arr.getD i (0, 0, 0)).2.1 (arr.getD i (0, 0, 0)).2.2
          (arr.getD j (0, 0, 0)).1 (arr.getD j (0, 0, 0)).2.1 (arr.getD j (0, 0, 0)).2.2
        dsimp only at he
        change mp'.eval T + _ = mp'.eval T + (mult : ℝ) * (2 * (ss.D : ℝ) ^ 2 *
          ∑ pq : Fin m × Fin m, T.N pq.1 pq.2 * (starRingEnd ℂ (g pq i) * g pq j).re)
        rw [show (∑ pq : Fin m × Fin m, T.N pq.1 pq.2 * (starRingEnd ℂ (g pq i) * g pq j).re) = _ from he]
        unfold edgeMom prodRho; simp only [mul_one, eps]; push_cast; ring)]
    have hnn := hterms_nn (n := arr.size) terms _ (fun u =>
      weighted_gram_nonneg (by positivity) (fun pq : Fin m × Fin m => T.N pq.1 pq.2) (fun pq => T.N_nonneg pq.1 pq.2) g u)
    linarith

  | compSymGram isOdd basis terms =>
    unfold addFarBlock; set arr := basis.toArray
    let eps : ℝ := (epsOf isOdd : ℝ)
    let W : Fin m → Fin m → ℝ := fun p q => T.x p * T.x q - T.N p q
    have hWsym : ∀ p q, W p q = W q p := fun p q => by simp only [W, T.N_symm p q]; ring
    have hWnn : ∀ pq : Fin m × Fin m, 0 ≤ W pq.1 pq.2 := fun pq => sub_nonneg.mpr (T.N_le_mul pq.1 pq.2)
    let g : Fin m × Fin m → Nat → ℂ := fun pq i =>
      let (a, b, r) := arr.getD i (0, 0, 0)
      ((Complex.exp (Complex.I * ((a : ℝ) * T.θ pq.1 + (b : ℝ) * T.θ pq.2)) +
        (eps : ℂ) * Complex.exp (Complex.I * ((b : ℝ) * T.θ pq.1 + (a : ℝ) * T.θ pq.2))) / 2) * T.rho r
    rw [foldUpperTri_eval T arr.size terms
      (M := fun i j => 2 * (ss.D : ℝ) ^ 2 * ∑ pq : Fin m × Fin m, W pq.1 pq.2 * (starRingEnd ℂ (g pq i) * g pq j).re)
      (weighted_gram_symm _ _ _)
      _ (fun i j mult mp' => by
        rw [KeyMap.eval_add, KeyMap.eval_add, KeyMap.eval_add, KeyMap.eval_add,
            evalKey_canonX, evalKey_canonX, evalKey_canonN, evalKey_canonN]
        have he := sym_edge_gram_entry T W hWsym isOdd
          (arr.getD i (0, 0, 0)).1 (arr.getD i (0, 0, 0)).2.1 (arr.getD i (0, 0, 0)).2.2
          (arr.getD j (0, 0, 0)).1 (arr.getD j (0, 0, 0)).2.1 (arr.getD j (0, 0, 0)).2.2
        dsimp only at he
        have hWsum : ∀ x y : Int,
            (∑ p : Fin m, ∑ q : Fin m, (W p q : ℂ) * Complex.exp (Complex.I * ((x : ℝ) * T.θ p + (y : ℝ) * T.θ q))) =
            T.rho x * T.rho y - edgeMom T x y := fun x y => by
          rw [← sum_xx_exp_eq_rho_mul T x y]; unfold edgeMom W
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun q _ => by push_cast; ring
        rw [hWsum, hWsum] at he
        change mp'.eval T + _ = mp'.eval T + (mult : ℝ) * (2 * (ss.D : ℝ) ^ 2 *
          ∑ pq : Fin m × Fin m, W pq.1 pq.2 * (starRingEnd ℂ (g pq i) * g pq j).re)
        rw [show (∑ pq : Fin m × Fin m, W pq.1 pq.2 * (starRingEnd ℂ (g pq i) * g pq j).re) = _ from he]
        simp only [sub_mul, Complex.sub_re, prodRho, mul_one, eps]
        have hp1 : T.rho ((arr.getD j (0, 0, 0)).1 - (arr.getD i (0, 0, 0)).1) *
            (T.rho ((arr.getD j (0, 0, 0)).2.1 - (arr.getD i (0, 0, 0)).2.1) *
            (T.rho (-(arr.getD i (0, 0, 0)).2.2) * T.rho (arr.getD j (0, 0, 0)).2.2)) =
            T.rho ((arr.getD j (0, 0, 0)).1 - (arr.getD i (0, 0, 0)).1) *
            T.rho ((arr.getD j (0, 0, 0)).2.1 - (arr.getD i (0, 0, 0)).2.1) *
            (T.rho (-(arr.getD i (0, 0, 0)).2.2) * T.rho (arr.getD j (0, 0, 0)).2.2) := by ring
        have hp2 : T.rho ((arr.getD j (0, 0, 0)).2.1 - (arr.getD i (0, 0, 0)).1) *
            (T.rho ((arr.getD j (0, 0, 0)).1 - (arr.getD i (0, 0, 0)).2.1) *
            (T.rho (-(arr.getD i (0, 0, 0)).2.2) * T.rho (arr.getD j (0, 0, 0)).2.2)) =
            T.rho ((arr.getD j (0, 0, 0)).2.1 - (arr.getD i (0, 0, 0)).1) *
            T.rho ((arr.getD j (0, 0, 0)).1 - (arr.getD i (0, 0, 0)).2.1) *
            (T.rho (-(arr.getD i (0, 0, 0)).2.2) * T.rho (arr.getD j (0, 0, 0)).2.2) := by ring
        rw [hp1, hp2]; push_cast; ring)]
    have hnn := hterms_nn (n := arr.size) terms _ (fun u => weighted_gram_nonneg (by positivity) (fun pq => W pq.1 pq.2) hWnn g u)
    linarith

  | phaseGram basis terms =>
    unfold addFarBlock; set arr := basis.toArray
    let g : Fin m → Nat → ℂ := fun p i =>
      let (k, r) := arr.getD i (0, 0)
      Complex.exp (Complex.I * ((k : ℝ) * T.θ p)) * T.rho r
    rw [foldUpperTri_eval T arr.size terms
      (M := fun i j => 2 * (ss.D : ℝ) ^ 2 * ∑ p : Fin m, T.x p * (starRingEnd ℂ (g p i) * g p j).re)
      (weighted_gram_symm _ _ _)
      _ (fun i j mult mp' => by
        rw [KeyMap.eval_add, evalKey_canonX]
        have hsum : (∑ p : Fin m, T.x p * (starRingEnd ℂ (g p i) * g p j).re) =
            (prodRho T [(arr.getD j (0, 0)).1 - (arr.getD i (0, 0)).1, -(arr.getD i (0, 0)).2, (arr.getD j (0, 0)).2]).re := by
          have hre : (∑ p : Fin m, T.x p * (starRingEnd ℂ (g p i) * g p j).re) =
              (∑ p : Fin m, (T.x p : ℂ) * (starRingEnd ℂ (g p i) * g p j)).re := by
            rw [Complex.re_sum]; refine Finset.sum_congr rfl fun p _ => by rw [Complex.re_ofReal_mul]
          rw [hre]; congr 1
          simp only [g, prodRho, mul_one, Macrostate.rho, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [map_mul, ← rho_neg, ← Complex.exp_conj]
          have hc : starRingEnd ℂ (Complex.I * (((arr.getD i (0, 0)).1 : ℝ) * (T.θ p : ℂ))) =
              -(Complex.I * (((arr.getD i (0, 0)).1 : ℝ) * (T.θ p : ℂ))) := by
            simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
          rw [hc]
          have hexp : Complex.exp (-(Complex.I * (((arr.getD i (0, 0)).1 : ℝ) * (T.θ p : ℂ)))) *
              Complex.exp (Complex.I * (((arr.getD j (0, 0)).1 : ℝ) * (T.θ p : ℂ))) =
              Complex.exp (Complex.I * ((((arr.getD j (0, 0)).1 - (arr.getD i (0, 0)).1 : Int) : ℝ) * T.θ p)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          calc (T.x p : ℂ) * (Complex.exp (-(Complex.I * (((arr.getD i (0, 0)).1 : ℝ) * (T.θ p : ℂ)))) *
                T.rho (-(arr.getD i (0, 0)).2) *
                (Complex.exp (Complex.I * (((arr.getD j (0, 0)).1 : ℝ) * (T.θ p : ℂ))) * T.rho (arr.getD j (0, 0)).2))
              = (T.x p : ℂ) * (Complex.exp (-(Complex.I * (((arr.getD i (0, 0)).1 : ℝ) * (T.θ p : ℂ)))) *
                Complex.exp (Complex.I * (((arr.getD j (0, 0)).1 : ℝ) * (T.θ p : ℂ)))) *
                (T.rho (-(arr.getD i (0, 0)).2) * T.rho (arr.getD j (0, 0)).2) := by ring
            _ = _ := by rw [hexp]; ring
        rw [hsum]; push_cast; ring)]
    have hnn := hterms_nn (n := arr.size) terms _ (fun u => weighted_gram_nonneg (by positivity) T.x T.hx_nonneg g u)
    linarith

  | degGram basis terms =>
    unfold addFarBlock; set arr := basis.toArray
    let uval : ℝ := qVal ss.spec.uNum ss.spec.uDen
    let wdeg : Fin m → ℝ := fun p => T.x p * (T.deg p - uval)
    have hw_nn : ∀ p, 0 ≤ wdeg p := fun p => mul_nonneg (T.hx_nonneg p) (sub_nonneg.mpr (hV.hLS.hdeg p))
    let g : Fin m → Nat → ℂ := fun p i =>
      let (k, r) := arr.getD i (0, 0)
      Complex.exp (Complex.I * ((k : ℝ) * T.θ p)) * T.rho r
    rw [foldUpperTri_eval T arr.size terms
      (M := fun i j => 2 * (ss.D : ℝ) ^ 2 * ∑ p : Fin m, wdeg p * (starRingEnd ℂ (g p i) * g p j).re)
      (weighted_gram_symm _ _ _)
      _ (fun i j mult mp' => by
        rw [KeyMap.eval_add, KeyMap.eval_add, evalKey_canonN, evalKey_canonX]
        have hsum : (∑ p : Fin m, wdeg p * (starRingEnd ℂ (g p i) * g p j).re) =
            (edgeMom T ((arr.getD j (0, 0)).1 - (arr.getD i (0, 0)).1) 0 * prodRho T [-(arr.getD i (0, 0)).2, (arr.getD j (0, 0)).2]).re -
            uval * (prodRho T [(arr.getD j (0, 0)).1 - (arr.getD i (0, 0)).1, -(arr.getD i (0, 0)).2, (arr.getD j (0, 0)).2]).re := by
          have hre : (∑ p : Fin m, wdeg p * (starRingEnd ℂ (g p i) * g p j).re) =
              (∑ p : Fin m, (wdeg p : ℂ) * (starRingEnd ℂ (g p i) * g p j)).re := by
            rw [Complex.re_sum]; refine Finset.sum_congr rfl fun p _ => by rw [Complex.re_ofReal_mul]
          rw [hre]
          have hsub : (∑ p : Fin m, (wdeg p : ℂ) * (starRingEnd ℂ (g p i) * g p j)) =
              edgeMom T ((arr.getD j (0, 0)).1 - (arr.getD i (0, 0)).1) 0 * prodRho T [-(arr.getD i (0, 0)).2, (arr.getD j (0, 0)).2] -
              (uval : ℂ) * prodRho T [(arr.getD j (0, 0)).1 - (arr.getD i (0, 0)).1, -(arr.getD i (0, 0)).2, (arr.getD j (0, 0)).2] := by
            have hpt : ∀ p : Fin m, starRingEnd ℂ (g p i) * g p j =
                Complex.exp (Complex.I * ((((arr.getD j (0, 0)).1 - (arr.getD i (0, 0)).1 : Int) : ℝ) * T.θ p)) *
                (T.rho (-(arr.getD i (0, 0)).2) * T.rho (arr.getD j (0, 0)).2) := fun p => by
              simp only [g, map_mul, ← rho_neg, ← Complex.exp_conj]
              have hc : starRingEnd ℂ (Complex.I * (((arr.getD i (0, 0)).1 : ℝ) * (T.θ p : ℂ))) =
                  -(Complex.I * (((arr.getD i (0, 0)).1 : ℝ) * (T.θ p : ℂ))) := by
                simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
              rw [hc]
              have hexp : Complex.exp (-(Complex.I * (((arr.getD i (0, 0)).1 : ℝ) * (T.θ p : ℂ)))) *
                  Complex.exp (Complex.I * (((arr.getD j (0, 0)).1 : ℝ) * (T.θ p : ℂ))) =
                  Complex.exp (Complex.I * ((((arr.getD j (0, 0)).1 - (arr.getD i (0, 0)).1 : Int) : ℝ) * T.θ p)) := by
                rw [← Complex.exp_add]; congr 1; push_cast; ring
              calc Complex.exp (-(Complex.I * (((arr.getD i (0, 0)).1 : ℝ) * (T.θ p : ℂ)))) *
                    T.rho (-(arr.getD i (0, 0)).2) *
                    (Complex.exp (Complex.I * (((arr.getD j (0, 0)).1 : ℝ) * (T.θ p : ℂ))) * T.rho (arr.getD j (0, 0)).2)
                  = (Complex.exp (-(Complex.I * (((arr.getD i (0, 0)).1 : ℝ) * (T.θ p : ℂ)))) *
                     Complex.exp (Complex.I * (((arr.getD j (0, 0)).1 : ℝ) * (T.θ p : ℂ)))) *
                    (T.rho (-(arr.getD i (0, 0)).2) * T.rho (arr.getD j (0, 0)).2) := by ring
                _ = _ := by rw [hexp]
            simp_rw [hpt]
            unfold wdeg Macrostate.deg edgeMom Macrostate.N prodRho Macrostate.rho
            simp only [Int.cast_zero, zero_mul, add_zero, mul_one, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun p _ => ?_
            push_cast; rw [Finset.sum_mul, Finset.mul_sum]; ring_nf
            rw [Finset.sum_mul, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun q _ => by ring
          rw [hsub, Complex.sub_re, Complex.re_ofReal_mul]
        rw [hsum]; have hu := hSS.hu; dsimp only [uval]; push_cast; linear_combination -2 * (ss.D : ℝ) * (mult : ℝ) * (prodRho T [(arr.getD j (0, 0)).1 - (arr.getD i (0, 0)).1, -(arr.getD i (0, 0)).2, (arr.getD j (0, 0)).2]).re * hu)]
    have hnn := hterms_nn (n := arr.size) terms _ (fun u => weighted_gram_nonneg (by positivity) wdeg hw_nn g u)
    linarith

  | diagGram basis terms =>
    unfold addFarBlock; set arr := basis.toArray
    let wdiag : Fin m → ℝ := fun p => T.x p * T.diagC p
    have hw_nn : ∀ p, 0 ≤ wdiag p := fun p => mul_nonneg (T.hx_nonneg p) (hV.hLS.hdiag p)
    let g : Fin m → Nat → ℂ := fun p i =>
      let (k, r) := arr.getD i (0, 0)
      Complex.exp (Complex.I * ((k : ℝ) * T.θ p)) * T.rho r
    rw [foldUpperTri_eval T arr.size terms
      (M := fun i j => 2 * (ss.D : ℝ) ^ 2 * ∑ p : Fin m, wdiag p * (starRingEnd ℂ (g p i) * g p j).re)
      (weighted_gram_symm _ _ _)
      _ (fun i j mult mp' => by
        rw [KeyMap.eval_add, KeyMap.eval_add, evalKey_canonN, evalKey_canonN]
        have hsum : (∑ p : Fin m, wdiag p * (starRingEnd ℂ (g p i) * g p j).re) =
            (1 / 2 : ℝ) * ((edgeMom T ((arr.getD j (0, 0)).1 - (arr.getD i (0, 0)).1 + 1) (-1) * prodRho T [-(arr.getD i (0, 0)).2, (arr.getD j (0, 0)).2]).re +
                           (edgeMom T ((arr.getD j (0, 0)).1 - (arr.getD i (0, 0)).1 - 1) 1 * prodRho T [-(arr.getD i (0, 0)).2, (arr.getD j (0, 0)).2]).re) := by
          have hre : (∑ p : Fin m, wdiag p * (starRingEnd ℂ (g p i) * g p j).re) =
              (∑ p : Fin m, (wdiag p : ℂ) * (starRingEnd ℂ (g p i) * g p j)).re := by
            rw [Complex.re_sum]; refine Finset.sum_congr rfl fun p _ => by rw [Complex.re_ofReal_mul]
          rw [hre]
          have hce : (∑ p : Fin m, (wdiag p : ℂ) * (starRingEnd ℂ (g p i) * g p j)) =
              ((1 / 2 : ℝ) : ℂ) *
                ((edgeMom T ((arr.getD j (0, 0)).1 - (arr.getD i (0, 0)).1 + 1) (-1) +
                  edgeMom T ((arr.getD j (0, 0)).1 - (arr.getD i (0, 0)).1 - 1) 1) *
                 prodRho T [-(arr.getD i (0, 0)).2, (arr.getD j (0, 0)).2]) := by
            unfold wdiag Macrostate.diagC edgeMom Macrostate.N prodRho
            simp only [mul_one, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p _ => ?_
            push_cast; rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => ?_
            simp only [g, map_mul, ← rho_neg, ← Complex.exp_conj]
            have hc : starRingEnd ℂ (Complex.I * (((arr.getD i (0, 0)).1 : ℝ) * (T.θ p : ℂ))) =
                -(Complex.I * (((arr.getD i (0, 0)).1 : ℝ) * (T.θ p : ℂ))) := by
              simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
            rw [hc]
            have hcos : (Real.cos (T.θ p - T.θ q) : ℂ) =
                (Complex.exp (Complex.I * ((T.θ p - T.θ q : ℝ) : ℂ)) + Complex.exp (Complex.I * (-(T.θ p - T.θ q : ℝ) : ℂ))) / 2 := by
              have ha : Complex.I * ((T.θ p - T.θ q : ℝ) : ℂ) = ((T.θ p - T.θ q : ℝ) : ℂ) * Complex.I := mul_comm _ _
              have hb : Complex.I * ((-(T.θ p - T.θ q) : ℝ) : ℂ) = ((-(T.θ p - T.θ q) : ℝ) : ℂ) * Complex.I := mul_comm _ _
              rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I]
              apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Real.cos_neg, Real.sin_neg] <;> ring
            rw [hcos]
            have he1 : Complex.exp (Complex.I * ((T.θ p - T.θ q : ℝ) : ℂ)) *
                Complex.exp (-(Complex.I * (((arr.getD i (0, 0)).1 : ℝ) * (T.θ p : ℂ)))) *
                Complex.exp (Complex.I * (((arr.getD j (0, 0)).1 : ℝ) * (T.θ p : ℂ))) =
                Complex.exp (Complex.I * ((((arr.getD j (0, 0)).1 - (arr.getD i (0, 0)).1 + 1 : Int) : ℝ) * T.θ p + ((-1 : Int) : ℝ) * T.θ q)) := by
              rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
            have he2 : Complex.exp (Complex.I * ((-(T.θ p - T.θ q) : ℝ) : ℂ)) *
                Complex.exp (-(Complex.I * (((arr.getD i (0, 0)).1 : ℝ) * (T.θ p : ℂ)))) *
                Complex.exp (Complex.I * (((arr.getD j (0, 0)).1 : ℝ) * (T.θ p : ℂ))) =
                Complex.exp (Complex.I * ((((arr.getD j (0, 0)).1 - (arr.getD i (0, 0)).1 - 1 : Int) : ℝ) * T.θ p + ((1 : Int) : ℝ) * T.θ q)) := by
              rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
            linear_combination
              (1 / 2 : ℂ) * (T.x p : ℂ) * (T.x q : ℂ) * (T.P p q : ℂ) *
                (T.rho (-(arr.getD i (0, 0)).2) * T.rho (arr.getD j (0, 0)).2) * (he1 + he2)
          rw [hce, Complex.re_ofReal_mul, add_mul, Complex.add_re]
        rw [hsum]; push_cast; ring)]
    have hnn := hterms_nn (n := arr.size) terms _ (fun u => weighted_gram_nonneg (by positivity) wdiag hw_nn g u)
    linarith

  | hessGram basis terms =>
    unfold addFarBlock; set arr := basis.toArray
    let g : Nat → Fin m → ℂ := fun i p =>
      let (k, r) := arr.getD i (0, 0)
      Complex.exp (Complex.I * ((k : ℝ) * T.θ p)) * T.rho r
    rw [foldUpperTri_eval T arr.size terms
      (M := fun i j => (ss.D : ℝ) ^ 2 * ∑ p : Fin m, ∑ q : Fin m, T.N p q * Real.cos (T.θ p - T.θ q) *
        (starRingEnd ℂ (g i p - g i q) * (g j p - g j q)).re)
      (fun i j => by congr 1; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [conj_mul_re_symm])
      _ (fun i j mult mp' => by
        rw [KeyMap.eval_add, KeyMap.eval_add, KeyMap.eval_add, KeyMap.eval_add]
        have he := hess_gram_entry T (arr.getD i (0, 0)).1 (arr.getD i (0, 0)).2
          (arr.getD j (0, 0)).1 (arr.getD j (0, 0)).2
        dsimp only [g]
        push_cast; linear_combination 2 * (ss.D : ℝ) ^ 2 * (mult : ℝ) * (-he))]
    have hnn := hterms_nn (n := arr.size) terms _ (fun u => by
      have hrew : (∑ i ∈ Finset.range arr.size, ∑ j ∈ Finset.range arr.size,
          u i * u j * ((ss.D : ℝ) ^ 2 * ∑ p : Fin m, ∑ q : Fin m, T.N p q * Real.cos (T.θ p - T.θ q) *
            (starRingEnd ℂ (g i p - g i q) * (g j p - g j q)).re)) =
          (ss.D : ℝ) ^ 2 * T.hessQ (fun p => ∑ i ∈ Finset.range arr.size, (u i : ℂ) * g i p) := by
        rw [hessQ_linear_comb T u g, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrew]; exact mul_nonneg hD2_nn (hV.hLS.hhess _))
    linarith

  | dloEdgeSym isOdd basis terms =>
    unfold addFarBlock; set arr := basis.toArray
    let eps : ℝ := (epsOf isOdd : ℝ)
    let g : Fin m × Fin m → Nat → ℂ := fun pq i =>
      let (a, b) := arr.getD i (0, 0)
      ((Complex.exp (Complex.I * ((a : ℝ) * T.θ pq.1 + (b : ℝ) * T.θ pq.2)) +
        (eps : ℂ) * Complex.exp (Complex.I * ((b : ℝ) * T.θ pq.1 + (a : ℝ) * T.θ pq.2))) / 2) * T.rho 0
    rw [foldUpperTri_eval T arr.size terms
      (M := fun i j => 2 * (ss.D : ℝ) ^ 2 * evalLoc T ss.spec .dLo *
        ∑ pq : Fin m × Fin m, T.N pq.1 pq.2 * (starRingEnd ℂ (g pq i) * g pq j).re)
      (weighted_gram_symm _ _ _)
      _ (fun i j mult mp' => by
        rw [KeyMap.eval_add, KeyMap.eval_add, KeyMap.eval_add, KeyMap.eval_add,
            evalKey_canonN, evalKey_canonN, evalKey_canonN, evalKey_canonN]
        have he := sym_edge_gram_entry T T.N T.N_symm isOdd
          (arr.getD i (0, 0)).1 (arr.getD i (0, 0)).2 0
          (arr.getD j (0, 0)).1 (arr.getD j (0, 0)).2 0
        dsimp only at he
        have h44 : prodRho T [4, -4] = ((‖T.rho 4‖ ^ 2 : ℝ) : ℂ) := by
          simp only [prodRho, rho_neg, mul_one, Complex.mul_conj']
        have hre44 : ∀ z : ℂ, (z * prodRho T [4, -4]).re = ‖T.rho 4‖ ^ 2 * z.re := fun z => by
          rw [h44, mul_comm, Complex.re_ofReal_mul]
        rw [hre44, hre44]
        change mp'.eval T + _ = mp'.eval T + (mult : ℝ) * (2 * (ss.D : ℝ) ^ 2 * evalLoc T ss.spec .dLo *
          ∑ pq : Fin m × Fin m, T.N pq.1 pq.2 * (starRingEnd ℂ (g pq i) * g pq j).re)
        rw [show (∑ pq : Fin m × Fin m, T.N pq.1 pq.2 * (starRingEnd ℂ (g pq i) * g pq j).re) = _ from he]
        unfold edgeMom prodRho evalLoc; simp only [neg_zero, rho_zero, mul_one, eps]
        have hd := hSS.hdLo; push_cast
        linear_combination ((mult : ℝ) * (ss.D : ℝ) * ((∑ p : Fin m, ∑ q : Fin m, (T.N p q : ℂ) *
            Complex.exp (Complex.I * ((((arr.getD j (0, 0)).1 - (arr.getD i (0, 0)).1 : Int) : ℝ) * T.θ p +
              (((arr.getD j (0, 0)).2 - (arr.getD i (0, 0)).2 : Int) : ℝ) * T.θ q))).re +
          (epsOf isOdd : ℝ) * (∑ p : Fin m, ∑ q : Fin m, (T.N p q : ℂ) *
            Complex.exp (Complex.I * ((((arr.getD j (0, 0)).2 - (arr.getD i (0, 0)).1 : Int) : ℝ) * T.θ p +
              (((arr.getD j (0, 0)).1 - (arr.getD i (0, 0)).2 : Int) : ℝ) * T.θ q))).re)) * hd)]
    have hnn := hterms_nn (n := arr.size) terms _ (fun u =>
      weighted_gram_nonneg (mul_nonneg (by positivity) hdlo_nn) (fun pq => T.N pq.1 pq.2) (fun pq => T.N_nonneg pq.1 pq.2) g u)
    linarith

  | dloCompSym isOdd basis terms =>
    unfold addFarBlock; set arr := basis.toArray
    let eps : ℝ := (epsOf isOdd : ℝ)
    let W : Fin m → Fin m → ℝ := fun p q => T.x p * T.x q - T.N p q
    have hWsym : ∀ p q, W p q = W q p := fun p q => by simp only [W, T.N_symm p q]; ring
    have hWnn : ∀ pq : Fin m × Fin m, 0 ≤ W pq.1 pq.2 := fun pq => sub_nonneg.mpr (T.N_le_mul pq.1 pq.2)
    let g : Fin m × Fin m → Nat → ℂ := fun pq i =>
      let (a, b) := arr.getD i (0, 0)
      ((Complex.exp (Complex.I * ((a : ℝ) * T.θ pq.1 + (b : ℝ) * T.θ pq.2)) +
        (eps : ℂ) * Complex.exp (Complex.I * ((b : ℝ) * T.θ pq.1 + (a : ℝ) * T.θ pq.2))) / 2) * T.rho 0
    rw [foldUpperTri_eval T arr.size terms
      (M := fun i j => 2 * (ss.D : ℝ) ^ 2 * evalLoc T ss.spec .dLo *
        ∑ pq : Fin m × Fin m, W pq.1 pq.2 * (starRingEnd ℂ (g pq i) * g pq j).re)
      (weighted_gram_symm _ _ _)
      _ (fun i j mult mp' => by
        rw [KeyMap.eval_add, KeyMap.eval_add, KeyMap.eval_add, KeyMap.eval_add,
            KeyMap.eval_add, KeyMap.eval_add, KeyMap.eval_add, KeyMap.eval_add,
            evalKey_canonX, evalKey_canonX, evalKey_canonN, evalKey_canonN,
            evalKey_canonX, evalKey_canonX, evalKey_canonN, evalKey_canonN]
        have he := sym_edge_gram_entry T W hWsym isOdd
          (arr.getD i (0, 0)).1 (arr.getD i (0, 0)).2 0
          (arr.getD j (0, 0)).1 (arr.getD j (0, 0)).2 0
        dsimp only at he
        have hWsum : ∀ x y : Int,
            (∑ p : Fin m, ∑ q : Fin m, (W p q : ℂ) * Complex.exp (Complex.I * ((x : ℝ) * T.θ p + (y : ℝ) * T.θ q))) =
            T.rho x * T.rho y - edgeMom T x y := fun x y => by
          rw [← sum_xx_exp_eq_rho_mul T x y]; unfold edgeMom W
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun q _ => by push_cast; ring
        rw [hWsum, hWsum] at he
        have h44 : prodRho T [4, -4] = ((‖T.rho 4‖ ^ 2 : ℝ) : ℂ) := by
          simp only [prodRho, rho_neg, mul_one, Complex.mul_conj']
        have hreN4 : ∀ z : ℂ, (z * prodRho T [4, -4]).re = ‖T.rho 4‖ ^ 2 * z.re := fun z => by
          rw [h44, mul_comm, Complex.re_ofReal_mul]
        have hreX4 : ∀ x y : Int, (prodRho T [x, y, 4, -4]).re = ‖T.rho 4‖ ^ 2 * (T.rho x * T.rho y).re := fun x y => by
          have : prodRho T [x, y, 4, -4] = ((‖T.rho 4‖ ^ 2 : ℝ) : ℂ) * (T.rho x * T.rho y) := by
            simp only [prodRho, rho_neg, mul_one]
            have h := Complex.mul_conj' (T.rho 4)
            calc T.rho x * (T.rho y * (T.rho 4 * starRingEnd ℂ (T.rho 4)))
                = (T.rho 4 * starRingEnd ℂ (T.rho 4)) * (T.rho x * T.rho y) := by ring
              _ = _ := by rw [h]
          rw [this, Complex.re_ofReal_mul]
        rw [hreN4, hreN4, hreX4, hreX4]
        change mp'.eval T + _ = mp'.eval T + (mult : ℝ) * (2 * (ss.D : ℝ) ^ 2 * evalLoc T ss.spec .dLo *
          ∑ pq : Fin m × Fin m, W pq.1 pq.2 * (starRingEnd ℂ (g pq i) * g pq j).re)
        rw [show (∑ pq : Fin m × Fin m, W pq.1 pq.2 * (starRingEnd ℂ (g pq i) * g pq j).re) = _ from he]
        simp only [neg_zero, rho_zero, mul_one, Complex.sub_re, prodRho, eps, evalLoc]
        have hd := hSS.hdLo; push_cast
        linear_combination ((mult : ℝ) * (ss.D : ℝ) *
          (((T.rho ((arr.getD j (0, 0)).1 - (arr.getD i (0, 0)).1) * T.rho ((arr.getD j (0, 0)).2 - (arr.getD i (0, 0)).2)).re -
            (edgeMom T ((arr.getD j (0, 0)).1 - (arr.getD i (0, 0)).1) ((arr.getD j (0, 0)).2 - (arr.getD i (0, 0)).2)).re) +
           (epsOf isOdd : ℝ) * ((T.rho ((arr.getD j (0, 0)).2 - (arr.getD i (0, 0)).1) * T.rho ((arr.getD j (0, 0)).1 - (arr.getD i (0, 0)).2)).re -
            (edgeMom T ((arr.getD j (0, 0)).2 - (arr.getD i (0, 0)).1) ((arr.getD j (0, 0)).1 - (arr.getD i (0, 0)).2)).re))) * hd)]
    have hnn := hterms_nn (n := arr.size) terms _ (fun u =>
      weighted_gram_nonneg (mul_nonneg (by positivity) hdlo_nn) (fun pq => W pq.1 pq.2) hWnn g u)
    linarith

  | dloHess1 w k =>
    unfold addFarBlock
    simp only [KeyMap.eval_add, evalKey_canonN]
    have h44 : prodRho T [4, -4] = ((‖T.rho 4‖ ^ 2 : ℝ) : ℂ) := by
      simp only [prodRho, rho_neg, mul_one, Complex.mul_conj']
    have hre44 : ∀ z : ℂ, (z * prodRho T [4, -4]).re = ‖T.rho 4‖ ^ 2 * z.re := fun z => by
      rw [h44, mul_comm, Complex.re_ofReal_mul]
    simp only [hre44, prodRho, mul_one]
    have hQ := hessQ_single_mode T k
    have hQnn : 0 ≤ T.hessQ (fun p => Complex.exp (Complex.I * ((k : ℝ) * T.θ p))) := hV.hLS.hhess _
    have hval : 0 ≤ (w : ℝ) * (ss.D : ℝ) ^ 2 * evalLoc T ss.spec .dLo *
        T.hessQ (fun p => Complex.exp (Complex.I * ((k : ℝ) * T.θ p))) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg w) hD2_nn) hdlo_nn) hQnn
    rw [hQ] at hval; unfold evalLoc at hval; simp only [Complex.add_re, Complex.sub_re] at hval
    have hd := hSS.hdLo; push_cast
    linear_combination hval + (w : ℝ) * (ss.D : ℝ) *
      ((edgeMom T 1 (-1)).re - (edgeMom T (-k + 1) (k - 1)).re + (edgeMom T (-1) 1).re - (edgeMom T (-k - 1) (k + 1)).re) * hd

  | dloDeg0 w =>
    unfold addFarBlock
    simp only [KeyMap.eval_add, evalKey_canonN, evalKey_canonX, evalKey_X_nil]
    have h44 : prodRho T [4, -4] = ((‖T.rho 4‖ ^ 2 : ℝ) : ℂ) := by
      simp only [prodRho, rho_neg, mul_one, Complex.mul_conj']
    have hre44 : ∀ z : ℂ, (z * prodRho T [4, -4]).re = ‖T.rho 4‖ ^ 2 * z.re := fun z => by
      rw [h44, mul_comm, Complex.re_ofReal_mul]
    rw [hre44]; simp only [h44, Complex.ofReal_re, prodRho, mul_one]
    have hdeg_sum : (edgeMom T 0 0).re - qVal ss.spec.uNum ss.spec.uDen = ∑ p : Fin m, T.x p * (T.deg p - qVal ss.spec.uNum ss.spec.uDen) := by
      have he00 : (edgeMom T 0 0).re = ∑ p : Fin m, T.x p * T.deg p := by
        unfold edgeMom Macrostate.deg Macrostate.N
        simp only [Int.cast_zero, zero_mul, add_zero, mul_zero, Complex.exp_zero, mul_one, Complex.re_sum, Complex.ofReal_re]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
      rw [he00]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, T.hx_sum, one_mul]
    have hdeg_nn : 0 ≤ (edgeMom T 0 0).re - qVal ss.spec.uNum ss.spec.uDen := by
      rw [hdeg_sum]
      exact Finset.sum_nonneg fun p _ => mul_nonneg (T.hx_nonneg p) (sub_nonneg.mpr (hV.hLS.hdeg p))
    have hval : 0 ≤ 2 * (w : ℝ) * (ss.D : ℝ) ^ 2 * evalLoc T ss.spec .dLo * ((edgeMom T 0 0).re - qVal ss.spec.uNum ss.spec.uDen) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hD2_nn) hdlo_nn) hdeg_nn
    unfold evalLoc at hval
    have hd := hSS.hdLo; have hu := hSS.hu; push_cast
    linear_combination hval + 2 * (w : ℝ) * (ss.D : ℝ) * (edgeMom T 0 0).re * hd -
      2 * (w : ℝ) * (ss.dLoS : ℝ) * hu - 2 * (w : ℝ) * (ss.D : ℝ) * qVal ss.spec.uNum ss.spec.uDen * hd +
      2 * (w : ℝ) * (ss.D : ℝ) * ‖T.rho 4‖ ^ 2 * hu

  | dloDiag0 w =>
    unfold addFarBlock
    simp only [KeyMap.eval_add, evalKey_canonN]
    have h44 : prodRho T [4, -4] = ((‖T.rho 4‖ ^ 2 : ℝ) : ℂ) := by
      simp only [prodRho, rho_neg, mul_one, Complex.mul_conj']
    rw [h44, mul_comm (edgeMom T 1 (-1)), Complex.re_ofReal_mul]; simp only [prodRho, mul_one]
    have hdiag_nn : 0 ≤ (edgeMom T 1 (-1)).re := by
      rw [← diag_sum_eq_edgeMom T]
      exact Finset.sum_nonneg fun p _ => mul_nonneg (T.hx_nonneg p) (hV.hLS.hdiag p)
    have hval : 0 ≤ 2 * (w : ℝ) * (ss.D : ℝ) ^ 2 * evalLoc T ss.spec .dLo * (edgeMom T 1 (-1)).re :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hD2_nn) hdlo_nn) hdiag_nn
    unfold evalLoc at hval
    have hd := hSS.hdLo; push_cast
    linear_combination hval + 2 * (w : ℝ) * (ss.D : ℝ) * (edgeMom T 1 (-1)).re * hd

  | toeplitzLoc loc n terms =>
    unfold addFarBlock
    let g : Fin m × Fin m → Nat → ℂ := fun pq i =>
      Complex.exp (Complex.I * ((i : ℝ) * (T.θ pq.1 - T.θ pq.2)))
    have hloc_nn : 0 ≤ evalLoc T ss.spec loc := evalLoc_nonneg hV loc
    rw [foldUpperTri_eval T n terms
      (M := fun i j => 2 * (ss.D : ℝ) ^ 2 * evalLoc T ss.spec loc *
        ∑ pq : Fin m × Fin m, (T.x pq.1 * T.x pq.2) * (starRingEnd ℂ (g pq i) * g pq j).re)
      (weighted_gram_symm _ _ _)
      _ (fun i j mult mp' => by
        rw [foldl_loc_prod_eval, KeyMap.eval_add, ← norm_rho_sq_eq_evalX]
        have hloc := locScaledTerms_eq T hSS loc
        have htoep : (∑ pq : Fin m × Fin m, (T.x pq.1 * T.x pq.2) * (starRingEnd ℂ (g pq i) * g pq j).re) =
            ‖T.rho ((j : Int) - (i : Int))‖ ^ 2 := by
          rw [Fintype.sum_prod_type, ← OrderBounds.sum_cos_eq_norm_rho_sq T ((j : Int) - (i : Int))]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          congr 1
          simp only [g, ← Complex.exp_conj]
          have hc : starRingEnd ℂ (Complex.I * ((i : ℝ) * ((T.θ p : ℂ) - (T.θ q : ℂ)))) =
              -(Complex.I * ((i : ℝ) * ((T.θ p : ℂ) - (T.θ q : ℂ)))) := by
            simp [map_mul, map_sub, Complex.conj_I, Complex.conj_ofReal]
          rw [hc, ← Complex.exp_add]
          have harg : -(Complex.I * ((i : ℝ) * ((T.θ p : ℂ) - (T.θ q : ℂ)))) +
              Complex.I * ((j : ℝ) * ((T.θ p : ℂ) - (T.θ q : ℂ))) =
              ((((j : Int) - (i : Int) : Int) : ℝ) * (T.θ p - T.θ q) : ℝ) * Complex.I := by
            push_cast; ring
          rw [harg, Complex.exp_mul_I]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
        rw [htoep]; dsimp only at hloc ⊢; push_cast
        linear_combination 2 * (ss.D : ℝ) * (mult : ℝ) * ‖T.rho ((j : Int) - (i : Int))‖ ^ 2 * hloc)]
    have hnn := hterms_nn (n := n) terms _ (fun u =>
      weighted_gram_nonneg (mul_nonneg (by positivity) hloc_nn)
        (fun pq : Fin m × Fin m => T.x pq.1 * T.x pq.2) (fun pq => mul_nonneg (T.hx_nonneg pq.1) (T.hx_nonneg pq.2)) g u)
    linarith

  | phaseLoc w loc j =>
    unfold addFarBlock
    rw [foldl_loc_prod_eval, KeyMap.eval_add, ← norm_rho_sq_eq_evalX]
    have hloc := locScaledTerms_eq T hSS loc
    have hval : 0 ≤ 2 * (w : ℝ) * (ss.D : ℝ) ^ 2 * evalLoc T ss.spec loc * ‖T.rho j‖ ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hD2_nn) (evalLoc_nonneg hV loc)) (sq_nonneg _)
    dsimp only at hloc ⊢; push_cast
    linear_combination hval + 2 * (ss.D : ℝ) * (w : ℝ) * ‖T.rho j‖ ^ 2 * hloc

  | pairLoc w loc1 loc2 =>
    unfold addFarBlock
    set p1 := locScaledTerms ss loc1
    set p2 := locScaledTerms ss loc2
    have h1 := locScaledTerms_eq T hSS loc1
    have h2 := locScaledTerms_eq T hSS loc2
    -- Prove nested foldl over p1.2 and p2.2 equals the exact product!
    have hfold1 : ∀ (l : List (Int × Int)) (c : Int) (m0 : KeyMap),
        (l.foldl (fun acc (m1, c1) => acc.add (canonX [m1, -m1]) (c * c1)) m0).eval T =
        m0.eval T + (c : ℝ) * (l.map fun (m1, c1) => (c1 : ℝ) * ‖T.rho m1‖ ^ 2).sum := by
      intro l; induction l with
      | nil => intro c m0; simp
      | cons hd tl ih =>
        intro c m0; rcases hd with ⟨m1, c1⟩
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, KeyMap.eval_add, ← norm_rho_sq_eq_evalX]
        push_cast; ring
    have hfold2 : ∀ (l1 l2 : List (Int × Int)) (c : Int) (m0 : KeyMap),
        (l1.foldl (fun acc (m1, c1) =>
          l2.foldl (fun acc2 (m2, c2) => acc2.add (canonX [m1, -m1, m2, -m2]) (c * c1 * c2)) acc) m0).eval T =
        m0.eval T + (c : ℝ) * (l1.map fun (m1, c1) => (c1 : ℝ) * ‖T.rho m1‖ ^ 2).sum *
          (l2.map fun (m2, c2) => (c2 : ℝ) * ‖T.rho m2‖ ^ 2).sum := by
      intro l1; induction l1 with
      | nil => intro l2 c m0; simp
      | cons hd tl ih =>
        intro l2 c m0; rcases hd with ⟨m1, c1⟩
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
        have hinner := foldl_loc_prod_eval T (c * c1) m1 l2 m0
        have hinner' : (l2.foldl (fun acc2 (m2, c2) => acc2.add (canonX [m1, -m1, m2, -m2]) (c * c1 * c2)) m0).eval T =
            m0.eval T + ((c * c1 : Int) : ℝ) * ‖T.rho m1‖ ^ 2 * (l2.map fun (m2, c2) => (c2 : ℝ) * ‖T.rho m2‖ ^ 2).sum := hinner
        rw [hinner']; push_cast; ring
    -- Apply hfold2, hfold1, hfold1, KeyMap.eval_add!
    have hstep3 : (p1.2.foldl (fun acc (m1, c1) =>
        p2.2.foldl (fun acc2 (m2, c2) => acc2.add (canonX [m1, -m1, m2, -m2]) (2 * c1 * c2 * (w : Int))) acc)
        (p2.2.foldl (fun acc (m2, c2) => acc.add (canonX [m2, -m2]) (2 * p1.1 * c2 * (w : Int)))
          (p1.2.foldl (fun acc (m1, c1) => acc.add (canonX [m1, -m1]) (2 * c1 * p2.1 * (w : Int)))
            (mp.add (.X []) (2 * p1.1 * p2.1 * (w : Int)))))).eval T =
        mp.eval T + 2 * (w : ℝ) *
          ((p1.1 : ℝ) + (p1.2.map fun (m1, c1) => (c1 : ℝ) * ‖T.rho m1‖ ^ 2).sum) *
          ((p2.1 : ℝ) + (p2.2.map fun (m2, c2) => (c2 : ℝ) * ‖T.rho m2‖ ^ 2).sum) := by
      have ha : (fun acc (m1, c1) =>
          p2.2.foldl (fun acc2 (m2, c2) => acc2.add (canonX [m1, -m1, m2, -m2]) (2 * c1 * c2 * (w : Int))) acc) =
          (fun acc (m1, c1) =>
          p2.2.foldl (fun acc2 (m2, c2) => acc2.add (canonX [m1, -m1, m2, -m2]) ((2 * (w : Int)) * c1 * c2)) acc) := by
        ext acc ⟨m1, c1⟩; congr 1; ext acc2 ⟨m2, c2⟩; congr 1; ring
      have hb : (fun acc (m2, c2) => acc.add (canonX [m2, -m2]) (2 * p1.1 * c2 * (w : Int))) =
          (fun acc (m2, c2) => acc.add (canonX [m2, -m2]) ((2 * p1.1 * (w : Int)) * c2)) := by
        ext acc ⟨m2, c2⟩; congr 1; ring
      have hc : (fun acc (m1, c1) => acc.add (canonX [m1, -m1]) (2 * c1 * p2.1 * (w : Int))) =
          (fun acc (m1, c1) => acc.add (canonX [m1, -m1]) ((2 * p2.1 * (w : Int)) * c1)) := by
        ext acc ⟨m1, c1⟩; congr 1; ring
      rw [ha, hfold2, hb, hfold1, hc, hfold1, KeyMap.eval_add, evalKey_X_nil]
      push_cast; ring
    dsimp only at h1 h2 ⊢
    rw [show (locScaledTerms ss loc1) = p1 from rfl, show (locScaledTerms ss loc2) = p2 from rfl]
    rw [hstep3, h1, h2]
    have hval : 0 ≤ 2 * (w : ℝ) * ((ss.D : ℝ) * evalLoc T ss.spec loc1) * ((ss.D : ℝ) * evalLoc T ss.spec loc2) :=
      mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hD_nn (evalLoc_nonneg hV loc1)))
        (mul_nonneg hD_nn (evalLoc_nonneg hV loc2))
    linarith

  | quarticC3 w =>
    unfold addFarBlock
    simp only [KeyMap.eval_add, evalKey_X_nil, ← norm_rho_sq_eq_evalX]
    have h4 : ∀ a b : Int, evalKey T (canonX [a, -a, b, -b]) = ‖T.rho a‖ ^ 2 * ‖T.rho b‖ ^ 2 := fun a b => by
      rw [evalKey_canonX]
      have : prodRho T [a, -a, b, -b] = ((‖T.rho a‖ ^ 2 * ‖T.rho b‖ ^ 2 : ℝ) : ℂ) := by
        simp only [prodRho, rho_neg, mul_one]
        calc T.rho a * (starRingEnd ℂ (T.rho a) * (T.rho b * starRingEnd ℂ (T.rho b)))
            = (T.rho a * starRingEnd ℂ (T.rho a)) * (T.rho b * starRingEnd ℂ (T.rho b)) := by ring
          _ = ((‖T.rho a‖ ^ 2 : ℝ) : ℂ) * ((‖T.rho b‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj', Complex.mul_conj']
          _ = _ := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [h4 1 1, h4 1 2, h4 2 2]
    have hq := OrderBounds.quartic_C3_sq hV.hu_gt_half T hV.hLS hV.hD4_pos hV.hr2_hi
    have hval : 0 ≤ 2 * (w : ℝ) * (ss.D : ℝ) ^ 2 *
        ((16 * (1 - qVal ss.spec.uNum ss.spec.uDen) ^ 2 - 1) +
         (4 - 8 * (1 - qVal ss.spec.h2Num ss.spec.h2Den)) * ‖T.rho 1‖ ^ 2 - 2 * ‖T.rho 2‖ ^ 2 -
         4 * (‖T.rho 1‖ ^ 2) ^ 2 + 4 * ‖T.rho 1‖ ^ 2 * ‖T.rho 2‖ ^ 2 - (‖T.rho 2‖ ^ 2) ^ 2) :=
      mul_nonneg (mul_nonneg (by positivity) hD2_nn) hq
    have hB := hSS.hB0; have hc3 := hSS.hc3; push_cast
    linear_combination hval + 2 * (w : ℝ) * (ss.D : ℝ) * hB + 2 * (w : ℝ) * (ss.D : ℝ) * ‖T.rho 1‖ ^ 2 * hc3

  | eqBal c r s =>
    unfold addFarBlock
    simp only [KeyMap.eval_add]
    have heq := equilibrium_moment_zero T hV.hLS.heq (-r - s) r s
    push_cast
    linear_combination 2 * (ss.D : ℝ) ^ 2 * (c : ℝ) * heq

/-- Master Farkas soundness theorem for a Far-Region leaf:
if `checkFarCert ss blocks = true`, then NO valid linearly stable macrostate `T` exists in `ss.spec`! -/
theorem far_leaf_sound {m : ℕ} {ss : ScaledSpec} {T : Macrostate m}
    (hSS : ValidScaledSpec ss) (hV : ValidFarState ss.spec T)
    (blocks : List FarBlock) (hcheck : checkFarCert ss blocks = true) :
    False := by
  have hfold_nn : ∀ (bs : List FarBlock) (mp : KeyMap),
      mp.eval T ≤ (bs.foldl (fun acc blk => addFarBlock ss blk acc) mp).eval T := by
    intro bs
    induction bs with
    | nil => intro mp; exact le_refl _
    | cons b tl ih =>
      intro mp
      simp only [List.foldl_cons]
      exact le_trans (addFarBlock_nonneg hSS hV b mp) (ih _)
  let finalMap := blocks.foldl (fun acc blk => addFarBlock ss blk acc) .empty
  have h0_le : (0 : ℝ) ≤ finalMap.eval T := by
    simpa [KeyMap.eval] using hfold_nn blocks .empty
  have hle_score : finalMap.eval T ≤ (finalMap.farkasScore : ℝ) := finalMap.eval_le_farkasScore T
  unfold checkFarCert at hcheck
  have hlt_int : finalMap.farkasScore < 0 := decide_eq_true_eq.mp hcheck
  have hlt_real : (finalMap.farkasScore : ℝ) < 0 := by exact_mod_cast hlt_int
  linarith

end KuramotoSync.FarRelaxation

