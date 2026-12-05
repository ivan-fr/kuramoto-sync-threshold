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
  simp only [Int.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  exact_mod_cast T.hx_sum

lemma rho_neg (k : Int) : T.rho (-k) = starRingEnd ℂ (T.rho k) := by
  unfold Macrostate.rho
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Int.cast_neg, Complex.ofReal_neg]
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
  simp only [map_mul, map_add, Complex.conj_I, Complex.conj_ofReal, Int.cast_neg, Complex.ofReal_neg]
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
  dsimp only
  cases hnz : normList ms with
  | nil =>
    have h1 := prodRho_normList T ms
    rw [hnz] at h1
    simp [evalKey, ← h1]
  | cons x xs =>
    unfold minIntList
    dsimp only
    split
    · simp only [evalKey, prodRho_negList, Complex.conj_re]
      rw [← hnz, prodRho_normList]
    · simp only [evalKey]
      rw [← hnz, prodRho_normList]

lemma evalKey_canonN (a b : Int) (ms : List Int) :
    evalKey T (canonN a b ms) = (edgeMom T a b * prodRho T ms).re := by
  unfold canonN
  dsimp only
  have h1 : (edgeMom T a b * prodRho T (normList ms)).re = (edgeMom T a b * prodRho T ms).re := by
    rw [prodRho_normList]
  have h2 : (edgeMom T b a * prodRho T (normList ms)).re = (edgeMom T a b * prodRho T ms).re := by
    rw [edgeMom_symm, prodRho_normList]
  have h3 : (edgeMom T (-a) (-b) * prodRho T (negList (normList ms))).re = (edgeMom T a b * prodRho T ms).re := by
    rw [edgeMom_neg, prodRho_negList, prodRho_normList, ← map_mul, Complex.conj_re]
  have h4 : (edgeMom T (-b) (-a) * prodRho T (negList (normList ms))).re = (edgeMom T a b * prodRho T ms).re := by
    rw [edgeMom_symm, edgeMom_neg, prodRho_negList, prodRho_normList, ← map_mul, Complex.conj_re]
  have hmin : ∀ p q : Int × Int × List Int, minTriple p q = p ∨ minTriple p q = q := fun p q => by
    unfold minTriple; split <;> simp
  set c1 : Int × Int × List Int := (a, b, normList ms)
  set c2 : Int × Int × List Int := (b, a, normList ms)
  set c3 : Int × Int × List Int := (-a, -b, negList (normList ms))
  set c4 : Int × Int × List Int := (-b, -a, negList (normList ms))
  change evalKey T (.N (minTriple (minTriple c1 c2) (minTriple c3 c4)).1
    (minTriple (minTriple c1 c2) (minTriple c3 c4)).2.1
    (minTriple (minTriple c1 c2) (minTriple c3 c4)).2.2) = _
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

/-! ### 2. Ultra-Fast `Nat`-Keyed Canonicalizer & 8-Way Depth-3 Trie Accumulator -/

/-- Pack an integer `x ∈ [-31, 31]` into 6 bits (`0` for `0`, `33 + n` for `n+1`, `31 - n` for `-(n+1)`). -/
def toU6 : Int → Nat
  | .ofNat 0 => 0
  | .ofNat (n + 1) => 33 + n
  | .negSucc n => 31 - n

def negU6 (u : Nat) : Nat := if Nat.beq u 0 then 0 else 64 - u

def ofU6 (u : Nat) : Int := if Nat.beq u 0 then 0 else (u : Int) - 32

def pack4 (a b c d : Nat) : Nat := ((a * 64 + b) * 64 + c) * 64 + d

def sort2 (x y : Nat) : Nat × Nat :=
  if Nat.ble x y then (x, y) else (y, x)

/-- Kernel strictness helpers: force a `Nat` or `Int` expression to WHNF literal ONCE
so call-by-name evaluation never re-evaluates shared subterms. -/
@[inline] def forceNat {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

@[inline] def forceInt {α : Type} (z : Int) (f : Int → α) : α :=
  match z with
  | .ofNat 0 => f 0
  | .ofNat (k + 1) => f (.ofNat (k + 1))
  | .negSucc k => f (.negSucc k)

@[simp] lemma forceNat_eq {α : Type} (n : Nat) (f : Nat → α) : forceNat n f = f n := by
  cases n <;> rfl

@[simp] lemma forceInt_eq {α : Type} (z : Int) (f : Int → α) : forceInt z f = f z := by
  cases z with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

/-- Optimal 5-comparator sorting network on 4 6-bit integers, packed into 24 bits. -/
def packSort4 (a b c d : Nat) : Nat :=
  let (a1, b1) := sort2 a b
  let (c1, d1) := sort2 c d
  let (a2, c2) := sort2 a1 c1
  let (b2, d2) := sort2 b1 d1
  let (b3, c3) := sort2 b2 c2
  pack4 a2 b3 c3 d2

/-- Canonical 25-bit `Nat` key for `Re(ρ_a ρ_b ρ_c ρ_d)` (`0` for the constant key `1`). -/
def canonX4Nat (a b c d : Int) : Nat :=
  forceNat (toU6 a) fun au =>
  forceNat (toU6 b) fun bu =>
  forceNat (toU6 c) fun cu =>
  forceNat (toU6 d) fun du =>
  forceNat (packSort4 au bu cu du) fun p1 =>
  forceNat (packSort4 (negU6 au) (negU6 bu) (negU6 cu) (negU6 du)) fun p2 =>
    if Nat.ble p1 p2 then p1 * 2 else p2 * 2

/-- Canonical 25-bit `Nat` key for `Re(n_{a,b} ρ_r ρ_s)`. -/
def canonN2Nat (a b r s : Int) : Nat :=
  forceNat (toU6 a) fun au =>
  forceNat (toU6 b) fun bu =>
  forceNat (toU6 r) fun ru =>
  forceNat (toU6 s) fun su =>
  let (a1, b1) := if Nat.ble au bu then (au, bu) else (bu, au)
  let (r1, s1) := if Nat.ble ru su then (ru, su) else (su, ru)
  forceNat (pack4 a1 b1 r1 s1) fun p1 =>
  forceNat (negU6 a1) fun an =>
  forceNat (negU6 b1) fun bn =>
  let (a2, b2) := if Nat.ble an bn then (an, bn) else (bn, an)
  forceNat (negU6 r1) fun rn =>
  forceNat (negU6 s1) fun sn =>
  let (r2, s2) := if Nat.ble rn sn then (rn, sn) else (sn, rn)
  forceNat (pack4 a2 b2 r2 s2) fun p2 =>
    if Nat.ble p1 p2 then p1 * 2 + 1 else p2 * 2 + 1

/-- Decode a 25-bit `Nat` key back into a `MomentKey` (used only in soundness proofs, never in `decide +kernel`). -/
def decodeKey (k : Nat) : MomentKey :=
  let p := k / 2
  let d := ofU6 (p % 64)
  let c := ofU6 ((p / 64) % 64)
  let b := ofU6 ((p / 4096) % 64)
  let a := ofU6 ((p / 262144) % 64)
  if Nat.beq (k % 2) 0 then .X [a, b, c, d] else .N a b [c, d]

noncomputable def evalNatKey {m : ℕ} (T : Macrostate m) (k : Nat) : ℝ :=
  evalKey T (decodeKey k)

lemma toU6_lt64 {x : Int} (hlo : -31 ≤ x) (hhi : x ≤ 31) : toU6 x < 64 := by
  cases x with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast] at hlo hhi
    cases n with | zero => simp [toU6] | succ m => simp [toU6]; omega
  | negSucc n => simp [toU6]; omega

lemma ofU6_toU6 {x : Int} (hlo : -31 ≤ x) (hhi : x ≤ 31) : ofU6 (toU6 x) = x := by
  cases x with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast] at hlo hhi
    cases n with
    | zero => rfl
    | succ m =>
      dsimp only [toU6, ofU6]
      have hnz : Nat.beq (33 + m) 0 = false := by
        cases h : Nat.beq (33 + m) 0 with
        | false => rfl
        | true => exfalso; have := Nat.eq_of_beq_eq_true h; omega
      rw [hnz]; simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]; omega
  | negSucc n =>
    dsimp only [toU6, ofU6]
    have hnz : Nat.beq (31 - n) 0 = false := by
      cases h : Nat.beq (31 - n) 0 with
      | false => rfl
      | true => exfalso; have := Nat.eq_of_beq_eq_true h; omega
    rw [hnz]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

lemma negU6_lt64 {u : Nat} (hu : u < 64) : negU6 u < 64 := by
  unfold negU6
  cases h : Nat.beq u 0
  · have hnz : u ≠ 0 := by intro h0; subst h0; simp at h
    simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [↓reduceIte]; omega

lemma ofU6_negU6 {u : Nat} (hu : u < 64) : ofU6 (negU6 u) = - ofU6 u := by
  unfold negU6 ofU6
  cases h : Nat.beq u 0
  · have hnz : u ≠ 0 := by intro h0; subst h0; simp at h
    have hnz2 : Nat.beq (64 - u) 0 = false := by
      cases h2 : Nat.beq (64 - u) 0 with
      | false => rfl
      | true => exfalso; have := Nat.eq_of_beq_eq_true h2; omega
    simp only [Bool.false_eq_true, ↓reduceIte, hnz2]; omega
  · simp

lemma decodeKey_packX {a b c d : Nat} (ha : a < 64) (hb : b < 64) (hc : c < 64) (hd : d < 64) :
    decodeKey (pack4 a b c d * 2) = .X [ofU6 a, ofU6 b, ofU6 c, ofU6 d] := by
  unfold decodeKey pack4
  have h0 : Nat.beq ((((a * 64 + b) * 64 + c) * 64 + d) * 2 % 2) 0 = true := by
    rw [Nat.mul_mod_left]; rfl
  rw [h0]; simp only [↓reduceIte]
  have hp : (((a * 64 + b) * 64 + c) * 64 + d) * 2 / 2 = ((a * 64 + b) * 64 + c) * 64 + d :=
    Nat.mul_div_cancel _ (by omega)
  rw [hp]
  have hd' : (((a * 64 + b) * 64 + c) * 64 + d) % 64 = d := by omega
  have hc' : (((a * 64 + b) * 64 + c) * 64 + d) / 64 % 64 = c := by omega
  have hb' : (((a * 64 + b) * 64 + c) * 64 + d) / 4096 % 64 = b := by omega
  have ha' : (((a * 64 + b) * 64 + c) * 64 + d) / 262144 % 64 = a := by omega
  rw [ha', hb', hc', hd']

lemma decodeKey_packN {a b c d : Nat} (ha : a < 64) (hb : b < 64) (hc : c < 64) (hd : d < 64) :
    decodeKey (pack4 a b c d * 2 + 1) = .N (ofU6 a) (ofU6 b) [ofU6 c, ofU6 d] := by
  unfold decodeKey pack4
  have h1 : Nat.beq (((((a * 64 + b) * 64 + c) * 64 + d) * 2 + 1) % 2) 0 = false := by
    have : ((((a * 64 + b) * 64 + c) * 64 + d) * 2 + 1) % 2 = 1 := by omega
    rw [this]; rfl
  rw [h1]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hp : ((((a * 64 + b) * 64 + c) * 64 + d) * 2 + 1) / 2 = ((a * 64 + b) * 64 + c) * 64 + d := by omega
  rw [hp]
  have hd' : (((a * 64 + b) * 64 + c) * 64 + d) % 64 = d := by omega
  have hc' : (((a * 64 + b) * 64 + c) * 64 + d) / 64 % 64 = c := by omega
  have hb' : (((a * 64 + b) * 64 + c) * 64 + d) / 4096 % 64 = b := by omega
  have ha' : (((a * 64 + b) * 64 + c) * 64 + d) / 262144 % 64 = a := by omega
  rw [ha', hb', hc', hd']

lemma evalNatKey_zero {m : ℕ} (T : Macrostate m) : evalNatKey T 0 = 1 := by
  unfold evalNatKey decodeKey
  simp [evalKey, prodRho, ofU6, rho_zero]

lemma evalNatKey_packSort4 {m : ℕ} (T : Macrostate m) {a b c d : Nat}
    (ha : a < 64) (hb : b < 64) (hc : c < 64) (hd : d < 64) :
    evalNatKey T (packSort4 a b c d * 2) =
      (T.rho (ofU6 a) * T.rho (ofU6 b) * T.rho (ofU6 c) * T.rho (ofU6 d)).re := by
  have hswap : ∀ {x y u v : Nat}, x < 64 → y < 64 →
      sort2 x y = (u, v) →
      u < 64 ∧ v < 64 ∧ T.rho (ofU6 u) * T.rho (ofU6 v) = T.rho (ofU6 x) * T.rho (ofU6 y) := by
    intro x y u v hx hy h; unfold sort2 at h; split_ifs at h <;> cases h
    · exact ⟨hx, hy, rfl⟩
    · exact ⟨hy, hx, mul_comm _ _⟩
  simp only [packSort4]
  generalize hp1 : sort2 a b = p1
  rcases p1 with ⟨a1, b1⟩
  generalize hp2 : sort2 c d = p2
  rcases p2 with ⟨c1, d1⟩
  generalize hp3 : sort2 a1 c1 = p3
  rcases p3 with ⟨a2, c2⟩
  generalize hp4 : sort2 b1 d1 = p4
  rcases p4 with ⟨b2, d2⟩
  generalize hp5 : sort2 b2 c2 = p5
  rcases p5 with ⟨b3, c3⟩
  obtain ⟨ha1, hb1, hab1⟩ := hswap ha hb hp1
  obtain ⟨hc1, hd1, hcd1⟩ := hswap hc hd hp2
  obtain ⟨ha2, hc2, hac2⟩ := hswap ha1 hc1 hp3
  obtain ⟨hb2, hd2, hbd2⟩ := hswap hb1 hd1 hp4
  obtain ⟨hb3, hc3, hbc3⟩ := hswap hb2 hc2 hp5
  unfold evalNatKey
  rw [decodeKey_packX ha2 hb3 hc3 hd2]
  simp only [evalKey, prodRho, mul_one]
  apply congr_arg Complex.re
  calc T.rho (ofU6 a2) * (T.rho (ofU6 b3) * (T.rho (ofU6 c3) * T.rho (ofU6 d2)))
      = T.rho (ofU6 a2) * (T.rho (ofU6 b3) * T.rho (ofU6 c3)) * T.rho (ofU6 d2) := by ring
    _ = T.rho (ofU6 a2) * (T.rho (ofU6 b2) * T.rho (ofU6 c2)) * T.rho (ofU6 d2) := by rw [hbc3]
    _ = (T.rho (ofU6 a2) * T.rho (ofU6 c2)) * (T.rho (ofU6 b2) * T.rho (ofU6 d2)) := by ring
    _ = (T.rho (ofU6 a1) * T.rho (ofU6 c1)) * (T.rho (ofU6 b1) * T.rho (ofU6 d1)) := by rw [hac2, hbd2]
    _ = (T.rho (ofU6 a1) * T.rho (ofU6 b1)) * (T.rho (ofU6 c1) * T.rho (ofU6 d1)) := by ring
    _ = (T.rho (ofU6 a) * T.rho (ofU6 b)) * (T.rho (ofU6 c) * T.rho (ofU6 d)) := by rw [hab1, hcd1]
    _ = T.rho (ofU6 a) * T.rho (ofU6 b) * T.rho (ofU6 c) * T.rho (ofU6 d) := by ring

lemma evalNatKey_canonX4 {m : ℕ} (T : Macrostate m) {a b c d : Int}
    (ha1 : -31 ≤ a) (ha2 : a ≤ 31) (hb1 : -31 ≤ b) (hb2 : b ≤ 31)
    (hc1 : -31 ≤ c) (hc2 : c ≤ 31) (hd1 : -31 ≤ d) (hd2 : d ≤ 31) :
    evalNatKey T (canonX4Nat a b c d) = (prodRho T [a, b, c, d]).re := by
  have hau := toU6_lt64 ha1 ha2; have hbu := toU6_lt64 hb1 hb2
  have hcu := toU6_lt64 hc1 hc2; have hdu := toU6_lt64 hd1 hd2
  unfold canonX4Nat; simp only [forceNat_eq]
  split_ifs
  · rw [evalNatKey_packSort4 T hau hbu hcu hdu, ofU6_toU6 ha1 ha2, ofU6_toU6 hb1 hb2,
      ofU6_toU6 hc1 hc2, ofU6_toU6 hd1 hd2]
    simp only [prodRho, mul_one]; congr 1; ring
  · rw [evalNatKey_packSort4 T (negU6_lt64 hau) (negU6_lt64 hbu) (negU6_lt64 hcu) (negU6_lt64 hdu),
      ofU6_negU6 hau, ofU6_negU6 hbu, ofU6_negU6 hcu, ofU6_negU6 hdu,
      ofU6_toU6 ha1 ha2, ofU6_toU6 hb1 hb2, ofU6_toU6 hc1 hc2, ofU6_toU6 hd1 hd2]
    simp only [rho_neg, prodRho, mul_one]
    have hconj : starRingEnd ℂ (T.rho a) * starRingEnd ℂ (T.rho b) * starRingEnd ℂ (T.rho c) * starRingEnd ℂ (T.rho d) =
        starRingEnd ℂ (T.rho a * (T.rho b * (T.rho c * T.rho d))) := by
      simp only [map_mul]; ring
    rw [hconj, Complex.conj_re]

lemma evalNatKey_canonN2 {m : ℕ} (T : Macrostate m) {a b r s : Int}
    (ha1 : -31 ≤ a) (ha2 : a ≤ 31) (hb1 : -31 ≤ b) (hb2 : b ≤ 31)
    (hr1 : -31 ≤ r) (hr2 : r ≤ 31) (hs1 : -31 ≤ s) (hs2 : s ≤ 31) :
    evalNatKey T (canonN2Nat a b r s) = (edgeMom T a b * prodRho T [r, s]).re := by
  have hau := toU6_lt64 ha1 ha2; have hbu := toU6_lt64 hb1 hb2
  have hru := toU6_lt64 hr1 hr2; have hsu := toU6_lt64 hs1 hs2
  have hpairE : ∀ {x y u v : Nat}, x < 64 → y < 64 →
      (if Nat.ble x y then (x, y) else (y, x)) = (u, v) →
      u < 64 ∧ v < 64 ∧ edgeMom T (ofU6 u) (ofU6 v) = edgeMom T (ofU6 x) (ofU6 y) := by
    intro x y u v hx hy h; split_ifs at h <;> cases h
    · exact ⟨hx, hy, rfl⟩
    · exact ⟨hy, hx, edgeMom_symm T _ _⟩
  have hpairR : ∀ {x y u v : Nat}, x < 64 → y < 64 →
      (if Nat.ble x y then (x, y) else (y, x)) = (u, v) →
      u < 64 ∧ v < 64 ∧ T.rho (ofU6 u) * T.rho (ofU6 v) = T.rho (ofU6 x) * T.rho (ofU6 y) := by
    intro x y u v hx hy h; split_ifs at h <;> cases h
    · exact ⟨hx, hy, rfl⟩
    · exact ⟨hy, hx, mul_comm _ _⟩
  simp only [canonN2Nat, forceNat_eq]
  generalize hp1 : (if Nat.ble (toU6 a) (toU6 b) then (toU6 a, toU6 b) else (toU6 b, toU6 a)) = p1
  rcases p1 with ⟨a1, b1⟩
  generalize hq1 : (if Nat.ble (toU6 r) (toU6 s) then (toU6 r, toU6 s) else (toU6 s, toU6 r)) = q1
  rcases q1 with ⟨r1, s1⟩
  generalize hp2 : (if Nat.ble (negU6 a1) (negU6 b1) then (negU6 a1, negU6 b1) else (negU6 b1, negU6 a1)) = p2
  rcases p2 with ⟨a2, b2⟩
  generalize hq2 : (if Nat.ble (negU6 r1) (negU6 s1) then (negU6 r1, negU6 s1) else (negU6 s1, negU6 r1)) = q2
  rcases q2 with ⟨r2, s2⟩
  obtain ⟨ha1', hb1', he1⟩ := hpairE hau hbu hp1
  obtain ⟨hr1', hs1', hr1''⟩ := hpairR hru hsu hq1
  obtain ⟨ha2', hb2', he2⟩ := hpairE (negU6_lt64 ha1') (negU6_lt64 hb1') hp2
  obtain ⟨hr2', hs2', hr2''⟩ := hpairR (negU6_lt64 hr1') (negU6_lt64 hs1') hq2
  split_ifs
  · unfold evalNatKey
    rw [decodeKey_packN ha1' hb1' hr1' hs1']
    simp only [evalKey, prodRho, mul_one, he1, hr1'',
      ofU6_toU6 ha1 ha2, ofU6_toU6 hb1 hb2, ofU6_toU6 hr1 hr2, ofU6_toU6 hs1 hs2]
  · unfold evalNatKey
    rw [decodeKey_packN ha2' hb2' hr2' hs2']
    simp only [evalKey, prodRho, mul_one, he2, hr2'',
      ofU6_negU6 ha1', ofU6_negU6 hb1', ofU6_negU6 hr1', ofU6_negU6 hs1',
      edgeMom_neg, rho_neg]
    have hconj : starRingEnd ℂ (edgeMom T (ofU6 a1) (ofU6 b1)) *
        (starRingEnd ℂ (T.rho (ofU6 r1)) * starRingEnd ℂ (T.rho (ofU6 s1))) =
        starRingEnd ℂ (edgeMom T (ofU6 a1) (ofU6 b1) * (T.rho (ofU6 r1) * T.rho (ofU6 s1))) := by
      simp only [map_mul]
    rw [hconj, Complex.conj_re, he1, hr1'',
      ofU6_toU6 ha1 ha2, ofU6_toU6 hb1 hb2, ofU6_toU6 hr1 hr2, ofU6_toU6 hs1 hs2]

/-- 8-way lazy radix hash trie (depth 3 = 512 buckets) mapping packed `Nat` keys to `Int`. -/
inductive KeyMap : Type
  | empty
  | leaf (xs : List (Nat × Int))
  | br8 (c0 c1 c2 c3 c4 c5 c6 c7 : KeyMap)

def addAssoc (k : Nat) (dv : Int) : List (Nat × Int) → List (Nat × Int)
  | [] => [(k, dv)]
  | (k0, v0) :: rest =>
    if Nat.beq k k0 then
      match v0 + dv with
      | .ofNat 0 => rest
      | .ofNat (n + 1) => (k0, .ofNat (n + 1)) :: rest
      | .negSucc n => (k0, .negSucc n) :: rest
    else (k0, v0) :: addAssoc k dv rest

def addTrie8 : Nat → Nat → Nat → Int → KeyMap → KeyMap
  | 0, _, k, dv, .empty => .leaf [(k, dv)]
  | 0, _, k, dv, .leaf xs => .leaf (addAssoc k dv xs)
  | 0, _, k, dv, t => .br8 (.leaf [(k, dv)]) t .empty .empty .empty .empty .empty .empty
  | d + 1, h, k, dv, .empty =>
    forceNat (h / 8) fun q =>
    match h % 8 with
    | 0 => .br8 (addTrie8 d q k dv .empty) .empty .empty .empty .empty .empty .empty .empty
    | 1 => .br8 .empty (addTrie8 d q k dv .empty) .empty .empty .empty .empty .empty .empty
    | 2 => .br8 .empty .empty (addTrie8 d q k dv .empty) .empty .empty .empty .empty .empty
    | 3 => .br8 .empty .empty .empty (addTrie8 d q k dv .empty) .empty .empty .empty .empty
    | 4 => .br8 .empty .empty .empty .empty (addTrie8 d q k dv .empty) .empty .empty .empty
    | 5 => .br8 .empty .empty .empty .empty .empty (addTrie8 d q k dv .empty) .empty .empty
    | 6 => .br8 .empty .empty .empty .empty .empty .empty (addTrie8 d q k dv .empty) .empty
    | _ => .br8 .empty .empty .empty .empty .empty .empty .empty (addTrie8 d q k dv .empty)
  | d + 1, h, k, dv, .br8 c0 c1 c2 c3 c4 c5 c6 c7 =>
    forceNat (h / 8) fun q =>
    match h % 8 with
    | 0 => .br8 (addTrie8 d q k dv c0) c1 c2 c3 c4 c5 c6 c7
    | 1 => .br8 c0 (addTrie8 d q k dv c1) c2 c3 c4 c5 c6 c7
    | 2 => .br8 c0 c1 (addTrie8 d q k dv c2) c3 c4 c5 c6 c7
    | 3 => .br8 c0 c1 c2 (addTrie8 d q k dv c3) c4 c5 c6 c7
    | 4 => .br8 c0 c1 c2 c3 (addTrie8 d q k dv c4) c5 c6 c7
    | 5 => .br8 c0 c1 c2 c3 c4 (addTrie8 d q k dv c5) c6 c7
    | 6 => .br8 c0 c1 c2 c3 c4 c5 (addTrie8 d q k dv c6) c7
    | _ => .br8 c0 c1 c2 c3 c4 c5 c6 (addTrie8 d q k dv c7)
  | _ + 1, _, k, dv, .leaf xs => .leaf (addAssoc k dv xs)

def hashNat (k : Nat) : Nat := (k * 2654435761) / 65536

/-- Add `(k, dv)` to `KeyMap` (no-op if `dv = 0`). -/
def KeyMap.add (t : KeyMap) (k : Nat) (dv : Int) : KeyMap :=
  match dv with
  | .ofNat 0 => t
  | .ofNat (n + 1) =>
    forceNat k fun kf =>
      forceNat (hashNat kf) fun hf =>
        addTrie8 3 hf kf (.ofNat (n + 1)) t
  | .negSucc n =>
    forceNat k fun kf =>
      forceNat (hashNat kf) fun hf =>
        addTrie8 3 hf kf (.negSucc n) t

noncomputable def evalAssoc {m : ℕ} (T : Macrostate m) : List (Nat × Int) → ℝ
  | [] => 0
  | (k, v) :: xs => (v : ℝ) * evalNatKey T k + evalAssoc T xs

/-- Total real value represented by a `KeyMap`: `∑_{(k, v)} v * evalNatKey T k`. -/
noncomputable def KeyMap.eval {m : ℕ} (T : Macrostate m) : KeyMap → ℝ
  | .empty => 0
  | .leaf xs => evalAssoc T xs
  | .br8 c0 c1 c2 c3 c4 c5 c6 c7 =>
    c0.eval T + c1.eval T + c2.eval T + c3.eval T +
    c4.eval T + c5.eval T + c6.eval T + c7.eval T

def scoreAssoc : List (Nat × Int) → Int
  | [] => 0
  | (k, v) :: xs =>
    (if Nat.beq k 0 then v else Int.ofNat v.natAbs) + scoreAssoc xs

/-- Constant term `b_0` (entry at `0`) plus `∑_{k ≠ 0} |v|`. -/
def KeyMap.farkasScore : KeyMap → Int
  | .empty => 0
  | .leaf xs => scoreAssoc xs
  | .br8 c0 c1 c2 c3 c4 c5 c6 c7 =>
    c0.farkasScore + c1.farkasScore + c2.farkasScore + c3.farkasScore +
    c4.farkasScore + c5.farkasScore + c6.farkasScore + c7.farkasScore

lemma evalAssoc_addAssoc {m : ℕ} (T : Macrostate m) (k : Nat) (dv : Int) :
    ∀ xs : List (Nat × Int),
      evalAssoc T (addAssoc k dv xs) = evalAssoc T xs + (dv : ℝ) * evalNatKey T k
  | [] => by simp [addAssoc, evalAssoc]
  | (k0, v0) :: rest => by
    unfold addAssoc
    cases h : Nat.beq k k0
    · simp only [Bool.false_eq_true, ↓reduceIte, evalAssoc, evalAssoc_addAssoc T k dv rest]; ring
    · have hk : k = k0 := Nat.eq_of_beq_eq_true h
      subst hk
      simp only [↓reduceIte, evalAssoc]
      cases hs : v0 + dv with
      | ofNat n =>
        cases n with
        | zero =>
          have h0 : (v0 : ℝ) + (dv : ℝ) = 0 := by
            have : v0 + dv = 0 := hs
            exact_mod_cast this
          linear_combination -evalNatKey T k * h0
        | succ m =>
          have hcast : ((Int.ofNat (m + 1) : Int) : ℝ) = (v0 : ℝ) + (dv : ℝ) := by
            rw [← hs]; push_cast; rfl
          simp only [evalAssoc, hcast]; ring
      | negSucc m =>
        have hcast : ((Int.negSucc m : Int) : ℝ) = (v0 : ℝ) + (dv : ℝ) := by
          rw [← hs]; push_cast; rfl
        simp only [evalAssoc, hcast]; ring

lemma addTrie8_eval {m : ℕ} (T : Macrostate m) (d : Nat) (h : Nat) (k : Nat) (dv : Int) (t : KeyMap) :
    (addTrie8 d h k dv t).eval T = t.eval T + (dv : ℝ) * evalNatKey T k := by
  induction d generalizing h t with
  | zero =>
    cases t with
    | empty => simp [addTrie8, KeyMap.eval, evalAssoc]
    | leaf xs => simp [addTrie8, KeyMap.eval, evalAssoc_addAssoc]
    | br8 c0 c1 c2 c3 c4 c5 c6 c7 => simp [addTrie8, KeyMap.eval, evalAssoc]; ring
  | succ d ih =>
    cases t with
    | empty =>
      unfold addTrie8; simp only [forceNat_eq]
      split <;> simp [KeyMap.eval, ih]
    | leaf xs => simp [addTrie8, KeyMap.eval, evalAssoc_addAssoc]
    | br8 c0 c1 c2 c3 c4 c5 c6 c7 =>
      unfold addTrie8; simp only [forceNat_eq]
      split <;> simp [KeyMap.eval, ih] <;> ring

lemma KeyMap.eval_add {m : ℕ} (T : Macrostate m) (k : Nat) (dv : Int) (t : KeyMap) :
    (t.add k dv).eval T = t.eval T + (dv : ℝ) * evalNatKey T k := by
  unfold KeyMap.add
  cases dv with
  | ofNat n =>
    cases n with
    | zero =>
      simp only [Int.ofNat_eq_natCast, Nat.cast_zero, Int.cast_zero, zero_mul, add_zero]
    | succ n =>
      simp only [forceNat_eq]
      exact addTrie8_eval T 3 (hashNat k) k (.ofNat (n + 1)) t
  | negSucc n =>
    simp only [forceNat_eq]
    exact addTrie8_eval T 3 (hashNat k) k (.negSucc n) t

lemma evalAssoc_le_scoreAssoc {m : ℕ} (T : Macrostate m) :
    ∀ xs : List (Nat × Int), evalAssoc T xs ≤ (scoreAssoc xs : ℝ)
  | [] => by simp [evalAssoc, scoreAssoc]
  | (k, v) :: rest => by
    simp only [evalAssoc, scoreAssoc, Int.cast_add]
    have hrest := evalAssoc_le_scoreAssoc T rest
    have hhead : (v : ℝ) * evalNatKey T k ≤
        ((if Nat.beq k 0 then v else Int.ofNat v.natAbs : Int) : ℝ) := by
      cases hk : Nat.beq k 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hb := abs_evalKey_le_one T (decodeKey k)
        have h1 : (v : ℝ) * evalNatKey T k ≤ |(v : ℝ)| := by
          calc (v : ℝ) * evalNatKey T k
              ≤ |(v : ℝ) * evalNatKey T k| := le_abs_self _
            _ = |(v : ℝ)| * |evalNatKey T k| := abs_mul _ _
            _ ≤ |(v : ℝ)| * 1 := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
            _ = |(v : ℝ)| := mul_one _
        have hcast : ((Int.ofNat v.natAbs : Int) : ℝ) = |(v : ℝ)| := by
          have hnn : (0 : ℝ) ≤ (v.natAbs : ℝ) := Nat.cast_nonneg v.natAbs
          rcases Int.natAbs_eq v with hv | hv
          · conv_rhs => rw [hv]
            simp only [Int.ofNat_eq_natCast, Int.cast_natCast, abs_of_nonneg hnn]
          · conv_rhs => rw [hv]
            simp only [Int.ofNat_eq_natCast, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg hnn]
        simpa [hcast] using h1
      · have hk0 : k = 0 := Nat.eq_of_beq_eq_true hk
        subst hk0
        simp [evalNatKey_zero]
    linarith

lemma KeyMap.eval_le_farkasScore {m : ℕ} (T : Macrostate m) (t : KeyMap) :
    t.eval T ≤ (t.farkasScore : ℝ) := by
  induction t with
  | empty => simp [KeyMap.eval, KeyMap.farkasScore]
  | leaf xs => exact evalAssoc_le_scoreAssoc T xs
  | br8 c0 c1 c2 c3 c4 c5 c6 c7 ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    simp only [KeyMap.eval, KeyMap.farkasScore, Int.cast_add]; linarith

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
noncomputable def qVal (num : Int) (den : Nat) : ℝ := (num : ℝ) / (den : ℝ)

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
    unfold evalLoc
    have h := hV.hD4_lo
    unfold Macrostate.D4 at h
    linarith
  | dHi =>
    unfold evalLoc
    have h := hV.hD4_hi
    unfold Macrostate.D4 at h
    linarith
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
  simp only [prodRho, mul_one, rho_neg, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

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

/-- Generic rank-1 sum-of-squares PSD matrix `Y = ∑_{(w, skip, u)} w * (u_full u_full^T)`
where `u_full = replicate skip 0 ++ u` (pivoted Cholesky / `LDL^T` representation with leading zeros skipped!). -/
abbrev Rank1Terms := List (Nat × Nat × List Int)

/-- Accumulate `c * u_j` into a row list (100% structural recursion, strict integer arithmetic). -/
def addRowProd (c : Int) : List Int → List Int → List Int
  | [], acc => acc
  | uj :: us, [] =>
    forceInt (c * uj) fun v => v :: addRowProd c us []
  | uj :: us, a :: acc =>
    forceInt (a + c * uj) fun v => v :: addRowProd c us acc

/-- Accumulate `w * (u_i * u_j)` (with off-diagonal factor `2`) into an upper-triangular
`List (List Int)` with zero indexing, strict integer forcing, and skipping zero entries `u_i = 0`. -/
def addOuterUpper (w : Int) : List Int → List (List Int) → List (List Int)
  | [], acc => acc
  | ui :: us, [] =>
    match ui with
    | .ofNat 0 => [] :: addOuterUpper w us []
    | _ =>
      forceInt (w * ui) fun wui =>
        forceInt (wui * ui) fun diag =>
          forceInt (2 * wui) fun off =>
            (diag :: addRowProd off us []) :: addOuterUpper w us []
  | ui :: us, row :: rows =>
    match ui with
    | .ofNat 0 => row :: addOuterUpper w us rows
    | _ =>
      forceInt (w * ui) fun wui =>
        forceInt (2 * wui) fun off =>
          let row' := match row with
            | [] => forceInt (wui * ui) fun diag => diag :: addRowProd off us []
            | a :: rest => forceInt (a + wui * ui) fun diag => diag :: addRowProd off us rest
          row' :: addOuterUpper w us rows

/-- Skip `skip` leading zero rows before calling `addOuterUpper`. -/
def addOuterUpperSkip (w : Int) : Nat → List Int → List (List Int) → List (List Int)
  | 0, us, acc => addOuterUpper w us acc
  | k + 1, us, [] => [] :: addOuterUpperSkip w k us []
  | k + 1, us, row :: rows => row :: addOuterUpperSkip w k us rows

/-- Build the upper-triangular sum `Y_{ij} = (1 if i=j else 2) * ∑_{(w,skip,u)} w * uFull_i * uFull_j`. -/
def buildUpperTri (terms : Rank1Terms) : List (List Int) :=
  terms.foldl (fun acc (w, skip, u) => addOuterUpperSkip (w : Int) skip u acc) []

/-- Fold a single upper-triangle row starting at column `j`. -/
def foldUpperRow {α : Type} (n i j : Nat) (f : Nat → Nat → Int → α → α) :
    List Int → α → α
  | [], acc => acc
  | mult :: ms, acc =>
    if j < n then
      let acc' := match mult with
        | .ofNat 0 => acc
        | .ofNat (k + 1) => f i j (.ofNat (k + 1)) acc
        | .negSucc k => f i j (.negSucc k) acc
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

/-- Accumulate `Y_{ij} = ∑_{(w, skip, u) ∈ terms} w * uFull_i * uFull_j` for upper-triangle pairs `i ≤ j`. -/
def foldUpperTri {α : Type} (n : Nat) (terms : Rank1Terms)
    (f : Nat → Nat → Int → α → α) (acc : α) : α :=
  foldUpperMat n 0 f (buildUpperTri terms) acc

/-- Pure structural upper-triangle fold directly over `basis : List β` (ZERO `Array`, ZERO `getD`!). -/
def foldUpperRowList {β α : Type} (bi : β) (f : β → β → Int → α → α) :
    List β → List Int → α → α
  | [], _, acc => acc
  | _, [], acc => acc
  | bj :: bjs, mult :: ms, acc =>
    let acc' := match mult with
      | .ofNat 0 => acc
      | .ofNat (n + 1) => f bi bj (.ofNat (n + 1)) acc
      | .negSucc n => f bi bj (.negSucc n) acc
    foldUpperRowList bi f bjs ms acc'

def foldUpperMatList {β α : Type} (f : β → β → Int → α → α) :
    List β → List (List Int) → α → α
  | [], _, acc => acc
  | _, [], acc => acc
  | bi :: bis, row :: rows, acc =>
    foldUpperMatList f bis rows (foldUpperRowList bi f (bi :: bis) row acc)

def foldUpperList {β α : Type} (basis : List β) (terms : Rank1Terms)
    (f : β → β → Int → α → α) (acc : α) : α :=
  foldUpperMatList f basis (buildUpperTri terms) acc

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

/-- Fast range check `-12 ≤ x ≤ 12` ensuring all derived Fourier frequencies stay strictly within `[-31, 31]`. -/
def inBnd : Int → Bool
  | .ofNat n => Nat.ble n 12
  | .negSucc n => Nat.ble n 11

def validFarBlock : FarBlock → Bool
  | .massGram bas _ | .phaseGram bas _ | .degGram bas _ | .diagGram bas _
  | .hessGram bas _ | .dloEdgeSym _ bas _ | .dloCompSym _ bas _ =>
    bas.all fun (a, b) => inBnd a && inBnd b
  | .edgeSymGram _ bas _ | .compSymGram _ bas _ =>
    bas.all fun (a, b, r) => inBnd a && inBnd b && inBnd r
  | .dloHess1 _ k => inBnd k
  | .dloDeg0 _ | .dloDiag0 _ | .pairLoc _ _ _ | .quarticC3 _ => true
  | .toeplitzLoc _ n _ => Nat.ble n 12
  | .phaseLoc _ _ j => inBnd j
  | .eqBal _ r s => inBnd r && inBnd s

/-- Accumulate a single `FarBlock` into `KeyMap`, with uniform factor `2 * D^2` so EVERY
single block (including `pairLoc` and `dloDeg0`!) has pure exact `Int` coefficients! -/
def addFarBlock (ss : ScaledSpec) (blk : FarBlock) (mp : KeyMap) : KeyMap :=
  let D : Int := ss.D
  forceInt (D * D) fun D2 =>
  forceInt (2 * D2) fun twoD2 =>
  match blk with
  | .massGram basis terms =>
    foldUpperList basis terms (fun (a, b) (c, d) mult m =>
      m.add (canonX4Nat (-a) (-b) c d) (twoD2 * mult)) mp
  | .edgeSymGram isOdd basis terms =>
    let eps := epsOf isOdd
    forceInt (D2 * eps) fun D2e =>
    foldUpperList basis terms (fun (a, b, r) (c, d, s) mult m =>
      let m := m.add (canonN2Nat (c - a) (d - b) (-r) s) (D2 * mult)
      m.add (canonN2Nat (d - a) (c - b) (-r) s) (D2e * mult)) mp
  | .compSymGram isOdd basis terms =>
    let eps := epsOf isOdd
    forceInt (D2 * eps) fun D2e =>
    forceInt (-D2) fun mD2 =>
    forceInt (-D2e) fun mD2e =>
    foldUpperList basis terms (fun (a, b, r) (c, d, s) mult m =>
      let m := m.add (canonX4Nat (c - a) (d - b) (-r) s) (D2 * mult)
      let m := m.add (canonX4Nat (d - a) (c - b) (-r) s) (D2e * mult)
      let m := m.add (canonN2Nat (c - a) (d - b) (-r) s) (mD2 * mult)
      m.add (canonN2Nat (d - a) (c - b) (-r) s) (mD2e * mult)) mp
  | .phaseGram basis terms =>
    foldUpperList basis terms (fun (k, r) (l, s) mult m =>
      m.add (canonX4Nat (l - k) (-r) s 0) (twoD2 * mult)) mp
  | .degGram basis terms =>
    forceInt (-2 * D * ss.uS) fun m2Du =>
    foldUpperList basis terms (fun (k, r) (l, s) mult m =>
      let m := m.add (canonN2Nat (l - k) 0 (-r) s) (twoD2 * mult)
      m.add (canonX4Nat (l - k) (-r) s 0) (m2Du * mult)) mp
  | .diagGram basis terms =>
    foldUpperList basis terms (fun (k, r) (l, s) mult m =>
      let m := m.add (canonN2Nat (l - k + 1) (-1) (-r) s) (D2 * mult)
      m.add (canonN2Nat (l - k - 1) 1 (-r) s) (D2 * mult)) mp
  | .hessGram basis terms =>
    forceInt (-D2) fun mD2 =>
    foldUpperList basis terms (fun (k, r) (l, s) mult m =>
      let m := m.add (canonN2Nat (l - k + 1) (-1) (-r) s) (D2 * mult)
      let m := m.add (canonN2Nat (-k + 1) (l - 1) (-r) s) (mD2 * mult)
      let m := m.add (canonN2Nat (l - k - 1) 1 (-r) s) (D2 * mult)
      m.add (canonN2Nat (-k - 1) (l + 1) (-r) s) (mD2 * mult)) mp
  | .dloEdgeSym isOdd basis terms =>
    let eps := epsOf isOdd
    forceInt (D * ss.dLoS) fun Db0 =>
    forceInt (Db0 * eps) fun Db0e =>
    forceInt (-D2) fun mD2 =>
    forceInt (-D2 * eps) fun mD2e =>
    foldUpperList basis terms (fun (a, b) (c, d) mult m =>
      let m := m.add (canonN2Nat (c - a) (d - b) 0 0) (Db0 * mult)
      let m := m.add (canonN2Nat (d - a) (c - b) 0 0) (Db0e * mult)
      let m := m.add (canonN2Nat (c - a) (d - b) 4 (-4)) (mD2 * mult)
      m.add (canonN2Nat (d - a) (c - b) 4 (-4)) (mD2e * mult)) mp
  | .dloCompSym isOdd basis terms =>
    let eps := epsOf isOdd
    forceInt (D * ss.dLoS) fun Db0 =>
    forceInt (Db0 * eps) fun Db0e =>
    forceInt (-Db0) fun mDb0 =>
    forceInt (-Db0e) fun mDb0e =>
    forceInt (-D2) fun mD2 =>
    forceInt (-D2 * eps) fun mD2e =>
    forceInt (D2 * eps) fun D2e =>
    foldUpperList basis terms (fun (a, b) (c, d) mult m =>
      let m := m.add (canonX4Nat (c - a) (d - b) 0 0) (Db0 * mult)
      let m := m.add (canonX4Nat (d - a) (c - b) 0 0) (Db0e * mult)
      let m := m.add (canonN2Nat (c - a) (d - b) 0 0) (mDb0 * mult)
      let m := m.add (canonN2Nat (d - a) (c - b) 0 0) (mDb0e * mult)
      let m := m.add (canonX4Nat (c - a) (d - b) 4 (-4)) (mD2 * mult)
      let m := m.add (canonX4Nat (d - a) (c - b) 4 (-4)) (mD2e * mult)
      let m := m.add (canonN2Nat (c - a) (d - b) 4 (-4)) (D2 * mult)
      m.add (canonN2Nat (d - a) (c - b) 4 (-4)) (D2e * mult)) mp
  | .dloHess1 w k =>
    let wi : Int := w
    let b0 := ss.dLoS
    let m := mp.add (canonN2Nat 1 (-1) 0 0) (D * b0 * wi)
    let m := m.add (canonN2Nat (-k + 1) (k - 1) 0 0) (-D * b0 * wi)
    let m := m.add (canonN2Nat (-1) 1 0 0) (D * b0 * wi)
    let m := m.add (canonN2Nat (-k - 1) (k + 1) 0 0) (-D * b0 * wi)
    let m := m.add (canonN2Nat 1 (-1) 4 (-4)) (-D2 * wi)
    let m := m.add (canonN2Nat (-k + 1) (k - 1) 4 (-4)) (D2 * wi)
    let m := m.add (canonN2Nat (-1) 1 4 (-4)) (-D2 * wi)
    m.add (canonN2Nat (-k - 1) (k + 1) 4 (-4)) (D2 * wi)
  | .dloDeg0 w =>
    let wi : Int := w
    let b0 := ss.dLoS
    let m := mp.add (canonN2Nat 0 0 0 0) (2 * D * b0 * wi)
    let m := m.add 0 (-2 * ss.uS * b0 * wi)
    let m := m.add (canonN2Nat 0 0 4 (-4)) (-twoD2 * wi)
    m.add (canonX4Nat 4 (-4) 0 0) (2 * D * ss.uS * wi)
  | .dloDiag0 w =>
    let wi : Int := w
    let b0 := ss.dLoS
    let m := mp.add (canonN2Nat 1 (-1) 0 0) (2 * D * b0 * wi)
    m.add (canonN2Nat 1 (-1) 4 (-4)) (-twoD2 * wi)
  | .toeplitzLoc loc n terms =>
    let (b0, ws) := locScaledTerms ss loc
    forceInt (2 * D) fun twoD =>
    forceInt (twoD * b0) fun twoDb0 =>
    foldUpperTri n terms (fun i j mult m =>
      forceInt ((j : Int) - (i : Int)) fun diff =>
      forceInt (twoD * mult) fun twoDm =>
      let m := m.add (canonX4Nat diff (-diff) 0 0) (twoDb0 * mult)
      ws.foldl (fun acc (k, wk) => acc.add (canonX4Nat diff (-diff) k (-k)) (twoDm * wk)) m) mp
  | .phaseLoc w loc j =>
    let wi : Int := w
    let (b0, ws) := locScaledTerms ss loc
    let m := mp.add (canonX4Nat j (-j) 0 0) (2 * D * b0 * wi)
    ws.foldl (fun acc (k, wk) => acc.add (canonX4Nat j (-j) k (-k)) ((2 * D * wi) * wk)) m
  | .pairLoc w loc1 loc2 =>
    let wi : Int := w
    let (b1, w1) := locScaledTerms ss loc1
    let (b2, w2) := locScaledTerms ss loc2
    let m := mp.add 0 (2 * b1 * b2 * wi)
    let m := w1.foldl (fun acc (m1, c1) => acc.add (canonX4Nat m1 (-m1) 0 0) (2 * c1 * b2 * wi)) m
    let m := w2.foldl (fun acc (m2, c2) => acc.add (canonX4Nat m2 (-m2) 0 0) (2 * b1 * c2 * wi)) m
    w1.foldl (fun acc (m1, c1) =>
      w2.foldl (fun acc2 (m2, c2) => acc2.add (canonX4Nat m1 (-m1) m2 (-m2)) (2 * c1 * c2 * wi)) acc) m
  | .quarticC3 w =>
    let wi : Int := w
    let m := mp.add 0 (2 * D * ss.B0S * wi)
    let m := m.add (canonX4Nat 1 (-1) 0 0) (2 * D * ss.c3_1S * wi)
    let m := m.add (canonX4Nat 2 (-2) 0 0) (-4 * D2 * wi)
    let m := m.add (canonX4Nat 1 (-1) 1 (-1)) (-8 * D2 * wi)
    let m := m.add (canonX4Nat 1 (-1) 2 (-2)) (8 * D2 * wi)
    m.add (canonX4Nat 2 (-2) 2 (-2)) (-2 * D2 * wi)
  | .eqBal c r s =>
    let m_freq := -r - s
    let m := mp.add (canonN2Nat (m_freq + 1) (-1) r s) (twoD2 * c)
    m.add (canonN2Nat (m_freq - 1) 1 r s) (-twoD2 * c)

/-- Top-level computable boolean Farkas certificate checker for ONE Far-Region leaf! -/
def checkFarCert (ss : ScaledSpec) (blocks : List FarBlock) : Bool :=
  blocks.all validFarBlock &&
  let finalMap := blocks.foldl (fun m blk => addFarBlock ss blk m) .empty
  finalMap.farkasScore < 0

/-- Check whether every entry in an association list has value `0`. -/
def allZeroAssoc : List (Nat × Int) → Bool
  | [] => true
  | (_, v) :: xs =>
    match v with
    | .ofNat 0 => allZeroAssoc xs
    | _ => false

/-- Check whether every entry in a `KeyMap` has value `0`. -/
def allZeroMap : KeyMap → Bool
  | .empty => true
  | .leaf xs => allZeroAssoc xs
  | .br8 c0 c1 c2 c3 c4 c5 c6 c7 =>
    allZeroMap c0 && allZeroMap c1 && allZeroMap c2 && allZeroMap c3 &&
    allZeroMap c4 && allZeroMap c5 && allZeroMap c6 && allZeroMap c7

/-- Helper loop: validate each block, accumulate into `mp`, and check `allZeroMap` at the end. -/
def checkPartLoop (ss : ScaledSpec) : List FarBlock → KeyMap → Bool
  | [], mp => allZeroMap mp
  | blk :: rest, mp =>
    if validFarBlock blk then checkPartLoop ss rest (addFarBlock ss blk mp)
    else false

/-- Check a single slice of blocks against its exact slice sum `expected`
(so large leaves split cleanly across independent `decide +kernel` calls with small cache footprint!). -/
def checkFarPart (ss : ScaledSpec) (blocks : List FarBlock) (expected : List (Nat × Int)) : Bool :=
  let init := expected.foldl (fun m (k, v) => m.add k (-v)) .empty
  checkPartLoop ss blocks init

/-- Check that the sum of verified slice-sum lists has strictly negative `farkasScore`. -/
def checkFarMerge (parts : List (List (Nat × Int))) : Bool :=
  let mp : KeyMap := parts.foldl (fun (m : KeyMap) xs => xs.foldl (fun (m2 : KeyMap) (k, v) => m2.add k v) m) KeyMap.empty
  mp.farkasScore < 0

/-! ### 4b. Pure GMP-Nat Bit-Packed Stream Decoder for Far Certificates -/

def unzigzag (z : Nat) : Int :=
  forceNat z fun z =>
    match z % 2 with
    | 0 => forceNat (z / 2) Int.ofNat
    | _ => forceNat (z / 2) Int.negSucc

/-- Unpack `k` 48-bit zigzagged signed integers from a `Nat` word (MSB-first in `w`). -/
def unpackWord48 : Nat → Nat → List Int → List Int
  | 0, _, acc => acc
  | k + 1, w, acc =>
    forceNat (w / 281474976710656) fun q =>
      forceInt (unzigzag (w % 281474976710656)) fun v =>
        unpackWord48 k q (v :: acc)

def unpackInts48 (chunks : List (Nat × Nat)) : List Int :=
  chunks.foldr (fun (k, w) acc => unpackWord48 k w acc) []

/-- Unpack `k` 64-bit zigzagged signed integers from a `Nat` word (MSB-first in `w`). -/
def unpackWord64 : Nat → Nat → List Int → List Int
  | 0, _, acc => acc
  | k + 1, w, acc =>
    forceNat (w / 18446744073709551616) fun q =>
      forceInt (unzigzag (w % 18446744073709551616)) fun v =>
        unpackWord64 k q (v :: acc)

def unpackInts64 (chunks : List (Nat × Nat)) : List Int :=
  chunks.foldr (fun (k, w) acc => unpackWord64 k w acc) []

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
  | n + 1, w :: sk :: xs, acc =>
    let skip := sk.toNat
    let (u, rest) := takeIntsAux (dim - skip) xs []
    takeTermsAux dim n rest ((w.toNat, skip, u) :: acc)
  | _ + 1, _, acc => (acc.reverse, [])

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

/-- Decode a 64-bit-packed `List (Nat × Nat)` Far certificate into `List FarBlock`.
Note: not in the trusted computing base — `far_leaf_sound` verifies the decoded blocks directly! -/
def decodeFarBlocks64 (su : Nat) (chunks : List (Nat × Nat)) : List FarBlock :=
  let xs := unpackInts64 chunks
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
      | zero => simp [addRowProd, forceInt_eq]
      | succ k' => simp only [addRowProd, forceInt_eq, List.getD_cons_succ, List.getD_nil, ih]
    | cons a rest =>
      cases k with
      | zero => simp [addRowProd, forceInt_eq]
      | succ k' => simp only [addRowProd, forceInt_eq, List.getD_cons_succ, ih]

lemma addOuterUpper_getD (w : Int) (us : List Int) (acc : List (List Int)) (i j : Nat) (hij : i ≤ j) :
    matGet (addOuterUpper w us acc) i j =
      matGet acc i j + (if i = j then 1 else 2) * w * us.getD i 0 * us.getD j 0 := by
  induction us generalizing acc i j with
  | nil => simp [addOuterUpper, matGet]
  | cons ui us ih =>
    cases acc with
    | nil =>
      cases ui with
      | ofNat n =>
        cases n with
        | zero =>
          cases i with
          | zero => simp only [addOuterUpper, matGet, List.getD_cons_zero, List.getD_nil]; simp
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
              simp only [addOuterUpper, matGet, List.getD_cons_succ, Nat.succ_sub_succ_eq_sub, Nat.succ.injEq]
              simpa [matGet] using ih [] i' j' (by omega)
        | succ n =>
          cases i with
          | zero =>
            cases j with
            | zero =>
              simp only [addOuterUpper, forceInt_eq, matGet, List.getD_cons_zero, Nat.sub_zero,
                List.getD_nil, ↓reduceIte]
              ring
            | succ j' =>
              simp only [addOuterUpper, forceInt_eq, matGet, List.getD_cons_zero, Nat.sub_zero,
                List.getD_cons_succ, List.getD_nil, Nat.zero_ne_add_one, ↓reduceIte, addRowProd_getD]
              ring
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
              simp only [addOuterUpper, forceInt_eq, matGet, List.getD_cons_succ,
                Nat.succ_sub_succ_eq_sub, Nat.succ.injEq]
              simpa [matGet] using ih [] i' j' (by omega)
      | negSucc n =>
        cases i with
        | zero =>
          cases j with
          | zero =>
            simp only [addOuterUpper, forceInt_eq, matGet, List.getD_cons_zero, Nat.sub_zero,
              List.getD_nil, ↓reduceIte]
            ring
          | succ j' =>
            simp only [addOuterUpper, forceInt_eq, matGet, List.getD_cons_zero, Nat.sub_zero,
              List.getD_cons_succ, List.getD_nil, Nat.zero_ne_add_one, ↓reduceIte, addRowProd_getD]
            ring
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            simp only [addOuterUpper, forceInt_eq, matGet, List.getD_cons_succ,
              Nat.succ_sub_succ_eq_sub, Nat.succ.injEq]
            simpa [matGet] using ih [] i' j' (by omega)
    | cons row rows =>
      cases ui with
      | ofNat n =>
        cases n with
        | zero =>
          cases i with
          | zero => simp only [addOuterUpper, matGet, List.getD_cons_zero]; simp
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
              simp only [addOuterUpper, matGet, List.getD_cons_succ, Nat.succ_sub_succ_eq_sub, Nat.succ.injEq]
              simpa [matGet] using ih rows i' j' (by omega)
        | succ n =>
          cases i with
          | zero =>
            cases j with
            | zero =>
              cases row with
              | nil =>
                simp only [addOuterUpper, forceInt_eq, matGet, List.getD_cons_zero, Nat.sub_zero,
                  List.getD_nil, ↓reduceIte]
                ring
              | cons a rest =>
                simp only [addOuterUpper, forceInt_eq, matGet, List.getD_cons_zero, Nat.sub_zero, ↓reduceIte]
                ring
            | succ j' =>
              cases row with
              | nil =>
                simp only [addOuterUpper, forceInt_eq, matGet, List.getD_cons_zero, Nat.sub_zero,
                  List.getD_cons_succ, List.getD_nil, Nat.zero_ne_add_one, ↓reduceIte, addRowProd_getD]
                ring
              | cons a rest =>
                simp only [addOuterUpper, forceInt_eq, matGet, List.getD_cons_zero, Nat.sub_zero,
                  List.getD_cons_succ, Nat.zero_ne_add_one, ↓reduceIte, addRowProd_getD]
                ring
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
              simp only [addOuterUpper, forceInt_eq, matGet, List.getD_cons_succ,
                Nat.succ_sub_succ_eq_sub, Nat.succ.injEq]
              simpa [matGet] using ih rows i' j' (by omega)
      | negSucc n =>
        cases i with
        | zero =>
          cases j with
          | zero =>
            cases row with
            | nil =>
              simp only [addOuterUpper, forceInt_eq, matGet, List.getD_cons_zero, Nat.sub_zero,
                List.getD_nil, ↓reduceIte]
              ring
            | cons a rest =>
              simp only [addOuterUpper, forceInt_eq, matGet, List.getD_cons_zero, Nat.sub_zero, ↓reduceIte]
              ring
          | succ j' =>
            cases row with
            | nil =>
              simp only [addOuterUpper, forceInt_eq, matGet, List.getD_cons_zero, Nat.sub_zero,
                List.getD_cons_succ, List.getD_nil, Nat.zero_ne_add_one, ↓reduceIte, addRowProd_getD]
              ring
            | cons a rest =>
              simp only [addOuterUpper, forceInt_eq, matGet, List.getD_cons_zero, Nat.sub_zero,
                List.getD_cons_succ, Nat.zero_ne_add_one, ↓reduceIte, addRowProd_getD]
              ring
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            simp only [addOuterUpper, forceInt_eq, matGet, List.getD_cons_succ,
              Nat.succ_sub_succ_eq_sub, Nat.succ.injEq]
            simpa [matGet] using ih rows i' j' (by omega)

lemma addOuterUpperSkip_getD (w : Int) (skip : Nat) (us : List Int) (acc : List (List Int))
    (i j : Nat) (hij : i ≤ j) :
    matGet (addOuterUpperSkip w skip us acc) i j =
      matGet acc i j + (if i = j then 1 else 2) * w *
        (List.replicate skip (0 : Int) ++ us).getD i 0 *
        (List.replicate skip (0 : Int) ++ us).getD j 0 := by
  induction skip generalizing acc i j with
  | zero => simpa [addOuterUpperSkip] using addOuterUpper_getD w us acc i j hij
  | succ k ih =>
    cases acc with
    | nil =>
      cases i with
      | zero => simp [addOuterUpperSkip, matGet]
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [addOuterUpperSkip, matGet, List.getD_cons_succ, List.getD_nil,
            Nat.succ_sub_succ_eq_sub, Nat.succ.injEq, List.replicate_succ, List.cons_append]
          simpa [matGet] using ih [] i' j' (by omega)
    | cons row rows =>
      cases i with
      | zero => simp [addOuterUpperSkip, matGet]
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [addOuterUpperSkip, matGet, List.getD_cons_succ,
            Nat.succ_sub_succ_eq_sub, Nat.succ.injEq, List.replicate_succ, List.cons_append]
          simpa [matGet] using ih rows i' j' (by omega)

lemma buildUpperTri_getD (terms : Rank1Terms) (i j : Nat) (hij : i ≤ j) :
    ((matGet (buildUpperTri terms) i j : Int) : ℝ) =
      (if i = j then (1 : ℝ) else 2) *
        (terms.map fun (w, skip, u) =>
          (w : ℝ) * (((List.replicate skip (0 : Int) ++ u).getD i 0 : Int) : ℝ) *
            (((List.replicate skip (0 : Int) ++ u).getD j 0 : Int) : ℝ)).sum := by
  have hfold : ∀ (ts : Rank1Terms) (acc : List (List Int)),
      ((matGet (ts.foldl (fun a (w, skip, u) => addOuterUpperSkip (w : Int) skip u a) acc) i j : Int) : ℝ) =
      ((matGet acc i j : Int) : ℝ) +
        (if i = j then (1 : ℝ) else 2) *
          (ts.map fun (w, skip, u) =>
            (w : ℝ) * (((List.replicate skip (0 : Int) ++ u).getD i 0 : Int) : ℝ) *
              (((List.replicate skip (0 : Int) ++ u).getD j 0 : Int) : ℝ)).sum := by
    intro ts
    induction ts with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      rcases hd with ⟨w, skip, u⟩
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, addOuterUpperSkip_getD _ _ _ _ i j hij]
      by_cases heq : i = j
      · simp [heq]; ring
      · simp [heq]; ring
  unfold buildUpperTri
  simpa [matGet] using hfold terms []

/-- Equivalence between fast structural `foldUpperList` and indexed `foldUpperTri`. -/
lemma foldUpperRowList_eq {β α : Type} (d : β) (f : β → β → Int → α → α)
    (basis : List β) (i j : Nat) (bjs : List β)
    (hbjs : bjs = basis.drop j) (row : List Int) (acc : α) :
    foldUpperRowList (basis.getD i d) f bjs row acc =
      foldUpperRow basis.length i j (fun r c mult a => f (basis.getD r d) (basis.getD c d) mult a) row acc := by
  induction row generalizing j bjs acc with
  | nil => cases bjs <;> simp [foldUpperRowList, foldUpperRow]
  | cons mult ms ih =>
    by_cases hlt : j < basis.length
    · have hcons : ∃ x xs, basis.drop j = x :: xs ∧ x = basis.getD j d ∧ xs = basis.drop (j + 1) := by
        have hlen : 0 < (basis.drop j).length := by simp; omega
        cases hdrop : basis.drop j with
        | nil => simp [hdrop] at hlen
        | cons x xs =>
          refine ⟨x, xs, rfl, ?_, ?_⟩
          · have hget := List.getElem_drop (xs := basis) (i := j) (j := 0) (h := by omega)
            have h0 : (basis.drop j)[0]'(by rw [hdrop]; simp) = x := by simp [hdrop]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
            simpa [h0] using hget
          · rw [← List.tail_drop, hdrop]; rfl
      rcases hcons with ⟨x, xs, hdrop, hx, hxs⟩
      rw [hbjs, hdrop]
      simp only [foldUpperRowList, foldUpperRow, hlt, ↓reduceIte, hx]
      exact ih (j + 1) xs hxs _
    · have hnil : basis.drop j = [] := List.drop_eq_nil_iff.mpr (by omega)
      rw [hbjs, hnil]
      simp [foldUpperRowList, foldUpperRow, hlt]

lemma foldUpperList_eq_foldUpperTri {β α : Type} (d : β) (basis : List β) (terms : Rank1Terms)
    (f : β → β → Int → α → α) (acc : α) :
    foldUpperList basis terms f acc =
      foldUpperTri basis.length terms (fun i j mult a => f (basis.getD i d) (basis.getD j d) mult a) acc := by
  have hmat : ∀ (rows : List (List Int)) (i : Nat) (bis : List β) (hbis : bis = basis.drop i) (a : α),
      foldUpperMatList f bis rows a =
        foldUpperMat basis.length i (fun r c mult x => f (basis.getD r d) (basis.getD c d) mult x) rows a := by
    intro rows
    induction rows with
    | nil => intro i bis _ a; cases bis <;> simp [foldUpperMatList, foldUpperMat]
    | cons row rows ih =>
      intro i bis hbis a
      by_cases hlt : i < basis.length
      · have hcons : ∃ x xs, basis.drop i = x :: xs ∧ x = basis.getD i d ∧ xs = basis.drop (i + 1) := by
          have hlen : 0 < (basis.drop i).length := by simp; omega
          cases hdrop : basis.drop i with
          | nil => simp [hdrop] at hlen
          | cons x xs =>
            refine ⟨x, xs, rfl, ?_, ?_⟩
            · have hget := List.getElem_drop (xs := basis) (i := i) (j := 0) (h := by omega)
              have h0 : (basis.drop i)[0]'(by rw [hdrop]; simp) = x := by simp [hdrop]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
              simpa [h0] using hget
            · rw [← List.tail_drop, hdrop]; rfl
        rcases hcons with ⟨x, xs, hdrop, hx, hxs⟩
        rw [hbis, hdrop]
        simp only [foldUpperMatList, foldUpperMat, hlt, ↓reduceIte, hx]
        rw [foldUpperRowList_eq d f basis i i (basis.getD i d :: xs) (by rw [← hx, ← hdrop]) row a]
        exact ih (i + 1) xs hxs _
      · have hnil : basis.drop i = [] := List.drop_eq_nil_iff.mpr (by omega)
        rw [hbis, hnil]
        simp [foldUpperMatList, foldUpperMat, hlt]
  unfold foldUpperList foldUpperTri
  exact hmat (buildUpperTri terms) 0 basis (by simp) acc

/-- Generic upper-triangle folding identity:
for ANY symmetric real matrix `M i j = M j i`, adding `mult * M i j` over `i ≤ j`
with `mult = (1 if i=j else 2) * ∑_{(w,skip,u)} w * uFull_i * uFull_j` increases `eval` by
`∑_{(w,skip,u)} w * ∑_{i,j} uFull_i * uFull_j * M i j`! -/
lemma foldUpperTri_eval {m : ℕ} (T : Macrostate m) (n : Nat) (terms : Rank1Terms)
    (M : Nat → Nat → ℝ) (hMsym : ∀ i j, M i j = M j i)
    (f : Nat → Nat → Int → KeyMap → KeyMap)
    (hf : ∀ i j mult mp, i < n → j < n → (f i j mult mp).eval T = mp.eval T + (mult : ℝ) * M i j)
    (mp : KeyMap) :
    (foldUpperTri n terms f mp).eval T =
      mp.eval T + (terms.map fun (w, skip, u) =>
        (w : ℝ) * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          (((List.replicate skip (0 : Int) ++ u).getD i 0 : Int) : ℝ) *
          (((List.replicate skip (0 : Int) ++ u).getD j 0 : Int) : ℝ) * M i j).sum := by
  have hrow : ∀ (i : Nat) (hi : i < n) (row : List Int) (j : Nat) (hj : j ≤ n) (acc : KeyMap),
      (foldUpperRow n i j f row acc).eval T =
      acc.eval T + ∑ k ∈ Finset.Ico j n, ((row.getD (k - j) 0 : Int) : ℝ) * M i k := by
    intro i hi row
    induction row with
    | nil => intro j hj acc; simp [foldUpperRow]
    | cons mult ms ih =>
      intro j hj acc
      by_cases hlt : j < n
      · unfold foldUpperRow
        simp only [hlt, ↓reduceIte]
        rw [ih (j + 1) (by omega)]
        have hstep : (match mult with
            | .ofNat 0 => acc
            | .ofNat (k + 1) => f i j (.ofNat (k + 1)) acc
            | .negSucc k => f i j (.negSucc k) acc).eval T =
            acc.eval T + (mult : ℝ) * M i j := by
          cases mult with
          | ofNat m' =>
            cases m' with
            | zero => simp
            | succ k => exact hf i j (.ofNat (k + 1)) acc hi hlt
          | negSucc k => exact hf i j (.negSucc k) acc hi hlt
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
        rw [ih (i + 1) (by omega), hrow i hlt row i (le_of_lt hlt) acc]
        conv_rhs => rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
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
        (terms.map fun (w, skip, u) =>
          (w : ℝ) * (((List.replicate skip (0 : Int) ++ u).getD i 0 : Int) : ℝ) *
            (((List.replicate skip (0 : Int) ++ u).getD j 0 : Int) : ℝ)).sum * M i j := by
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
    have hlhs' : (∑ i ∈ Finset.Ico 0 n, ∑ j ∈ Finset.Ico i n,
        (if i = j then (1 : ℝ) else 2) * (((u.getD i 0 : Int) : ℝ) * ((u.getD j 0 : Int) : ℝ)) * M i j) =
        ∑ i ∈ Finset.Ico 0 n, ∑ j ∈ Finset.Ico i n, (if i = j then (1 : ℝ) else 2) * g i j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [g]; ring
    linarith
  -- Induct on terms list to swap ∑_terms with ∑_{i,j}
  clear hrow hmat hrew hf
  induction terms with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨w, skip, u⟩
    set uf : List Int := List.replicate skip (0 : Int) ++ u
    simp only [List.map_cons, List.sum_cons]
    have hsplit : (∑ i ∈ Finset.Ico 0 n, ∑ j ∈ Finset.Ico i n,
        (if i = j then (1 : ℝ) else 2) *
          ((w : ℝ) * ((uf.getD i 0 : Int) : ℝ) * ((uf.getD j 0 : Int) : ℝ) +
            (tl.map fun x => (x.1 : ℝ) * (((List.replicate x.2.1 (0 : Int) ++ x.2.2).getD i 0 : Int) : ℝ) *
              (((List.replicate x.2.1 (0 : Int) ++ x.2.2).getD j 0 : Int) : ℝ)).sum) * M i j) =
        (w : ℝ) * (∑ i ∈ Finset.Ico 0 n, ∑ j ∈ Finset.Ico i n,
          (if i = j then (1 : ℝ) else 2) * (((uf.getD i 0 : Int) : ℝ) * ((uf.getD j 0 : Int) : ℝ)) * M i j) +
        (∑ i ∈ Finset.Ico 0 n, ∑ j ∈ Finset.Ico i n,
          (if i = j then (1 : ℝ) else 2) *
            (tl.map fun x => (x.1 : ℝ) * (((List.replicate x.2.1 (0 : Int) ++ x.2.2).getD i 0 : Int) : ℝ) *
              (((List.replicate x.2.1 (0 : Int) ++ x.2.2).getD j 0 : Int) : ℝ)).sum * M i j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, hsym_sum uf, ih]

/-- Helper: `∑_i ∑_j u_i u_j (conj (z i) * z j).re = ‖∑_i u_i z_i‖^2 ≥ 0` for real `u_i`! -/
lemma gram_re_nonneg {n : Nat} (u : Nat → ℝ) (z : Nat → ℂ) :
    0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, u i * u j * (starRingEnd ℂ (z i) * z j).re := by
  have heq : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, u i * u j * (starRingEnd ℂ (z i) * z j).re) =
      ‖∑ i ∈ Finset.range n, (u i : ℂ) * z i‖ ^ 2 := by
    have hns : (‖∑ i ∈ Finset.range n, (u i : ℂ) * z i‖ ^ 2 : ℝ) =
        (starRingEnd ℂ (∑ i ∈ Finset.range n, (u i : ℂ) * z i) *
          (∑ j ∈ Finset.range n, (u j : ℂ) * z j)).re := by
      rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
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

lemma cexp_add_cexp_neg (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (Complex.I * -(x : ℂ)) = ((2 * Real.cos x : ℝ) : ℂ) := by
  have h1 : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := mul_comm _ _
  have h2 : Complex.I * -(x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, h2]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Real.cos_neg]; ring
  · simp only [Complex.add_im, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im, Real.sin_neg]; ring

lemma cexp_sub_cexp_neg (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * -(x : ℂ)) = 2 * Complex.I * (Real.sin x : ℂ) := by
  have h1 : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := mul_comm _ _
  have h2 : Complex.I * -(x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, h2]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Real.cos_neg]; ring
  · simp only [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Real.sin_neg]; ring

lemma phase_pair_conj_mul {m : ℕ} (T : Macrostate m) (k1 r1 k2 r2 : Int) (p : Fin m) :
    starRingEnd ℂ (Complex.exp (Complex.I * ((k1 : ℝ) * T.θ p)) * T.rho r1) *
      (Complex.exp (Complex.I * ((k2 : ℝ) * T.θ p)) * T.rho r2) =
    Complex.exp (Complex.I * (((k2 - k1 : Int) : ℝ) * T.θ p)) * (T.rho (-r1) * T.rho r2) := by
  rw [map_mul, ← rho_neg, ← Complex.exp_conj]
  have hc : starRingEnd ℂ (Complex.I * ((k1 : ℝ) * (T.θ p : ℂ))) = -(Complex.I * ((k1 : ℝ) * (T.θ p : ℂ))) := by
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [hc]
  have hexp : Complex.exp (-(Complex.I * ((k1 : ℝ) * (T.θ p : ℂ)))) *
      Complex.exp (Complex.I * ((k2 : ℝ) * (T.θ p : ℂ))) =
      Complex.exp (Complex.I * (((k2 - k1 : Int) : ℝ) * T.θ p)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc Complex.exp (-(Complex.I * ((k1 : ℝ) * (T.θ p : ℂ)))) * T.rho (-r1) *
        (Complex.exp (Complex.I * ((k2 : ℝ) * (T.θ p : ℂ))) * T.rho r2)
      = (Complex.exp (-(Complex.I * ((k1 : ℝ) * (T.θ p : ℂ)))) *
          Complex.exp (Complex.I * ((k2 : ℝ) * (T.θ p : ℂ)))) *
        (T.rho (-r1) * T.rho r2) := by ring
    _ = _ := by rw [hexp]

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
  rw [hexp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]; ring

/-- Helper: `(1/2) * Q(e^{i k θ}) = (1/2) * Re(n_{1,-1} - n_{-k+1, k-1} + n_{-1,1} - n_{-k-1, k+1})`. -/
lemma hessQ_single_mode {m : ℕ} (T : Macrostate m) (k : Int) :
    T.hessQ (fun p => Complex.exp (Complex.I * ((k : ℝ) * T.θ p))) =
      ((edgeMom T 1 (-1) - edgeMom T (-k + 1) (k - 1)) +
       (edgeMom T (-1) 1 - edgeMom T (-k - 1) (k + 1))).re := by
  unfold Macrostate.hessQ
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
        rw [harg, Complex.exp_ofReal_mul_I_re]
      rw [h1, h2, hre] at hns; linarith
    rw [hnorm]
    have he1 : Complex.exp (Complex.I * (T.θ p - T.θ q : ℝ)) + Complex.exp (Complex.I * (-(T.θ p - T.θ q) : ℝ)) =
        ((2 * Real.cos (T.θ p - T.θ q) : ℝ) : ℂ) := by
      have h := cexp_add_cexp_neg (T.θ p - T.θ q)
      simpa [Complex.ofReal_neg] using h
    have he2 : 2 - Complex.exp (Complex.I * ((k : ℝ) * (T.θ p - T.θ q))) -
        Complex.exp (Complex.I * (-(k : ℝ) * (T.θ p - T.θ q))) =
        ((2 - 2 * Real.cos ((k : ℝ) * (T.θ p - T.θ q)) : ℝ) : ℂ) := by
      have h := cexp_add_cexp_neg ((k : ℝ) * (T.θ p - T.θ q))
      have ha : Complex.I * ((k : ℝ) * ((T.θ p : ℂ) - (T.θ q : ℂ))) = Complex.I * (((k : ℝ) * (T.θ p - T.θ q) : ℝ) : ℂ) := by
        push_cast; ring
      have hb : Complex.I * (-(k : ℝ) * ((T.θ p : ℂ) - (T.θ q : ℂ))) = Complex.I * -(((k : ℝ) * (T.θ p - T.θ q) : ℝ) : ℂ) := by
        push_cast; ring
      rw [ha, hb, Complex.ofReal_sub, Complex.ofReal_ofNat]
      linear_combination -h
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
  dsimp only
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
    have h1 : ∀ i j : Nat,
        u i * u j * (c * ∑ x : ι, w x * (starRingEnd ℂ (g x i) * g x j).re) =
        ∑ x : ι, c * (w x * (u i * u j * (starRingEnd ℂ (g x i) * g x j).re)) := fun i j => by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    simp_rw [h1]
    have hrhs : c * ∑ x : ι, w x * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          u i * u j * (starRingEnd ℂ (g x i) * g x j).re =
        ∑ x : ι, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          c * (w x * (u i * u j * (starRingEnd ℂ (g x i) * g x j).re)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hrhs, Finset.sum_comm]
    conv_lhs =>
      arg 2; ext j
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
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
      rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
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
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.sum_congr rfl fun q _ => by ring

/-- Exact Fourier formula for the `(k, r), (l, s)` entry of the Hessian Gram matrix! -/
lemma hess_gram_entry {m : ℕ} (T : Macrostate m) (k r l s : Int) :
    (1 / 2 : ℝ) * (∑ p : Fin m, ∑ q : Fin m, T.N p q * Real.cos (T.θ p - T.θ q) *
      (starRingEnd ℂ (Complex.exp (Complex.I * ((k : ℝ) * T.θ p)) * T.rho r -
                      Complex.exp (Complex.I * ((k : ℝ) * T.θ q)) * T.rho r) *
       (Complex.exp (Complex.I * ((l : ℝ) * T.θ p)) * T.rho s -
        Complex.exp (Complex.I * ((l : ℝ) * T.θ q)) * T.rho s)).re) =
    (1 / 2 : ℝ) * ((edgeMom T (l - k + 1) (-1) * prodRho T [-r, s]).re -
                   (edgeMom T (-k + 1) (l - 1) * prodRho T [-r, s]).re +
                   (edgeMom T (l - k - 1) 1 * prodRho T [-r, s]).re -
                   (edgeMom T (-k - 1) (l + 1) * prodRho T [-r, s]).re) := by
  simp only [prodRho, mul_one]
  have hcos : ∀ p q : Fin m, (Real.cos (T.θ p - T.θ q) : ℂ) =
      (Complex.exp (Complex.I * (T.θ p - T.θ q : ℝ)) + Complex.exp (Complex.I * (-(T.θ p - T.θ q) : ℝ))) / 2 := by
    intro p q
    have h := cexp_add_cexp_neg (T.θ p - T.θ q)
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat] at h
    rw [Complex.ofReal_neg]
    linear_combination -(1 / 2 : ℂ) * h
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
    rw [← Complex.re_ofReal_mul, Complex.ofReal_mul]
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

/-- Helper: equilibrium equality `Re(edgeMom (m+1) (-1) * prodRho [r, s]) - Re(edgeMom (m-1) 1 * prodRho [r, s]) = 0`. -/
lemma equilibrium_moment_zero {m : ℕ} (T : Macrostate m) (heq : ∀ p, T.torque p = 0) (mf r s : Int) :
    (edgeMom T (mf + 1) (-1) * prodRho T [r, s]).re - (edgeMom T (mf - 1) 1 * prodRho T [r, s]).re = 0 := by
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
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hsin := cexp_sub_cexp_neg (T.θ p - T.θ q)
    have he1 : Complex.exp (Complex.I * ((mf : ℝ) * T.θ p)) * Complex.exp (Complex.I * ((T.θ p - T.θ q : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (((mf + 1 : Int) : ℝ) * T.θ p + ((-1 : Int) : ℝ) * T.θ q)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (Complex.I * ((mf : ℝ) * T.θ p)) * Complex.exp (Complex.I * -((T.θ p - T.θ q : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (((mf - 1 : Int) : ℝ) * T.θ p + ((1 : Int) : ℝ) * T.θ q)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination
      (T.x p : ℂ) * (T.x q : ℂ) * (T.P p q : ℂ) * Complex.exp (Complex.I * ((mf : ℝ) * T.θ p)) * hsin -
      (T.x p : ℂ) * (T.x q : ℂ) * (T.P p q : ℂ) * he1 +
      (T.x p : ℂ) * (T.x q : ℂ) * (T.P p q : ℂ) * he2
  rw [hfac, heq p, Complex.ofReal_zero, mul_zero]

lemma inBnd_iff (x : Int) : inBnd x = true ↔ -12 ≤ x ∧ x ≤ 12 := by
  cases x with
  | ofNat n =>
    simp only [inBnd, Nat.ble_eq, Int.ofNat_eq_natCast]; omega
  | negSucc n =>
    simp only [inBnd, Nat.ble_eq]; omega

lemma getD_pair_inBnd {bas : List (Int × Int)}
    (h : bas.all (fun (a, b) => inBnd a && inBnd b) = true) (i : Nat) :
    -12 ≤ (bas.getD i (0, 0)).1 ∧ (bas.getD i (0, 0)).1 ≤ 12 ∧
    -12 ≤ (bas.getD i (0, 0)).2 ∧ (bas.getD i (0, 0)).2 ≤ 12 := by
  by_cases hlt : i < bas.length
  · have hmem : bas.getD i (0, 0) ∈ bas := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
    have hb := List.all_eq_true.mp h _ hmem
    simp only [Bool.and_eq_true, inBnd_iff] at hb
    exact ⟨hb.1.1, hb.1.2, hb.2.1, hb.2.2⟩
  · have hdef : bas.getD i (0, 0) = (0, 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [hdef]; omega

lemma getD_triple_inBnd {bas : List (Int × Int × Int)}
    (h : bas.all (fun (a, b, r) => inBnd a && inBnd b && inBnd r) = true) (i : Nat) :
    -12 ≤ (bas.getD i (0, 0, 0)).1 ∧ (bas.getD i (0, 0, 0)).1 ≤ 12 ∧
    -12 ≤ (bas.getD i (0, 0, 0)).2.1 ∧ (bas.getD i (0, 0, 0)).2.1 ≤ 12 ∧
    -12 ≤ (bas.getD i (0, 0, 0)).2.2 ∧ (bas.getD i (0, 0, 0)).2.2 ≤ 12 := by
  by_cases hlt : i < bas.length
  · have hmem : bas.getD i (0, 0, 0) ∈ bas := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
    have hb := List.all_eq_true.mp h _ hmem
    simp only [Bool.and_eq_true, inBnd_iff] at hb
    exact ⟨hb.1.1.1, hb.1.1.2, hb.1.2.1, hb.1.2.2, hb.2.1, hb.2.2⟩
  · have hdef : bas.getD i (0, 0, 0) = (0, 0, 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [hdef]; simp only; omega

lemma evalNatKey_canonX3 {m : ℕ} (T : Macrostate m) {a b c : Int}
    (ha1 : -31 ≤ a) (ha2 : a ≤ 31) (hb1 : -31 ≤ b) (hb2 : b ≤ 31)
    (hc1 : -31 ≤ c) (hc2 : c ≤ 31) :
    evalNatKey T (canonX4Nat a b c 0) = (prodRho T [a, b, c]).re := by
  rw [evalNatKey_canonX4 T ha1 ha2 hb1 hb2 hc1 hc2 (by omega) (by omega)]
  simp [prodRho, rho_zero]

lemma evalNatKey_canonX2 {m : ℕ} (T : Macrostate m) {a b : Int}
    (ha1 : -31 ≤ a) (ha2 : a ≤ 31) (hb1 : -31 ≤ b) (hb2 : b ≤ 31) :
    evalNatKey T (canonX4Nat a b 0 0) = (prodRho T [a, b]).re := by
  rw [evalNatKey_canonX4 T ha1 ha2 hb1 hb2 (by omega) (by omega) (by omega) (by omega)]
  simp [prodRho, rho_zero]

lemma evalNatKey_norm_sq {m : ℕ} (T : Macrostate m) {a : Int}
    (ha1 : -31 ≤ a) (ha2 : a ≤ 31) :
    evalNatKey T (canonX4Nat a (-a) 0 0) = ‖T.rho a‖ ^ 2 := by
  rw [evalNatKey_canonX2 T ha1 ha2 (by omega) (by omega)]
  have h : prodRho T [a, -a] = ((‖T.rho a‖ ^ 2 : ℝ) : ℂ) := by
    simp only [prodRho, rho_neg, mul_one, Complex.mul_conj', ← Complex.ofReal_pow]
  rw [h, Complex.ofReal_re]

lemma evalNatKey_canonN0 {m : ℕ} (T : Macrostate m) {a b : Int}
    (ha1 : -31 ≤ a) (ha2 : a ≤ 31) (hb1 : -31 ≤ b) (hb2 : b ≤ 31) :
    evalNatKey T (canonN2Nat a b 0 0) = (edgeMom T a b).re := by
  rw [evalNatKey_canonN2 T ha1 ha2 hb1 hb2 (by omega) (by omega) (by omega) (by omega)]
  simp [prodRho, rho_zero]

lemma locScaledTerms_keys_inBnd (ss : ScaledSpec) (loc : LocKind) :
    ∀ p ∈ (locScaledTerms ss loc).2, -12 ≤ p.1 ∧ p.1 ≤ 12 := by
  cases loc <;> simp [locScaledTerms]

/-- Helper: folding `ws : List (Int × Int)` with `canonX4Nat j (-j) k (-k)` adds `(∑ wk * |ρ_k|^2) * |ρ_j|^2`. -/
lemma foldl_loc_prod_eval {m : ℕ} (T : Macrostate m) (c : Int) (j : Int)
    (hj1 : -31 ≤ j) (hj2 : j ≤ 31)
    (ws : List (Int × Int)) (hws : ∀ p ∈ ws, -31 ≤ p.1 ∧ p.1 ≤ 31) (mp : KeyMap) :
    (ws.foldl (fun acc (k, wk) => acc.add (canonX4Nat j (-j) k (-k)) (c * wk)) mp).eval T =
      mp.eval T + (c : ℝ) * ‖T.rho j‖ ^ 2 * (ws.map fun (k, wk) => (wk : ℝ) * ‖T.rho k‖ ^ 2).sum := by
  induction ws generalizing mp with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨k, wk⟩
    have hk := hws (k, wk) (List.mem_cons_self ..)
    have htl : ∀ p ∈ tl, -31 ≤ p.1 ∧ p.1 ≤ 31 := fun p hp => hws p (List.mem_cons_of_mem _ hp)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih htl, KeyMap.eval_add]
    rw [evalNatKey_canonX4 T hj1 hj2 (by omega) (by omega) hk.1 hk.2 (by omega) (by omega)]
    have hprod : (prodRho T [j, -j, k, -k]).re = ‖T.rho j‖ ^ 2 * ‖T.rho k‖ ^ 2 := by
      have h1 : prodRho T [j, -j, k, -k] = ((‖T.rho j‖ ^ 2 * ‖T.rho k‖ ^ 2 : ℝ) : ℂ) := by
        simp only [prodRho, rho_neg, mul_one]
        have hj : T.rho j * starRingEnd ℂ (T.rho j) = ((‖T.rho j‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj', ← Complex.ofReal_pow]
        have hk' : T.rho k * starRingEnd ℂ (T.rho k) = ((‖T.rho k‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj', ← Complex.ofReal_pow]
        calc T.rho j * (starRingEnd ℂ (T.rho j) * (T.rho k * starRingEnd ℂ (T.rho k)))
            = (T.rho j * starRingEnd ℂ (T.rho j)) * (T.rho k * starRingEnd ℂ (T.rho k)) := by ring
          _ = ((‖T.rho j‖ ^ 2 : ℝ) : ℂ) * ((‖T.rho k‖ ^ 2 : ℝ) : ℂ) := by rw [hj, hk']
          _ = _ := by push_cast; ring
      rw [h1, Complex.ofReal_re]
    rw [hprod]; push_cast; ring

/-- Reusable helper: a nonnegative `Rank1Terms` sum is ≥ 0. -/
private lemma rank1Terms_sum_nonneg {n : Nat} (terms : Rank1Terms) (M : Nat → Nat → ℝ)
    (hM : ∀ u : Nat → ℝ, 0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, u i * u j * M i j) :
    0 ≤ (terms.map fun (w, skip, u) =>
      (w : ℝ) * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (((List.replicate skip (0 : Int) ++ u).getD i 0 : Int) : ℝ) *
        (((List.replicate skip (0 : Int) ++ u).getD j 0 : Int) : ℝ) * M i j).sum := by
  apply List.sum_nonneg
  intro x hx; rw [List.mem_map] at hx; obtain ⟨⟨w, skip, u⟩, _, rfl⟩ := hx
  exact mul_nonneg (Nat.cast_nonneg w) (hM fun i => (((List.replicate skip (0 : Int) ++ u).getD i 0 : Int) : ℝ))

set_option maxHeartbeats 1200000 in
/-- Part 1a of `addFarBlock_nonneg`: first 4 Gram blocks. -/
private lemma addFarBlock_nonneg_grams1 {m : ℕ} {ss : ScaledSpec} {T : Macrostate m}
    (hV : ValidFarState ss.spec T)
    (blk : FarBlock) (hvalid : validFarBlock blk = true) (mp : KeyMap)
    (hblk : match blk with
      | .massGram _ _ | .edgeSymGram _ _ _ | .compSymGram _ _ _ | .phaseGram _ _ => True
      | _ => False) :
    mp.eval T ≤ (addFarBlock ss blk mp).eval T := by
  have hD2_nn : (0 : ℝ) ≤ (ss.D : ℝ) ^ 2 := sq_nonneg _
  have h2D2_nn : (0 : ℝ) ≤ 2 * (ss.D : ℝ) ^ 2 := mul_nonneg (by norm_num) hD2_nn
  cases blk with
  | massGram basis terms =>
    unfold validFarBlock at hvalid
    unfold addFarBlock; simp only [forceInt_eq]; rw [foldUpperList_eq_foldUpperTri ((0 : Int), (0 : Int))]
    let z : Nat → ℂ := fun i => let (a, b) := basis.getD i (0, 0); T.rho a * T.rho b
    rw [foldUpperTri_eval T basis.length terms
      (M := fun i j => 2 * (ss.D : ℝ) ^ 2 * (starRingEnd ℂ (z i) * z j).re)
      (fun i j => by rw [conj_mul_re_symm])
      _ (fun i j mult mp' _ _ => by
        have hi := getD_pair_inBnd hvalid i
        have hj := getD_pair_inBnd hvalid j
        rw [KeyMap.eval_add, evalNatKey_canonX4 T (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)]
        have hprod : prodRho T [-(basis.getD i (0, 0)).1, -(basis.getD i (0, 0)).2,
            (basis.getD j (0, 0)).1, (basis.getD j (0, 0)).2] = starRingEnd ℂ (z i) * z j := by
          simp only [prodRho, z, rho_neg, map_mul, mul_one]; ring
        rw [hprod]; push_cast; ring)]
    have hnn := rank1Terms_sum_nonneg (n := basis.length) terms _ (fun u => by
      have hfac : (∑ i ∈ Finset.range basis.length, ∑ j ∈ Finset.range basis.length,
          u i * u j * (2 * (ss.D : ℝ) ^ 2 * (starRingEnd ℂ (z i) * z j).re)) =
          2 * (ss.D : ℝ) ^ 2 * ∑ i ∈ Finset.range basis.length, ∑ j ∈ Finset.range basis.length,
            u i * u j * (starRingEnd ℂ (z i) * z j).re := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfac]; exact mul_nonneg h2D2_nn (gram_re_nonneg u z))
    linarith

  | edgeSymGram isOdd basis terms =>
    unfold validFarBlock at hvalid
    unfold addFarBlock; simp only [forceInt_eq]; rw [foldUpperList_eq_foldUpperTri ((0 : Int), (0 : Int), (0 : Int))]
    let eps : ℝ := (epsOf isOdd : ℝ)
    let g : Fin m × Fin m → Nat → ℂ := fun pq i =>
      let (a, b, r) := basis.getD i (0, 0, 0)
      ((Complex.exp (Complex.I * ((a : ℝ) * T.θ pq.1 + (b : ℝ) * T.θ pq.2)) +
        (eps : ℂ) * Complex.exp (Complex.I * ((b : ℝ) * T.θ pq.1 + (a : ℝ) * T.θ pq.2))) / 2) * T.rho r
    rw [foldUpperTri_eval T basis.length terms
      (M := fun i j => 2 * (ss.D : ℝ) ^ 2 * ∑ pq : Fin m × Fin m, T.N pq.1 pq.2 * (starRingEnd ℂ (g pq i) * g pq j).re)
      (weighted_gram_symm _ _ _)
      _ (fun i j mult mp' _ _ => by
        have hi := getD_triple_inBnd hvalid i
        have hj := getD_triple_inBnd hvalid j
        rcases hbi : basis.getD i (0, 0, 0) with ⟨ai, bi, ri⟩
        rcases hbj : basis.getD j (0, 0, 0) with ⟨aj, bj, rj⟩
        rw [hbi] at hi; rw [hbj] at hj
        dsimp only at hi hj
        simp only [hbi, hbj]
        rw [KeyMap.eval_add, KeyMap.eval_add]
        rw [evalNatKey_canonN2 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            evalNatKey_canonN2 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        have he := sym_edge_gram_entry T T.N T.N_symm isOdd ai bi ri aj bj rj
        dsimp only at he
        simp only [add_assoc]
        change mp'.eval T + _ = mp'.eval T + (mult : ℝ) * (2 * (ss.D : ℝ) ^ 2 *
          ∑ pq : Fin m × Fin m, T.N pq.1 pq.2 * (starRingEnd ℂ (g pq i) * g pq j).re)
        simp only [g, eps, hbi, hbj]
        rw [he]
        simp only [prodRho, mul_one]; unfold edgeMom; push_cast; ring)]
    have hnn := rank1Terms_sum_nonneg (n := basis.length) terms
      (fun i j => 2 * (ss.D : ℝ) ^ 2 * ∑ pq : Fin m × Fin m, T.N pq.1 pq.2 * (starRingEnd ℂ (g pq i) * g pq j).re)
      (fun u => weighted_gram_nonneg (ι := Fin m × Fin m) (c := 2 * (ss.D : ℝ) ^ 2) h2D2_nn
        (fun pq => T.N pq.1 pq.2) (fun pq => T.N_nonneg pq.1 pq.2) g u)
    linarith

  | compSymGram isOdd basis terms =>
    unfold validFarBlock at hvalid
    unfold addFarBlock; simp only [forceInt_eq]; rw [foldUpperList_eq_foldUpperTri ((0 : Int), (0 : Int), (0 : Int))]
    let eps : ℝ := (epsOf isOdd : ℝ)
    let W : Fin m → Fin m → ℝ := fun p q => T.x p * T.x q - T.N p q
    have hWsym : ∀ p q, W p q = W q p := fun p q => by simp only [W, T.N_symm p q]; ring
    have hWnn : ∀ pq : Fin m × Fin m, 0 ≤ W pq.1 pq.2 := fun pq => sub_nonneg.mpr (T.N_le_mul pq.1 pq.2)
    let g : Fin m × Fin m → Nat → ℂ := fun pq i =>
      let (a, b, r) := basis.getD i (0, 0, 0)
      ((Complex.exp (Complex.I * ((a : ℝ) * T.θ pq.1 + (b : ℝ) * T.θ pq.2)) +
        (eps : ℂ) * Complex.exp (Complex.I * ((b : ℝ) * T.θ pq.1 + (a : ℝ) * T.θ pq.2))) / 2) * T.rho r
    rw [foldUpperTri_eval T basis.length terms
      (M := fun i j => 2 * (ss.D : ℝ) ^ 2 * ∑ pq : Fin m × Fin m, W pq.1 pq.2 * (starRingEnd ℂ (g pq i) * g pq j).re)
      (weighted_gram_symm _ _ _)
      _ (fun i j mult mp' _ _ => by
        have hi := getD_triple_inBnd hvalid i
        have hj := getD_triple_inBnd hvalid j
        rcases hbi : basis.getD i (0, 0, 0) with ⟨ai, bi, ri⟩
        rcases hbj : basis.getD j (0, 0, 0) with ⟨aj, bj, rj⟩
        rw [hbi] at hi; rw [hbj] at hj
        dsimp only at hi hj
        simp only [hbi, hbj]
        rw [KeyMap.eval_add, KeyMap.eval_add, KeyMap.eval_add, KeyMap.eval_add]
        rw [evalNatKey_canonX4 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            evalNatKey_canonX4 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            evalNatKey_canonN2 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            evalNatKey_canonN2 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        have he := sym_edge_gram_entry T W hWsym isOdd ai bi ri aj bj rj
        dsimp only at he
        have hWsum : ∀ x y : Int,
            (∑ p : Fin m, ∑ q : Fin m, (W p q : ℂ) * Complex.exp (Complex.I * ((x : ℝ) * T.θ p + (y : ℝ) * T.θ q))) =
            T.rho x * T.rho y - edgeMom T x y := fun x y => by
          rw [← sum_xx_exp_eq_rho_mul T x y]; unfold edgeMom W
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun q _ => by push_cast; ring
        rw [hWsum, hWsum] at he
        simp only [add_assoc]
        change mp'.eval T + _ = mp'.eval T + (mult : ℝ) * (2 * (ss.D : ℝ) ^ 2 *
          ∑ pq : Fin m × Fin m, W pq.1 pq.2 * (starRingEnd ℂ (g pq i) * g pq j).re)
        simp only [g, eps, hbi, hbj]
        rw [he]
        simp only [sub_mul, Complex.sub_re, prodRho, mul_one]
        have hp1 : T.rho (aj - ai) * (T.rho (bj - bi) * (T.rho (-ri) * T.rho rj)) =
            T.rho (aj - ai) * T.rho (bj - bi) * (T.rho (-ri) * T.rho rj) := by ring
        have hp2 : T.rho (bj - ai) * (T.rho (aj - bi) * (T.rho (-ri) * T.rho rj)) =
            T.rho (bj - ai) * T.rho (aj - bi) * (T.rho (-ri) * T.rho rj) := by ring
        rw [hp1, hp2]; push_cast; ring)]
    have hnn := rank1Terms_sum_nonneg (n := basis.length) terms
      (fun i j => 2 * (ss.D : ℝ) ^ 2 * ∑ pq : Fin m × Fin m, W pq.1 pq.2 * (starRingEnd ℂ (g pq i) * g pq j).re)
      (fun u => weighted_gram_nonneg (ι := Fin m × Fin m) (c := 2 * (ss.D : ℝ) ^ 2) h2D2_nn
        (fun pq => W pq.1 pq.2) hWnn g u)
    linarith

  | phaseGram basis terms =>
    unfold validFarBlock at hvalid
    unfold addFarBlock; simp only [forceInt_eq]; rw [foldUpperList_eq_foldUpperTri ((0 : Int), (0 : Int))]
    let g : Fin m → Nat → ℂ := fun p i =>
      let (k, r) := basis.getD i (0, 0)
      Complex.exp (Complex.I * ((k : ℝ) * T.θ p)) * T.rho r
    rw [foldUpperTri_eval T basis.length terms
      (M := fun i j => 2 * (ss.D : ℝ) ^ 2 * ∑ p : Fin m, T.x p * (starRingEnd ℂ (g p i) * g p j).re)
      (weighted_gram_symm _ _ _)
      _ (fun i j mult mp' _ _ => by
        have hi := getD_pair_inBnd hvalid i
        have hj := getD_pair_inBnd hvalid j
        rw [KeyMap.eval_add, evalNatKey_canonX3 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        have hsum : (∑ p : Fin m, T.x p * (starRingEnd ℂ (g p i) * g p j).re) =
            (prodRho T [(basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).1, -(basis.getD i (0, 0)).2, (basis.getD j (0, 0)).2]).re := by
          have hre : (∑ p : Fin m, T.x p * (starRingEnd ℂ (g p i) * g p j).re) =
              (∑ p : Fin m, (T.x p : ℂ) * (starRingEnd ℂ (g p i) * g p j)).re := by
            rw [Complex.re_sum]; refine Finset.sum_congr rfl fun p _ => by rw [Complex.re_ofReal_mul]
          rw [hre]; congr 1
          have hpt : ∀ p : Fin m, starRingEnd ℂ (g p i) * g p j =
              Complex.exp (Complex.I * ((((basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).1 : Int) : ℝ) * T.θ p)) *
              (T.rho (-(basis.getD i (0, 0)).2) * T.rho (basis.getD j (0, 0)).2) := fun p =>
            phase_pair_conj_mul T (basis.getD i (0, 0)).1 (basis.getD i (0, 0)).2
              (basis.getD j (0, 0)).1 (basis.getD j (0, 0)).2 p
          simp_rw [hpt]
          simp only [prodRho, mul_one]
          rw [show T.rho ((basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).1) =
            ∑ p : Fin m, (T.x p : ℂ) * Complex.exp (Complex.I * ((((basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).1 : Int) : ℝ) * T.θ p)) from rfl]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => by ring
        rw [hsum]; push_cast; ring)]
    have hnn := rank1Terms_sum_nonneg (n := basis.length) terms
      (fun i j => 2 * (ss.D : ℝ) ^ 2 * ∑ p : Fin m, T.x p * (starRingEnd ℂ (g p i) * g p j).re)
      (fun u => weighted_gram_nonneg (ι := Fin m) (c := 2 * (ss.D : ℝ) ^ 2) h2D2_nn T.x T.hx_nonneg g u)
    linarith
  | _ => exact False.elim hblk

set_option maxHeartbeats 1200000 in
/-- Part 1b of `addFarBlock_nonneg`: degree, diagonal, and Hessian Gram blocks. -/
private lemma addFarBlock_nonneg_grams2 {m : ℕ} {ss : ScaledSpec} {T : Macrostate m}
    (hSS : ValidScaledSpec ss) (hV : ValidFarState ss.spec T)
    (blk : FarBlock) (hvalid : validFarBlock blk = true) (mp : KeyMap)
    (hblk : match blk with
      | .degGram _ _ | .diagGram _ _ | .hessGram _ _ => True
      | _ => False) :
    mp.eval T ≤ (addFarBlock ss blk mp).eval T := by
  have hD2_nn : (0 : ℝ) ≤ (ss.D : ℝ) ^ 2 := sq_nonneg _
  have h2D2_nn : (0 : ℝ) ≤ 2 * (ss.D : ℝ) ^ 2 := mul_nonneg (by norm_num) hD2_nn
  cases blk with
  | degGram basis terms =>
    unfold validFarBlock at hvalid
    unfold addFarBlock; simp only [forceInt_eq]; rw [foldUpperList_eq_foldUpperTri ((0 : Int), (0 : Int))]
    let uval : ℝ := qVal ss.spec.uNum ss.spec.uDen
    let wdeg : Fin m → ℝ := fun p => T.x p * (T.deg p - uval)
    have hw_nn : ∀ p, 0 ≤ wdeg p := fun p => mul_nonneg (T.hx_nonneg p) (sub_nonneg.mpr (hV.hLS.hdeg p))
    let g : Fin m → Nat → ℂ := fun p i =>
      let (k, r) := basis.getD i (0, 0)
      Complex.exp (Complex.I * ((k : ℝ) * T.θ p)) * T.rho r
    rw [foldUpperTri_eval T basis.length terms
      (M := fun i j => 2 * (ss.D : ℝ) ^ 2 * ∑ p : Fin m, wdeg p * (starRingEnd ℂ (g p i) * g p j).re)
      (weighted_gram_symm _ _ _)
      _ (fun i j mult mp' _ _ => by
        have hi := getD_pair_inBnd hvalid i
        have hj := getD_pair_inBnd hvalid j
        rw [KeyMap.eval_add, KeyMap.eval_add,
            evalNatKey_canonN2 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            evalNatKey_canonX3 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        have hsum : (∑ p : Fin m, wdeg p * (starRingEnd ℂ (g p i) * g p j).re) =
            (edgeMom T ((basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).1) 0 * prodRho T [-(basis.getD i (0, 0)).2, (basis.getD j (0, 0)).2]).re -
            uval * (prodRho T [(basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).1, -(basis.getD i (0, 0)).2, (basis.getD j (0, 0)).2]).re := by
          have hre : (∑ p : Fin m, wdeg p * (starRingEnd ℂ (g p i) * g p j).re) =
              (∑ p : Fin m, (wdeg p : ℂ) * (starRingEnd ℂ (g p i) * g p j)).re := by
            rw [Complex.re_sum]; refine Finset.sum_congr rfl fun p _ => by rw [Complex.re_ofReal_mul]
          rw [hre]
          have hsub : (∑ p : Fin m, (wdeg p : ℂ) * (starRingEnd ℂ (g p i) * g p j)) =
              edgeMom T ((basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).1) 0 * prodRho T [-(basis.getD i (0, 0)).2, (basis.getD j (0, 0)).2] -
              (uval : ℂ) * prodRho T [(basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).1, -(basis.getD i (0, 0)).2, (basis.getD j (0, 0)).2] := by
            have hpt : ∀ p : Fin m, starRingEnd ℂ (g p i) * g p j =
                Complex.exp (Complex.I * ((((basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).1 : Int) : ℝ) * T.θ p)) *
                (T.rho (-(basis.getD i (0, 0)).2) * T.rho (basis.getD j (0, 0)).2) := fun p =>
              phase_pair_conj_mul T (basis.getD i (0, 0)).1 (basis.getD i (0, 0)).2
                (basis.getD j (0, 0)).1 (basis.getD j (0, 0)).2 p
            simp_rw [hpt]
            set dk := (basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).1
            set R := T.rho (-(basis.getD i (0, 0)).2) * T.rho (basis.getD j (0, 0)).2
            have h1 : edgeMom T dk 0 * prodRho T [-(basis.getD i (0, 0)).2, (basis.getD j (0, 0)).2] =
                ∑ p : Fin m, (T.x p : ℂ) * (T.deg p : ℂ) * (Complex.exp (Complex.I * ((dk : ℝ) * T.θ p)) * R) := by
              unfold edgeMom Macrostate.N Macrostate.deg
              simp only [prodRho, Int.cast_zero, Complex.ofReal_zero, zero_mul, add_zero, mul_one, Complex.ofReal_sum, Complex.ofReal_mul]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun q _ => by dsimp only [R]; ring
            have h2 : (uval : ℂ) * prodRho T [dk, -(basis.getD i (0, 0)).2, (basis.getD j (0, 0)).2] =
                ∑ p : Fin m, (T.x p : ℂ) * (uval : ℂ) * (Complex.exp (Complex.I * ((dk : ℝ) * T.θ p)) * R) := by
              simp only [prodRho, mul_one]
              rw [show T.rho dk = ∑ p : Fin m, (T.x p : ℂ) * Complex.exp (Complex.I * ((dk : ℝ) * T.θ p)) from rfl]
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => by ring
            rw [h1, h2, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun p _ => by
              simp only [wdeg, Complex.ofReal_mul, Complex.ofReal_sub]; ring
          rw [hsub, Complex.sub_re, Complex.re_ofReal_mul]
        rw [hsum]; have hu := hSS.hu; dsimp only [uval]; push_cast
        linear_combination -2 * (ss.D : ℝ) * (mult : ℝ) * (prodRho T [(basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).1, -(basis.getD i (0, 0)).2, (basis.getD j (0, 0)).2]).re * hu)]
    have hnn := rank1Terms_sum_nonneg (n := basis.length) terms
      (fun i j => 2 * (ss.D : ℝ) ^ 2 * ∑ p : Fin m, wdeg p * (starRingEnd ℂ (g p i) * g p j).re)
      (fun u => weighted_gram_nonneg (ι := Fin m) (c := 2 * (ss.D : ℝ) ^ 2) h2D2_nn wdeg hw_nn g u)
    linarith

  | diagGram basis terms =>
    unfold validFarBlock at hvalid
    unfold addFarBlock; simp only [forceInt_eq]; rw [foldUpperList_eq_foldUpperTri ((0 : Int), (0 : Int))]
    let wdiag : Fin m → ℝ := fun p => T.x p * T.diagC p
    have hw_nn : ∀ p, 0 ≤ wdiag p := fun p => mul_nonneg (T.hx_nonneg p) (hV.hLS.hdiag p)
    let g : Fin m → Nat → ℂ := fun p i =>
      let (k, r) := basis.getD i (0, 0)
      Complex.exp (Complex.I * ((k : ℝ) * T.θ p)) * T.rho r
    rw [foldUpperTri_eval T basis.length terms
      (M := fun i j => 2 * (ss.D : ℝ) ^ 2 * ∑ p : Fin m, wdiag p * (starRingEnd ℂ (g p i) * g p j).re)
      (weighted_gram_symm _ _ _)
      _ (fun i j mult mp' _ _ => by
        have hi := getD_pair_inBnd hvalid i
        have hj := getD_pair_inBnd hvalid j
        rw [KeyMap.eval_add, KeyMap.eval_add,
            evalNatKey_canonN2 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            evalNatKey_canonN2 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        have hsum : (∑ p : Fin m, wdiag p * (starRingEnd ℂ (g p i) * g p j).re) =
            (1 / 2 : ℝ) * ((edgeMom T ((basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).1 + 1) (-1) * prodRho T [-(basis.getD i (0, 0)).2, (basis.getD j (0, 0)).2]).re +
                           (edgeMom T ((basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).1 - 1) 1 * prodRho T [-(basis.getD i (0, 0)).2, (basis.getD j (0, 0)).2]).re) := by
          have hre : (∑ p : Fin m, wdiag p * (starRingEnd ℂ (g p i) * g p j).re) =
              (∑ p : Fin m, (wdiag p : ℂ) * (starRingEnd ℂ (g p i) * g p j)).re := by
            rw [Complex.re_sum]; refine Finset.sum_congr rfl fun p _ => by rw [Complex.re_ofReal_mul]
          rw [hre]
          have hce : (∑ p : Fin m, (wdiag p : ℂ) * (starRingEnd ℂ (g p i) * g p j)) =
              ((1 / 2 : ℝ) : ℂ) *
                ((edgeMom T ((basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).1 + 1) (-1) +
                  edgeMom T ((basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).1 - 1) 1) *
                 prodRho T [-(basis.getD i (0, 0)).2, (basis.getD j (0, 0)).2]) := by
            have hpt : ∀ p : Fin m, starRingEnd ℂ (g p i) * g p j =
                Complex.exp (Complex.I * ((((basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).1 : Int) : ℝ) * T.θ p)) *
                (T.rho (-(basis.getD i (0, 0)).2) * T.rho (basis.getD j (0, 0)).2) := fun p =>
              phase_pair_conj_mul T (basis.getD i (0, 0)).1 (basis.getD i (0, 0)).2
                (basis.getD j (0, 0)).1 (basis.getD j (0, 0)).2 p
            simp_rw [hpt]
            unfold wdiag Macrostate.diagC edgeMom Macrostate.N
            simp only [prodRho, mul_one, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p _ => ?_
            refine Finset.sum_congr rfl fun q _ => ?_
            have hcos := cexp_add_cexp_neg (T.θ p - T.θ q)
            have he1 : Complex.exp (Complex.I * ((T.θ p - T.θ q : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((((basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).1 : Int) : ℝ) * T.θ p)) =
                Complex.exp (Complex.I * ((((basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).1 + 1 : Int) : ℝ) * T.θ p + ((-1 : Int) : ℝ) * T.θ q)) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
            have he2 : Complex.exp (Complex.I * -((T.θ p - T.θ q : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((((basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).1 : Int) : ℝ) * T.θ p)) =
                Complex.exp (Complex.I * ((((basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).1 - 1 : Int) : ℝ) * T.θ p + ((1 : Int) : ℝ) * T.θ q)) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
            have h2c : ((2 * Real.cos (T.θ p - T.θ q) : ℝ) : ℂ) = 2 * (Real.cos (T.θ p - T.θ q) : ℂ) := by
              rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
            rw [h2c] at hcos
            have hhalf : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
            rw [hhalf]
            linear_combination
              -(1 / 2 : ℂ) * (T.x p : ℂ) * (T.x q : ℂ) * (T.P p q : ℂ) *
                Complex.exp (Complex.I * ((((basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).1 : Int) : ℝ) * T.θ p)) *
                (T.rho (-(basis.getD i (0, 0)).2) * T.rho (basis.getD j (0, 0)).2) * hcos +
              (1 / 2 : ℂ) * (T.x p : ℂ) * (T.x q : ℂ) * (T.P p q : ℂ) *
                (T.rho (-(basis.getD i (0, 0)).2) * T.rho (basis.getD j (0, 0)).2) * (he1 + he2)
          rw [hce, Complex.re_ofReal_mul, add_mul, Complex.add_re]
        rw [hsum]; push_cast; ring)]
    have hnn := rank1Terms_sum_nonneg (n := basis.length) terms
      (fun i j => 2 * (ss.D : ℝ) ^ 2 * ∑ p : Fin m, wdiag p * (starRingEnd ℂ (g p i) * g p j).re)
      (fun u => weighted_gram_nonneg (ι := Fin m) (c := 2 * (ss.D : ℝ) ^ 2) h2D2_nn wdiag hw_nn g u)
    linarith

  | hessGram basis terms =>
    unfold validFarBlock at hvalid
    unfold addFarBlock; simp only [forceInt_eq]; rw [foldUpperList_eq_foldUpperTri ((0 : Int), (0 : Int))]
    let g : Nat → Fin m → ℂ := fun i p =>
      let (k, r) := basis.getD i (0, 0)
      Complex.exp (Complex.I * ((k : ℝ) * T.θ p)) * T.rho r
    let Mhess : Nat → Nat → ℝ := fun i j => (ss.D : ℝ) ^ 2 *
      ∑ p : Fin m, ∑ q : Fin m, T.N p q * Real.cos (T.θ p - T.θ q) *
        (starRingEnd ℂ (g i p - g i q) * (g j p - g j q)).re
    have hMsym : ∀ i j, Mhess i j = Mhess j i := fun i j =>
      congr_arg ((ss.D : ℝ) ^ 2 * ·) (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
        rw [conj_mul_re_symm])
    rw [foldUpperTri_eval T basis.length terms Mhess hMsym
      _ (fun i j mult mp' _ _ => by
        have hi := getD_pair_inBnd hvalid i
        have hj := getD_pair_inBnd hvalid j
        rw [KeyMap.eval_add, KeyMap.eval_add, KeyMap.eval_add, KeyMap.eval_add,
            evalNatKey_canonN2 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            evalNatKey_canonN2 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            evalNatKey_canonN2 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            evalNatKey_canonN2 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        have he := hess_gram_entry T (basis.getD i (0, 0)).1 (basis.getD i (0, 0)).2
          (basis.getD j (0, 0)).1 (basis.getD j (0, 0)).2
        dsimp only [Mhess, g]
        push_cast; linear_combination 2 * (ss.D : ℝ) ^ 2 * (mult : ℝ) * (-he))]
    have hnn := rank1Terms_sum_nonneg (n := basis.length) terms Mhess (fun u => by
      have hrew : (∑ i ∈ Finset.range basis.length, ∑ j ∈ Finset.range basis.length, u i * u j * Mhess i j) =
          (ss.D : ℝ) ^ 2 * T.hessQ (fun p => ∑ i ∈ Finset.range basis.length, (u i : ℂ) * g i p) := by
        rw [hessQ_linear_comb T u g, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by dsimp only [Mhess]; ring
      rw [hrew]; exact mul_nonneg hD2_nn (hV.hLS.hhess _))
    linarith
  | _ => exact False.elim hblk

set_option maxHeartbeats 1200000 in
/-- Part 2 of `addFarBlock_nonneg`: the `D_4`-localized, Toeplitz, scalar-localizer, and equilibrium blocks. -/
private lemma addFarBlock_nonneg_rest {m : ℕ} {ss : ScaledSpec} {T : Macrostate m}
    (hSS : ValidScaledSpec ss) (hV : ValidFarState ss.spec T)
    (blk : FarBlock) (hvalid : validFarBlock blk = true) (mp : KeyMap)
    (hblk : match blk with
      | .massGram _ _ | .edgeSymGram _ _ _ | .compSymGram _ _ _
      | .phaseGram _ _ | .degGram _ _ | .diagGram _ _ | .hessGram _ _ => False
      | _ => True) :
    mp.eval T ≤ (addFarBlock ss blk mp).eval T := by
  have hD_nn : (0 : ℝ) ≤ (ss.D : ℝ) := Nat.cast_nonneg _
  have hD2_nn : (0 : ℝ) ≤ (ss.D : ℝ) ^ 2 := sq_nonneg _
  have h2D2_nn : (0 : ℝ) ≤ 2 * (ss.D : ℝ) ^ 2 := mul_nonneg (by norm_num) hD2_nn
  have hdlo_nn : 0 ≤ evalLoc T ss.spec .dLo := evalLoc_nonneg hV .dLo
  cases blk with
  | massGram _ _ | edgeSymGram _ _ _ | compSymGram _ _ _
  | phaseGram _ _ | degGram _ _ | diagGram _ _ | hessGram _ _ => exact False.elim hblk

  | dloEdgeSym isOdd basis terms =>
    unfold validFarBlock at hvalid
    unfold addFarBlock; simp only [forceInt_eq]; rw [foldUpperList_eq_foldUpperTri ((0 : Int), (0 : Int))]
    let eps : ℝ := (epsOf isOdd : ℝ)
    let g : Fin m × Fin m → Nat → ℂ := fun pq i =>
      let (a, b) := basis.getD i (0, 0)
      ((Complex.exp (Complex.I * ((a : ℝ) * T.θ pq.1 + (b : ℝ) * T.θ pq.2)) +
        (eps : ℂ) * Complex.exp (Complex.I * ((b : ℝ) * T.θ pq.1 + (a : ℝ) * T.θ pq.2))) / 2) * T.rho 0
    rw [foldUpperTri_eval T basis.length terms
      (M := fun i j => 2 * (ss.D : ℝ) ^ 2 * evalLoc T ss.spec .dLo *
        ∑ pq : Fin m × Fin m, T.N pq.1 pq.2 * (starRingEnd ℂ (g pq i) * g pq j).re)
      (weighted_gram_symm _ _ _)
      _ (fun i j mult mp' _ _ => by
        have hi := getD_pair_inBnd hvalid i
        have hj := getD_pair_inBnd hvalid j
        rw [KeyMap.eval_add, KeyMap.eval_add, KeyMap.eval_add, KeyMap.eval_add,
            evalNatKey_canonN0 T (by omega) (by omega) (by omega) (by omega),
            evalNatKey_canonN0 T (by omega) (by omega) (by omega) (by omega),
            evalNatKey_canonN2 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            evalNatKey_canonN2 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        have he := sym_edge_gram_entry T T.N T.N_symm isOdd
          (basis.getD i (0, 0)).1 (basis.getD i (0, 0)).2 0
          (basis.getD j (0, 0)).1 (basis.getD j (0, 0)).2 0
        dsimp only at he
        have h44 : prodRho T [4, -4] = ((‖T.rho 4‖ ^ 2 : ℝ) : ℂ) := by
          simp only [prodRho, rho_neg, mul_one, Complex.mul_conj', ← Complex.ofReal_pow]
        have hre44 : ∀ z : ℂ, (z * prodRho T [4, -4]).re = ‖T.rho 4‖ ^ 2 * z.re := fun z => by
          rw [h44, mul_comm, Complex.re_ofReal_mul]
        rw [hre44, hre44]
        simp only [add_assoc]
        change mp'.eval T + _ = mp'.eval T + (mult : ℝ) * (2 * (ss.D : ℝ) ^ 2 * evalLoc T ss.spec .dLo *
          ∑ pq : Fin m × Fin m, T.N pq.1 pq.2 * (starRingEnd ℂ (g pq i) * g pq j).re)
        rw [show (∑ pq : Fin m × Fin m, T.N pq.1 pq.2 * (starRingEnd ℂ (g pq i) * g pq j).re) = _ from he]
        have he1 : (∑ p : Fin m, ∑ q : Fin m, (T.N p q : ℂ) *
            Complex.exp (Complex.I * ((((basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).1 : Int) : ℝ) * T.θ p +
              (((basis.getD j (0, 0)).2 - (basis.getD i (0, 0)).2 : Int) : ℝ) * T.θ q))) =
            edgeMom T ((basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).1) ((basis.getD j (0, 0)).2 - (basis.getD i (0, 0)).2) := rfl
        have he2 : (∑ p : Fin m, ∑ q : Fin m, (T.N p q : ℂ) *
            Complex.exp (Complex.I * ((((basis.getD j (0, 0)).2 - (basis.getD i (0, 0)).1 : Int) : ℝ) * T.θ p +
              (((basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).2 : Int) : ℝ) * T.θ q))) =
            edgeMom T ((basis.getD j (0, 0)).2 - (basis.getD i (0, 0)).1) ((basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).2) := rfl
        rw [he1, he2]
        simp only [prodRho, evalLoc, neg_zero, rho_zero, mul_one]
        have hd := hSS.hdLo
        simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast]
        linear_combination ((mult : ℝ) * (ss.D : ℝ) *
          ((edgeMom T ((basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).1) ((basis.getD j (0, 0)).2 - (basis.getD i (0, 0)).2)).re +
           (epsOf isOdd : ℝ) * (edgeMom T ((basis.getD j (0, 0)).2 - (basis.getD i (0, 0)).1) ((basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).2)).re)) * hd)]
    have hnn := rank1Terms_sum_nonneg (n := basis.length) terms
      (fun i j => 2 * (ss.D : ℝ) ^ 2 * evalLoc T ss.spec .dLo *
        ∑ pq : Fin m × Fin m, T.N pq.1 pq.2 * (starRingEnd ℂ (g pq i) * g pq j).re)
      (fun u => weighted_gram_nonneg (ι := Fin m × Fin m)
        (c := 2 * (ss.D : ℝ) ^ 2 * evalLoc T ss.spec .dLo)
        (mul_nonneg h2D2_nn hdlo_nn) (fun pq => T.N pq.1 pq.2) (fun pq => T.N_nonneg pq.1 pq.2) g u)
    linarith

  | dloCompSym isOdd basis terms =>
    unfold validFarBlock at hvalid
    unfold addFarBlock; simp only [forceInt_eq]; rw [foldUpperList_eq_foldUpperTri ((0 : Int), (0 : Int))]
    let eps : ℝ := (epsOf isOdd : ℝ)
    let W : Fin m → Fin m → ℝ := fun p q => T.x p * T.x q - T.N p q
    have hWsym : ∀ p q, W p q = W q p := fun p q => by simp only [W, T.N_symm p q]; ring
    have hWnn : ∀ pq : Fin m × Fin m, 0 ≤ W pq.1 pq.2 := fun pq => sub_nonneg.mpr (T.N_le_mul pq.1 pq.2)
    let g : Fin m × Fin m → Nat → ℂ := fun pq i =>
      let (a, b) := basis.getD i (0, 0)
      ((Complex.exp (Complex.I * ((a : ℝ) * T.θ pq.1 + (b : ℝ) * T.θ pq.2)) +
        (eps : ℂ) * Complex.exp (Complex.I * ((b : ℝ) * T.θ pq.1 + (a : ℝ) * T.θ pq.2))) / 2) * T.rho 0
    rw [foldUpperTri_eval T basis.length terms
      (M := fun i j => 2 * (ss.D : ℝ) ^ 2 * evalLoc T ss.spec .dLo *
        ∑ pq : Fin m × Fin m, W pq.1 pq.2 * (starRingEnd ℂ (g pq i) * g pq j).re)
      (weighted_gram_symm _ _ _)
      _ (fun i j mult mp' _ _ => by
        have hi := getD_pair_inBnd hvalid i
        have hj := getD_pair_inBnd hvalid j
        rw [KeyMap.eval_add, KeyMap.eval_add, KeyMap.eval_add, KeyMap.eval_add,
            KeyMap.eval_add, KeyMap.eval_add, KeyMap.eval_add, KeyMap.eval_add,
            evalNatKey_canonX2 T (by omega) (by omega) (by omega) (by omega),
            evalNatKey_canonX2 T (by omega) (by omega) (by omega) (by omega),
            evalNatKey_canonN0 T (by omega) (by omega) (by omega) (by omega),
            evalNatKey_canonN0 T (by omega) (by omega) (by omega) (by omega),
            evalNatKey_canonX4 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            evalNatKey_canonX4 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            evalNatKey_canonN2 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            evalNatKey_canonN2 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        have he := sym_edge_gram_entry T W hWsym isOdd
          (basis.getD i (0, 0)).1 (basis.getD i (0, 0)).2 0
          (basis.getD j (0, 0)).1 (basis.getD j (0, 0)).2 0
        dsimp only at he
        have hWsum : ∀ x y : Int,
            (∑ p : Fin m, ∑ q : Fin m, (W p q : ℂ) * Complex.exp (Complex.I * ((x : ℝ) * T.θ p + (y : ℝ) * T.θ q))) =
            T.rho x * T.rho y - edgeMom T x y := fun x y => by
          rw [← sum_xx_exp_eq_rho_mul T x y]; unfold edgeMom W
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun q _ => by push_cast; ring
        rw [hWsum, hWsum] at he
        have h44 : prodRho T [4, -4] = ((‖T.rho 4‖ ^ 2 : ℝ) : ℂ) := by
          simp only [prodRho, rho_neg, mul_one, Complex.mul_conj', ← Complex.ofReal_pow]
        have hreN4 : ∀ z : ℂ, (z * prodRho T [4, -4]).re = ‖T.rho 4‖ ^ 2 * z.re := fun z => by
          rw [h44, mul_comm, Complex.re_ofReal_mul]
        have hreX4 : ∀ x y : Int, (prodRho T [x, y, 4, -4]).re = ‖T.rho 4‖ ^ 2 * (T.rho x * T.rho y).re := fun x y => by
          have : prodRho T [x, y, 4, -4] = ((‖T.rho 4‖ ^ 2 : ℝ) : ℂ) * (T.rho x * T.rho y) := by
            simp only [prodRho, rho_neg, mul_one]
            have h : T.rho 4 * starRingEnd ℂ (T.rho 4) = ((‖T.rho 4‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.mul_conj', ← Complex.ofReal_pow]
            calc T.rho x * (T.rho y * (T.rho 4 * starRingEnd ℂ (T.rho 4)))
                = (T.rho 4 * starRingEnd ℂ (T.rho 4)) * (T.rho x * T.rho y) := by ring
              _ = _ := by rw [h]
          rw [this, Complex.re_ofReal_mul]
        rw [hreN4, hreN4, hreX4, hreX4]
        simp only [add_assoc]
        change mp'.eval T + _ = mp'.eval T + (mult : ℝ) * (2 * (ss.D : ℝ) ^ 2 * evalLoc T ss.spec .dLo *
          ∑ pq : Fin m × Fin m, W pq.1 pq.2 * (starRingEnd ℂ (g pq i) * g pq j).re)
        rw [show (∑ pq : Fin m × Fin m, W pq.1 pq.2 * (starRingEnd ℂ (g pq i) * g pq j).re) = _ from he]
        simp only [neg_zero, rho_zero, mul_one, Complex.sub_re, prodRho, eps, evalLoc]
        have hd := hSS.hdLo; push_cast
        linear_combination ((mult : ℝ) * (ss.D : ℝ) *
          (((T.rho ((basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).1) * T.rho ((basis.getD j (0, 0)).2 - (basis.getD i (0, 0)).2)).re -
            (edgeMom T ((basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).1) ((basis.getD j (0, 0)).2 - (basis.getD i (0, 0)).2)).re) +
           (epsOf isOdd : ℝ) * ((T.rho ((basis.getD j (0, 0)).2 - (basis.getD i (0, 0)).1) * T.rho ((basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).2)).re -
            (edgeMom T ((basis.getD j (0, 0)).2 - (basis.getD i (0, 0)).1) ((basis.getD j (0, 0)).1 - (basis.getD i (0, 0)).2)).re))) * hd)]
    have hnn := rank1Terms_sum_nonneg (n := basis.length) terms
      (fun i j => 2 * (ss.D : ℝ) ^ 2 * evalLoc T ss.spec .dLo *
        ∑ pq : Fin m × Fin m, W pq.1 pq.2 * (starRingEnd ℂ (g pq i) * g pq j).re)
      (fun u => weighted_gram_nonneg (ι := Fin m × Fin m)
        (c := 2 * (ss.D : ℝ) ^ 2 * evalLoc T ss.spec .dLo)
        (mul_nonneg h2D2_nn hdlo_nn) (fun pq => W pq.1 pq.2) hWnn g u)
    linarith

  | dloHess1 w k =>
    unfold validFarBlock at hvalid
    have hk := (inBnd_iff k).mp hvalid
    unfold addFarBlock
    simp only [forceInt_eq, KeyMap.eval_add]
    rw [evalNatKey_canonN0 T (by omega) (by omega) (by omega) (by omega),
        evalNatKey_canonN0 T (by omega) (by omega) (by omega) (by omega),
        evalNatKey_canonN0 T (by omega) (by omega) (by omega) (by omega),
        evalNatKey_canonN0 T (by omega) (by omega) (by omega) (by omega),
        evalNatKey_canonN2 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        evalNatKey_canonN2 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        evalNatKey_canonN2 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        evalNatKey_canonN2 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    have h44 : prodRho T [4, -4] = ((‖T.rho 4‖ ^ 2 : ℝ) : ℂ) := by
      simp only [prodRho, rho_neg, mul_one, Complex.mul_conj', ← Complex.ofReal_pow]
    have hre44 : ∀ z : ℂ, (z * prodRho T [4, -4]).re = ‖T.rho 4‖ ^ 2 * z.re := fun z => by
      rw [h44, mul_comm, Complex.re_ofReal_mul]
    rw [hre44, hre44, hre44, hre44]
    have hQ := hessQ_single_mode T k
    have hQnn : 0 ≤ T.hessQ (fun p => Complex.exp (Complex.I * ((k : ℝ) * T.θ p))) := hV.hLS.hhess _
    have hval : 0 ≤ (w : ℝ) * (ss.D : ℝ) ^ 2 * evalLoc T ss.spec .dLo *
        T.hessQ (fun p => Complex.exp (Complex.I * ((k : ℝ) * T.θ p))) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg w) hD2_nn) hdlo_nn) hQnn
    rw [hQ] at hval; unfold evalLoc at hval; simp only [Complex.add_re, Complex.sub_re] at hval
    have hEq : mp.eval T +
        (((ss.D : Int) * ss.dLoS * (w : Int) : Int) : ℝ) * (edgeMom T 1 (-1)).re +
        ((-((ss.D : Int) * ss.dLoS * (w : Int)) : Int) : ℝ) * (edgeMom T (-k + 1) (k - 1)).re +
        (((ss.D : Int) * ss.dLoS * (w : Int) : Int) : ℝ) * (edgeMom T (-1) 1).re +
        ((-((ss.D : Int) * ss.dLoS * (w : Int)) : Int) : ℝ) * (edgeMom T (-k - 1) (k + 1)).re +
        ((-((ss.D : Int) * (ss.D : Int)) * (w : Int) : Int) : ℝ) * (‖T.rho 4‖ ^ 2 * (edgeMom T 1 (-1)).re) +
        ((((ss.D : Int) * (ss.D : Int)) * (w : Int) : Int) : ℝ) * (‖T.rho 4‖ ^ 2 * (edgeMom T (-k + 1) (k - 1)).re) +
        ((-((ss.D : Int) * (ss.D : Int)) * (w : Int) : Int) : ℝ) * (‖T.rho 4‖ ^ 2 * (edgeMom T (-1) 1).re) +
        ((((ss.D : Int) * (ss.D : Int)) * (w : Int) : Int) : ℝ) * (‖T.rho 4‖ ^ 2 * (edgeMom T (-k - 1) (k + 1)).re) =
        mp.eval T + (w : ℝ) * (ss.D : ℝ) ^ 2 * ((1 - qVal ss.spec.dLoNum ss.spec.dLoDen) - ‖T.rho 4‖ ^ 2) *
          ((edgeMom T 1 (-1)).re - (edgeMom T (-k + 1) (k - 1)).re +
           ((edgeMom T (-1) 1).re - (edgeMom T (-k - 1) (k + 1)).re)) := by
      push_cast; rw [hSS.hdLo]; ring
    push_cast at hEq ⊢
    linarith

  | dloDeg0 w =>
    unfold addFarBlock
    simp only [forceInt_eq, KeyMap.eval_add]
    rw [evalNatKey_canonN0 T (by omega) (by omega) (by omega) (by omega),
        evalNatKey_zero,
        evalNatKey_canonN2 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        evalNatKey_norm_sq T (by omega) (by omega)]
    have h44 : prodRho T [4, -4] = ((‖T.rho 4‖ ^ 2 : ℝ) : ℂ) := by
      simp only [prodRho, rho_neg, mul_one, Complex.mul_conj', ← Complex.ofReal_pow]
    have hre44 : ∀ z : ℂ, (z * prodRho T [4, -4]).re = ‖T.rho 4‖ ^ 2 * z.re := fun z => by
      rw [h44, mul_comm, Complex.re_ofReal_mul]
    rw [hre44]
    have hdeg_sum : (edgeMom T 0 0).re - qVal ss.spec.uNum ss.spec.uDen = ∑ p : Fin m, T.x p * (T.deg p - qVal ss.spec.uNum ss.spec.uDen) := by
      have he00 : (edgeMom T 0 0).re = ∑ p : Fin m, T.x p * T.deg p := by
        unfold edgeMom Macrostate.deg Macrostate.N
        simp only [Int.cast_zero, Complex.ofReal_zero, zero_mul, add_zero, mul_zero, Complex.exp_zero, mul_one, Complex.re_sum, Complex.ofReal_re]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
      rw [he00]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, T.hx_sum, one_mul]
    have hdeg_nn : 0 ≤ (edgeMom T 0 0).re - qVal ss.spec.uNum ss.spec.uDen := by
      rw [hdeg_sum]
      exact Finset.sum_nonneg fun p _ => mul_nonneg (T.hx_nonneg p) (sub_nonneg.mpr (hV.hLS.hdeg p))
    have hval : 0 ≤ 2 * (w : ℝ) * (ss.D : ℝ) ^ 2 * evalLoc T ss.spec .dLo * ((edgeMom T 0 0).re - qVal ss.spec.uNum ss.spec.uDen) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hD2_nn) hdlo_nn) hdeg_nn
    dsimp only [evalLoc] at hval
    have hEq : mp.eval T +
        ((2 * (ss.D : Int) * ss.dLoS * (w : Int) : Int) : ℝ) * (edgeMom T 0 0).re +
        ((-2 * ss.uS * ss.dLoS * (w : Int) : Int) : ℝ) * 1 +
        ((-(2 * ((ss.D : Int) * (ss.D : Int))) * (w : Int) : Int) : ℝ) * (‖T.rho 4‖ ^ 2 * (edgeMom T 0 0).re) +
        ((2 * (ss.D : Int) * ss.uS * (w : Int) : Int) : ℝ) * ‖T.rho 4‖ ^ 2 =
        mp.eval T + 2 * (w : ℝ) * (ss.D : ℝ) ^ 2 * ((1 - qVal ss.spec.dLoNum ss.spec.dLoDen) - ‖T.rho 4‖ ^ 2) *
          ((edgeMom T 0 0).re - qVal ss.spec.uNum ss.spec.uDen) := by
      push_cast; rw [hSS.hdLo, hSS.hu]; ring
    push_cast at hEq ⊢
    linarith

  | dloDiag0 w =>
    unfold addFarBlock
    simp only [forceInt_eq, KeyMap.eval_add]
    rw [evalNatKey_canonN0 T (by omega) (by omega) (by omega) (by omega),
        evalNatKey_canonN2 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    have h44 : prodRho T [4, -4] = ((‖T.rho 4‖ ^ 2 : ℝ) : ℂ) := by
      simp only [prodRho, rho_neg, mul_one, Complex.mul_conj', ← Complex.ofReal_pow]
    have hre44 : (edgeMom T 1 (-1) * prodRho T [4, -4]).re = ‖T.rho 4‖ ^ 2 * (edgeMom T 1 (-1)).re := by
      rw [h44, mul_comm, Complex.re_ofReal_mul]
    rw [hre44]
    have hdiag_nn : 0 ≤ (edgeMom T 1 (-1)).re := by
      rw [← diag_sum_eq_edgeMom T]
      exact Finset.sum_nonneg fun p _ => mul_nonneg (T.hx_nonneg p) (hV.hLS.hdiag p)
    have hval : 0 ≤ 2 * (w : ℝ) * (ss.D : ℝ) ^ 2 * evalLoc T ss.spec .dLo * (edgeMom T 1 (-1)).re :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hD2_nn) hdlo_nn) hdiag_nn
    unfold evalLoc at hval
    have hEq : mp.eval T +
        ((2 * (ss.D : Int) * ss.dLoS * (w : Int) : Int) : ℝ) * (edgeMom T 1 (-1)).re +
        ((-(2 * ((ss.D : Int) * (ss.D : Int))) * (w : Int) : Int) : ℝ) * (‖T.rho 4‖ ^ 2 * (edgeMom T 1 (-1)).re) =
        mp.eval T + 2 * (w : ℝ) * (ss.D : ℝ) ^ 2 * ((1 - qVal ss.spec.dLoNum ss.spec.dLoDen) - ‖T.rho 4‖ ^ 2) *
          (edgeMom T 1 (-1)).re := by
      push_cast; rw [hSS.hdLo]; ring
    linarith

  | toeplitzLoc loc n terms =>
    unfold validFarBlock at hvalid
    have hn12 : n ≤ 12 := Nat.le_of_ble_eq_true hvalid
    unfold addFarBlock; simp only [forceInt_eq]
    let g : Fin m × Fin m → Nat → ℂ := fun pq i =>
      Complex.exp (Complex.I * ((i : ℝ) * (T.θ pq.1 - T.θ pq.2)))
    have hloc_nn : 0 ≤ evalLoc T ss.spec loc := evalLoc_nonneg hV loc
    have hws_bnd : ∀ p ∈ (locScaledTerms ss loc).2, -31 ≤ p.1 ∧ p.1 ≤ 31 := fun p hp => by
      have := locScaledTerms_keys_inBnd ss loc p hp; omega
    rw [foldUpperTri_eval T n terms
      (M := fun i j => 2 * (ss.D : ℝ) ^ 2 * evalLoc T ss.spec loc *
        ∑ pq : Fin m × Fin m, (T.x pq.1 * T.x pq.2) * (starRingEnd ℂ (g pq i) * g pq j).re)
      (weighted_gram_symm _ _ _)
      _ (fun i j mult mp' hi hj => by
        rw [foldl_loc_prod_eval T _ _ (by omega) (by omega) _ hws_bnd,
            KeyMap.eval_add, evalNatKey_norm_sq T (by omega) (by omega)]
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
          rw [harg, Complex.exp_ofReal_mul_I_re]
        rw [htoep]; dsimp only at hloc ⊢; push_cast
        linear_combination 2 * (ss.D : ℝ) * (mult : ℝ) * ‖T.rho ((j : Int) - (i : Int))‖ ^ 2 * hloc)]
    have hnn := rank1Terms_sum_nonneg (n := n) terms
      (fun i j => 2 * (ss.D : ℝ) ^ 2 * evalLoc T ss.spec loc *
        ∑ pq : Fin m × Fin m, (T.x pq.1 * T.x pq.2) * (starRingEnd ℂ (g pq i) * g pq j).re)
      (fun u => weighted_gram_nonneg (ι := Fin m × Fin m)
        (c := 2 * (ss.D : ℝ) ^ 2 * evalLoc T ss.spec loc)
        (mul_nonneg h2D2_nn hloc_nn)
        (fun pq => T.x pq.1 * T.x pq.2) (fun pq => mul_nonneg (T.hx_nonneg pq.1) (T.hx_nonneg pq.2)) g u)
    linarith

  | phaseLoc w loc j =>
    unfold validFarBlock at hvalid
    have hj := (inBnd_iff j).mp hvalid
    have hws_bnd : ∀ p ∈ (locScaledTerms ss loc).2, -31 ≤ p.1 ∧ p.1 ≤ 31 := fun p hp => by
      have := locScaledTerms_keys_inBnd ss loc p hp; omega
    unfold addFarBlock; simp only [forceInt_eq]
    rw [foldl_loc_prod_eval T _ _ (by omega) (by omega) _ hws_bnd,
        KeyMap.eval_add, evalNatKey_norm_sq T (by omega) (by omega)]
    have hloc := locScaledTerms_eq T hSS loc
    have hval : 0 ≤ 2 * (w : ℝ) * (ss.D : ℝ) ^ 2 * evalLoc T ss.spec loc * ‖T.rho j‖ ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hD2_nn) (evalLoc_nonneg hV loc)) (sq_nonneg _)
    dsimp only at hloc ⊢
    have hEq : mp.eval T + ((2 * (ss.D : Int) * (locScaledTerms ss loc).1 * (w : Int) : Int) : ℝ) * ‖T.rho j‖ ^ 2 +
        ((2 * (ss.D : Int) * (w : Int) : Int) : ℝ) * ‖T.rho j‖ ^ 2 *
          ((locScaledTerms ss loc).2.map fun (k, wk) => (wk : ℝ) * ‖T.rho k‖ ^ 2).sum =
        mp.eval T + 2 * (w : ℝ) * (ss.D : ℝ) ^ 2 * evalLoc T ss.spec loc * ‖T.rho j‖ ^ 2 := by
      push_cast; linear_combination 2 * (w : ℝ) * (ss.D : ℝ) * ‖T.rho j‖ ^ 2 * hloc
    push_cast at hEq ⊢
    linarith

  | pairLoc w loc1 loc2 =>
    unfold addFarBlock; simp only [forceInt_eq]
    set p1 := locScaledTerms ss loc1
    set p2 := locScaledTerms ss loc2
    have h1 := locScaledTerms_eq T hSS loc1
    have h2 := locScaledTerms_eq T hSS loc2
    have hp1_bnd : ∀ p ∈ p1.2, -31 ≤ p.1 ∧ p.1 ≤ 31 := fun p hp => by
      have := locScaledTerms_keys_inBnd ss loc1 p hp; omega
    have hp2_bnd : ∀ p ∈ p2.2, -31 ≤ p.1 ∧ p.1 ≤ 31 := fun p hp => by
      have := locScaledTerms_keys_inBnd ss loc2 p hp; omega
    -- Prove nested foldl over p1.2 and p2.2 equals the exact product!
    have hfold1 : ∀ (l : List (Int × Int)) (_ : ∀ p ∈ l, -31 ≤ p.1 ∧ p.1 ≤ 31) (c : Int) (m0 : KeyMap),
        (l.foldl (fun acc (m1, c1) => acc.add (canonX4Nat m1 (-m1) 0 0) (c * c1)) m0).eval T =
        m0.eval T + (c : ℝ) * (l.map fun (m1, c1) => (c1 : ℝ) * ‖T.rho m1‖ ^ 2).sum := by
      intro l; induction l with
      | nil => intro _ c m0; simp
      | cons hd tl ih =>
        intro hl c m0; rcases hd with ⟨m1, c1⟩
        have hm1 := hl (m1, c1) (List.mem_cons_self ..)
        have htl : ∀ p ∈ tl, -31 ≤ p.1 ∧ p.1 ≤ 31 := fun p hp => hl p (List.mem_cons_of_mem _ hp)
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih htl, KeyMap.eval_add,
          evalNatKey_norm_sq T hm1.1 hm1.2]
        push_cast; ring
    have hfold2 : ∀ (l1 l2 : List (Int × Int))
        (_ : ∀ p ∈ l1, -31 ≤ p.1 ∧ p.1 ≤ 31) (_ : ∀ p ∈ l2, -31 ≤ p.1 ∧ p.1 ≤ 31)
        (c : Int) (m0 : KeyMap),
        (l1.foldl (fun acc (m1, c1) =>
          l2.foldl (fun acc2 (m2, c2) => acc2.add (canonX4Nat m1 (-m1) m2 (-m2)) (c * c1 * c2)) acc) m0).eval T =
        m0.eval T + (c : ℝ) * (l1.map fun (m1, c1) => (c1 : ℝ) * ‖T.rho m1‖ ^ 2).sum *
          (l2.map fun (m2, c2) => (c2 : ℝ) * ‖T.rho m2‖ ^ 2).sum := by
      intro l1; induction l1 with
      | nil => intro l2 _ _ c m0; simp
      | cons hd tl ih =>
        intro l2 hl1 hl2 c m0; rcases hd with ⟨m1, c1⟩
        have hm1 := hl1 (m1, c1) (List.mem_cons_self ..)
        have htl : ∀ p ∈ tl, -31 ≤ p.1 ∧ p.1 ≤ 31 := fun p hp => hl1 p (List.mem_cons_of_mem _ hp)
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih l2 htl hl2]
        have hinner := foldl_loc_prod_eval T (c * c1) m1 hm1.1 hm1.2 l2 hl2 m0
        have hinner' : (l2.foldl (fun acc2 (m2, c2) => acc2.add (canonX4Nat m1 (-m1) m2 (-m2)) (c * c1 * c2)) m0).eval T =
            m0.eval T + ((c * c1 : Int) : ℝ) * ‖T.rho m1‖ ^ 2 * (l2.map fun (m2, c2) => (c2 : ℝ) * ‖T.rho m2‖ ^ 2).sum := hinner
        rw [hinner']; push_cast; ring
    -- Apply hfold2, hfold1, hfold1, KeyMap.eval_add!
    have hstep3 : (p1.2.foldl (fun acc (m1, c1) =>
        p2.2.foldl (fun acc2 (m2, c2) => acc2.add (canonX4Nat m1 (-m1) m2 (-m2)) (2 * c1 * c2 * (w : Int))) acc)
        (p2.2.foldl (fun acc (m2, c2) => acc.add (canonX4Nat m2 (-m2) 0 0) (2 * p1.1 * c2 * (w : Int)))
          (p1.2.foldl (fun acc (m1, c1) => acc.add (canonX4Nat m1 (-m1) 0 0) (2 * c1 * p2.1 * (w : Int)))
            (mp.add 0 (2 * p1.1 * p2.1 * (w : Int)))))).eval T =
        mp.eval T + 2 * (w : ℝ) *
          ((p1.1 : ℝ) + (p1.2.map fun (m1, c1) => (c1 : ℝ) * ‖T.rho m1‖ ^ 2).sum) *
          ((p2.1 : ℝ) + (p2.2.map fun (m2, c2) => (c2 : ℝ) * ‖T.rho m2‖ ^ 2).sum) := by
      have ha : (fun (acc : KeyMap) (x : Int × Int) =>
          p2.2.foldl (fun (acc2 : KeyMap) (y : Int × Int) => acc2.add (canonX4Nat x.1 (-x.1) y.1 (-y.1)) (2 * x.2 * y.2 * (w : Int))) acc) =
          (fun (acc : KeyMap) (x : Int × Int) =>
          p2.2.foldl (fun (acc2 : KeyMap) (y : Int × Int) => acc2.add (canonX4Nat x.1 (-x.1) y.1 (-y.1)) ((2 * (w : Int)) * x.2 * y.2)) acc) := by
        ext acc ⟨m1, c1⟩; congr 1; ext acc2 ⟨m2, c2⟩; congr 1; ring
      have hb : (fun (acc : KeyMap) (y : Int × Int) => acc.add (canonX4Nat y.1 (-y.1) 0 0) (2 * p1.1 * y.2 * (w : Int))) =
          (fun (acc : KeyMap) (y : Int × Int) => acc.add (canonX4Nat y.1 (-y.1) 0 0) ((2 * p1.1 * (w : Int)) * y.2)) := by
        ext acc ⟨m2, c2⟩; congr 1; ring
      have hc : (fun (acc : KeyMap) (x : Int × Int) => acc.add (canonX4Nat x.1 (-x.1) 0 0) (2 * x.2 * p2.1 * (w : Int))) =
          (fun (acc : KeyMap) (x : Int × Int) => acc.add (canonX4Nat x.1 (-x.1) 0 0) ((2 * p2.1 * (w : Int)) * x.2)) := by
        ext acc ⟨m1, c1⟩; congr 1; ring
      rw [ha, hfold2 _ _ hp1_bnd hp2_bnd, hb, hfold1 _ hp2_bnd, hc, hfold1 _ hp1_bnd, KeyMap.eval_add, evalNatKey_zero]
      push_cast; ring
    dsimp only at h1 h2 ⊢
    change mp.eval T ≤ (p1.2.foldl (fun acc (m1, c1) =>
        p2.2.foldl (fun acc2 (m2, c2) => acc2.add (canonX4Nat m1 (-m1) m2 (-m2)) (2 * c1 * c2 * (w : Int))) acc)
        (p2.2.foldl (fun acc (m2, c2) => acc.add (canonX4Nat m2 (-m2) 0 0) (2 * p1.1 * c2 * (w : Int)))
          (p1.2.foldl (fun acc (m1, c1) => acc.add (canonX4Nat m1 (-m1) 0 0) (2 * c1 * p2.1 * (w : Int)))
            (mp.add 0 (2 * p1.1 * p2.1 * (w : Int)))))).eval T
    rw [hstep3, h1, h2]
    have hval : 0 ≤ 2 * (w : ℝ) * ((ss.D : ℝ) * evalLoc T ss.spec loc1) * ((ss.D : ℝ) * evalLoc T ss.spec loc2) :=
      mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hD_nn (evalLoc_nonneg hV loc1)))
        (mul_nonneg hD_nn (evalLoc_nonneg hV loc2))
    linarith

  | quarticC3 w =>
    unfold addFarBlock
    simp only [forceInt_eq, KeyMap.eval_add]
    rw [evalNatKey_zero,
        evalNatKey_norm_sq T (by omega) (by omega),
        evalNatKey_norm_sq T (by omega) (by omega)]
    have h4 : ∀ a b : Int, -31 ≤ a → a ≤ 31 → -31 ≤ b → b ≤ 31 →
        evalNatKey T (canonX4Nat a (-a) b (-b)) = ‖T.rho a‖ ^ 2 * ‖T.rho b‖ ^ 2 := fun a b ha1 ha2 hb1 hb2 => by
      rw [evalNatKey_canonX4 T ha1 ha2 (by omega) (by omega) hb1 hb2 (by omega) (by omega)]
      have : prodRho T [a, -a, b, -b] = ((‖T.rho a‖ ^ 2 * ‖T.rho b‖ ^ 2 : ℝ) : ℂ) := by
        simp only [prodRho, rho_neg, mul_one]
        calc T.rho a * (starRingEnd ℂ (T.rho a) * (T.rho b * starRingEnd ℂ (T.rho b)))
            = (T.rho a * starRingEnd ℂ (T.rho a)) * (T.rho b * starRingEnd ℂ (T.rho b)) := by ring
          _ = ((‖T.rho a‖ ^ 2 : ℝ) : ℂ) * ((‖T.rho b‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.mul_conj', Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_pow]
          _ = _ := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [h4 1 1 (by omega) (by omega) (by omega) (by omega),
        h4 1 2 (by omega) (by omega) (by omega) (by omega),
        h4 2 2 (by omega) (by omega) (by omega) (by omega)]
    have hq := OrderBounds.quartic_C3_sq hV.hu_gt_half T hV.hLS hV.hD4_pos hV.hr2_hi
    have hval : 0 ≤ 2 * (w : ℝ) * (ss.D : ℝ) ^ 2 *
        ((16 * (1 - qVal ss.spec.uNum ss.spec.uDen) ^ 2 - 1) +
         (4 - 8 * (1 - qVal ss.spec.h2Num ss.spec.h2Den)) * ‖T.rho 1‖ ^ 2 - 2 * ‖T.rho 2‖ ^ 2 -
         4 * (‖T.rho 1‖ ^ 2) ^ 2 + 4 * ‖T.rho 1‖ ^ 2 * ‖T.rho 2‖ ^ 2 - (‖T.rho 2‖ ^ 2) ^ 2) :=
      mul_nonneg (mul_nonneg (by positivity) hD2_nn) hq
    have hEq : mp.eval T +
        ((2 * (ss.D : Int) * ss.B0S * (w : Int) : Int) : ℝ) * 1 +
        ((2 * (ss.D : Int) * ss.c3_1S * (w : Int) : Int) : ℝ) * ‖T.rho 1‖ ^ 2 +
        ((-4 * ((ss.D : Int) * (ss.D : Int)) * (w : Int) : Int) : ℝ) * ‖T.rho 2‖ ^ 2 +
        ((-8 * ((ss.D : Int) * (ss.D : Int)) * (w : Int) : Int) : ℝ) * (‖T.rho 1‖ ^ 2 * ‖T.rho 1‖ ^ 2) +
        ((8 * ((ss.D : Int) * (ss.D : Int)) * (w : Int) : Int) : ℝ) * (‖T.rho 1‖ ^ 2 * ‖T.rho 2‖ ^ 2) +
        ((-2 * ((ss.D : Int) * (ss.D : Int)) * (w : Int) : Int) : ℝ) * (‖T.rho 2‖ ^ 2 * ‖T.rho 2‖ ^ 2) =
        mp.eval T + 2 * (w : ℝ) * (ss.D : ℝ) ^ 2 *
          ((16 * (1 - qVal ss.spec.uNum ss.spec.uDen) ^ 2 - 1) +
           (4 - 8 * (1 - qVal ss.spec.h2Num ss.spec.h2Den)) * ‖T.rho 1‖ ^ 2 - 2 * ‖T.rho 2‖ ^ 2 -
           4 * (‖T.rho 1‖ ^ 2) ^ 2 + 4 * ‖T.rho 1‖ ^ 2 * ‖T.rho 2‖ ^ 2 - (‖T.rho 2‖ ^ 2) ^ 2) := by
      push_cast; rw [hSS.hB0, hSS.hc3]; ring
    linarith

  | eqBal c r s =>
    unfold validFarBlock at hvalid
    simp only [Bool.and_eq_true, inBnd_iff] at hvalid
    unfold addFarBlock
    simp only [forceInt_eq, KeyMap.eval_add]
    rw [evalNatKey_canonN2 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        evalNatKey_canonN2 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    have heq := sub_eq_zero.mp (equilibrium_moment_zero T hV.hLS.heq (-r - s) r s)
    rw [heq]; push_cast; linarith

/-- Master per-block soundness theorem: EVERY valid `FarBlock` adds a NONNEGATIVE real amount to `mp.eval T`! -/
theorem addFarBlock_nonneg {m : ℕ} {ss : ScaledSpec} {T : Macrostate m}
    (hSS : ValidScaledSpec ss) (hV : ValidFarState ss.spec T)
    (blk : FarBlock) (hvalid : validFarBlock blk = true) (mp : KeyMap) :
    mp.eval T ≤ (addFarBlock ss blk mp).eval T := by
  cases blk with
  | massGram _ _ | edgeSymGram _ _ _ | compSymGram _ _ _ | phaseGram _ _ =>
    exact addFarBlock_nonneg_grams1 hV _ hvalid mp trivial
  | degGram _ _ | diagGram _ _ | hessGram _ _ =>
    exact addFarBlock_nonneg_grams2 hSS hV _ hvalid mp trivial
  | _ =>
    exact addFarBlock_nonneg_rest hSS hV _ hvalid mp trivial

/-- Master Farkas soundness theorem for a Far-Region leaf:
if `checkFarCert ss blocks = true`, then NO valid linearly stable macrostate `T` exists in `ss.spec`! -/
theorem far_leaf_sound {m : ℕ} {ss : ScaledSpec} {T : Macrostate m}
    (hSS : ValidScaledSpec ss) (hV : ValidFarState ss.spec T)
    (blocks : List FarBlock) (hcheck : checkFarCert ss blocks = true) :
    False := by
  unfold checkFarCert at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨hall, hlt_int⟩
  have hfold_nn : ∀ (bs : List FarBlock) (hbs : bs.all validFarBlock = true) (mp : KeyMap),
      mp.eval T ≤ (bs.foldl (fun acc blk => addFarBlock ss blk acc) mp).eval T := by
    intro bs
    induction bs with
    | nil => intro _ mp; exact le_refl _
    | cons b tl ih =>
      intro hbs mp
      simp only [List.all_cons, Bool.and_eq_true] at hbs
      simp only [List.foldl_cons]
      exact le_trans (addFarBlock_nonneg hSS hV b hbs.1 mp) (ih hbs.2 _)
  let finalMap := blocks.foldl (fun acc blk => addFarBlock ss blk acc) .empty
  have h0_le : (0 : ℝ) ≤ finalMap.eval T := by
    simpa [KeyMap.eval] using hfold_nn blocks hall .empty
  have hle_score : finalMap.eval T ≤ (finalMap.farkasScore : ℝ) := finalMap.eval_le_farkasScore T
  have hlt_real : (finalMap.farkasScore : ℝ) < 0 := by exact_mod_cast hlt_int
  linarith

private lemma allZeroAssoc_eval {m : ℕ} (T : Macrostate m) :
    ∀ xs : List (Nat × Int), allZeroAssoc xs = true → evalAssoc T xs = 0
  | [], _ => rfl
  | (k, v) :: rest, h => by
    unfold allZeroAssoc at h
    cases v with
    | ofNat n =>
      cases n with
      | zero =>
        simp only [evalAssoc, Int.ofNat_eq_natCast, Nat.cast_zero, Int.cast_zero, zero_mul, zero_add]
        exact allZeroAssoc_eval T rest h
      | succ n => cases h
    | negSucc n => cases h

private lemma allZeroMap_eval {m : ℕ} (T : Macrostate m) :
    ∀ mp : KeyMap, allZeroMap mp = true → mp.eval T = 0
  | .empty, _ => rfl
  | .leaf xs, h => allZeroAssoc_eval T xs h
  | .br8 c0 c1 c2 c3 c4 c5 c6 c7, h => by
    unfold allZeroMap at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    simp only [KeyMap.eval,
      allZeroMap_eval T c0 h0, allZeroMap_eval T c1 h1, allZeroMap_eval T c2 h2, allZeroMap_eval T c3 h3,
      allZeroMap_eval T c4 h4, allZeroMap_eval T c5 h5, allZeroMap_eval T c6 h6, allZeroMap_eval T c7 h7,
      add_zero]

private lemma foldl_add_assoc_eval {m : ℕ} (T : Macrostate m) :
    ∀ (xs : List (Nat × Int)) (mp : KeyMap),
      (xs.foldl (fun acc (k, v) => acc.add k v) mp).eval T = mp.eval T + evalAssoc T xs
  | [], mp => by simp [evalAssoc]
  | (k, v) :: rest, mp => by
    simp only [List.foldl_cons, evalAssoc, foldl_add_assoc_eval T rest, KeyMap.eval_add]
    ring

private lemma foldl_add_neg_assoc_eval {m : ℕ} (T : Macrostate m) :
    ∀ (xs : List (Nat × Int)) (mp : KeyMap),
      (xs.foldl (fun acc (k, v) => acc.add k (-v)) mp).eval T = mp.eval T - evalAssoc T xs
  | [], mp => by simp [evalAssoc]
  | (k, v) :: rest, mp => by
    simp only [List.foldl_cons, evalAssoc, foldl_add_neg_assoc_eval T rest, KeyMap.eval_add, Int.cast_neg]
    ring

private lemma checkPartLoop_sound {m : ℕ} {ss : ScaledSpec} {T : Macrostate m}
    (hSS : ValidScaledSpec ss) (hV : ValidFarState ss.spec T) :
    ∀ (blks : List FarBlock) (mp : KeyMap),
      checkPartLoop ss blks mp = true → mp.eval T ≤ 0
  | [], mp, h => by
    unfold checkPartLoop at h
    rw [allZeroMap_eval T mp h]
  | blk :: rest, mp, h => by
    unfold checkPartLoop at h
    cases hv : validFarBlock blk
    · rw [hv] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    · rw [hv] at h; simp only [↓reduceIte] at h
      exact le_trans (addFarBlock_nonneg hSS hV blk hv mp) (checkPartLoop_sound hSS hV rest _ h)

/-- Soundness of a single verified slice: `0 ≤ evalAssoc T expected`. -/
lemma checkFarPart_sound {m : ℕ} {ss : ScaledSpec} {T : Macrostate m}
    (hSS : ValidScaledSpec ss) (hV : ValidFarState ss.spec T)
    {blks : List FarBlock} {expected : List (Nat × Int)}
    (hpart : checkFarPart ss blks expected = true) :
    0 ≤ evalAssoc T expected := by
  unfold checkFarPart at hpart
  have hle := checkPartLoop_sound hSS hV blks _ hpart
  rw [foldl_add_neg_assoc_eval T expected .empty, KeyMap.eval] at hle
  linarith

/-- Partitioned master Farkas soundness theorem for a large Far-Region leaf:
if each slice-sum list `xs ∈ exps` satisfies `0 ≤ evalAssoc T xs` (each proved via `checkFarPart_sound`),
and the merged slice sums satisfy `checkFarMerge exps = true`,
then NO valid linearly stable macrostate `T` exists in `ss.spec`! -/
theorem far_leaf_sound_parts {m : ℕ} {ss : ScaledSpec} {T : Macrostate m}
    (_hSS : ValidScaledSpec ss) (_hV : ValidFarState ss.spec T)
    (exps : List (List (Nat × Int)))
    (hparts : ∀ xs ∈ exps, 0 ≤ evalAssoc T xs)
    (hmerge : checkFarMerge exps = true) :
    False := by
  have hmerge_eval : ∀ (ps : List (List (Nat × Int))) (mp : KeyMap),
      (∀ xs ∈ ps, 0 ≤ evalAssoc T xs) →
      mp.eval T ≤ (ps.foldl (fun (m : KeyMap) xs => xs.foldl (fun (m2 : KeyMap) (k, v) => m2.add k v) m) mp).eval T := by
    intro ps
    induction ps with
    | nil => intro mp _; exact le_refl _
    | cons xs rest ih =>
      intro mp hnn
      simp only [List.foldl_cons]
      have hxs : 0 ≤ evalAssoc T xs := hnn xs (List.mem_cons_self ..)
      have hrest : ∀ ys ∈ rest, 0 ≤ evalAssoc T ys := fun ys hy => hnn ys (List.mem_cons_of_mem _ hy)
      have h1 : mp.eval T ≤ (xs.foldl (fun (m2 : KeyMap) (k, v) => m2.add k v) mp).eval T := by
        rw [foldl_add_assoc_eval T xs mp]; linarith
      exact le_trans h1 (ih _ hrest)
  unfold checkFarMerge at hmerge
  simp only [decide_eq_true_eq] at hmerge
  let finalMap : KeyMap := exps.foldl (fun (m : KeyMap) xs => xs.foldl (fun (m2 : KeyMap) (k, v) => m2.add k v) m) KeyMap.empty
  have h0_le : (0 : ℝ) ≤ finalMap.eval T := by
    simpa [KeyMap.eval] using hmerge_eval exps KeyMap.empty hparts
  have hle_score : finalMap.eval T ≤ (finalMap.farkasScore : ℝ) := finalMap.eval_le_farkasScore T
  have hlt_real : (finalMap.farkasScore : ℝ) < 0 := by exact_mod_cast hmerge
  linarith

end KuramotoSync.FarRelaxation

