import KuramotoSync.TrigBounds
import Mathlib.Tactic

/-!
# Near-Region Exact Rational & Fixed-Point Checkers with Inductive Binary-Tree Soundness

Purely computable verifiers for:
1. All base Near-Region scalar inequalities (`checkNearScalars`),
2. Per-case Pythagorean Rhombus scalar & absorption inequalities (`checkCaseScalars`),
3. Main-cluster 3D monotone binary-tree cover (`MainTree`, `checkMainTree`, `checkMainTree_sound`),
4. Stray-cluster 2D binary-tree cover (`StrayTree`, `checkStrayTree`, `checkStrayTree_sound`).

To guarantee fast, zero-GCD kernel verification (`decide +kernel`) across all 29,102 leaves,
`checkMainTree` and `checkStrayTree` convert the root rational parameters once into outward-rounded
fixed-point `Int` intervals at scale `10^12` and execute all leaf checks in pure GMP `Int`
arithmetic. All functions are total and structurally terminating.
-/

namespace KuramotoSync.NearChecker

/-! ### 1. Exact Rational Trig Polynomials & `Nat.sqrt` Enclosures -/

def s7Q (z : Rat) : Rat := z - z ^ 3 / 6 + z ^ 5 / 120 - z ^ 7 / 5040
def s5UpQ (z : Rat) : Rat := z - z ^ 3 / 6 + z ^ 5 / 120
def c6LoQ (z : Rat) : Rat := 1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720

lemma s7Q_cast (z : Rat) : (s7Q z : ℝ) = TrigBounds.s7 (z : ℝ) := by
  unfold s7Q TrigBounds.s7; push_cast; ring

lemma s5UpQ_cast (z : Rat) : (s5UpQ z : ℝ) = TrigBounds.s5Up (z : ℝ) := by
  unfold s5UpQ TrigBounds.s5Up; push_cast; ring

lemma c6LoQ_cast (z : Rat) : (c6LoQ z : ℝ) = TrigBounds.c6Lo (z : ℝ) := by
  unfold c6LoQ TrigBounds.c6Lo; push_cast; ring

/-- Exact floor rational square root at scale `10^6` using `Nat.sqrt`. -/
def ratSqrtFloor (x : Rat) : Rat :=
  if x ≤ 0 then 0
  else
    let scale : Nat := 1000000
    let p : Nat := x.num.toNat
    let q : Nat := x.den
    let n : Nat := Nat.sqrt ((p * scale * scale) / q)
    (n : Rat) / (scale : Rat)

/-- Exact ceiling rational square root at scale `10^6` using `Nat.sqrt`. -/
def ratSqrtCeil (x : Rat) : Rat :=
  if x ≤ 0 then 0
  else
    let r := ratSqrtFloor x
    if r * r < x then r + (1 : Rat) / 1000000 else r

/-! ### 2. Near-Region Parameters & Scalar Checks -/

structure NearParams where
  mu : Rat
  Delta : Rat
  h : Rat
  k : Rat
  dSplit : Rat
  Sstar : Rat
  beta : Rat
  Phi : Rat
  alpha : Rat
  Ostar : Rat
  h2Cap : Rat
  m0 : Rat
  m3 : Rat
  M : Rat
  epsOpp : Rat
  etaTorq : Rat
  q : Rat
  deriving Repr

structure CaseParams where
  a : Rat
  b : Rat
  dLo : Rat
  dHi : Rat
  gB : Rat
  tau : Rat
  gam : Rat
  dCoeff : Rat
  Meven : Rat
  Modd : Rat
  SadjC : Rat
  Rw : Rat
  Cmin : Rat
  rTop0 : Rat
  rTop1 : Rat
  deriving Repr

def rt2UpQ : Rat := 14143 / 10000
def pi4UpQ : Rat := 3927 / 5000

def checkNearScalars (np : NearParams) : Bool :=
  let a0 := 1 - np.mu
  let A0 := 2 - 12 * a0 * a0
  let B0 := 16 * a0 * a0 - 1
  let s2h := s7Q (2 * np.h)
  let Th := np.h + np.alpha
  let Mcoarse := (1 : Rat) / 4 + a0 / 2 + np.h2Cap / 4 + np.alpha + np.beta
  let dKcoarse := np.Phi / 2 + 2 * np.h * np.Ostar + np.beta
  let Rcoarse := np.mu * (1 - np.beta) - Mcoarse - 16 * dKcoarse - 4 * np.Ostar - np.beta
  let stepBoot := fun (mr : Rat) =>
    let Mr := 1 - np.mu + np.Ostar / mr
    let er := (2 * np.beta + (1 + 2 * np.h) * np.Ostar + np.Phi / 2) / mr
    max mr ((np.mu - er - Mr) / 2)
  let m1 := stepBoot np.m0
  let m2 := stepBoot m1
  let m3b := stepBoot m2
  let m4b := stepBoot m3b
  let dK := np.Phi / 2 + 2 * np.h * np.Ostar + np.M * np.beta
  (1 / 2 : Rat) < np.mu && np.mu < 1 &&
  0 < np.Delta && np.Delta < 1 &&
  0 < np.h && 2 * np.h < pi4UpQ &&
  0 < np.k &&
  0 < np.Sstar && 2 * np.Sstar < 1 && (1 - 2 * np.Sstar) ^ 2 ≤ 1 - np.Delta &&
  0 < s2h &&
  0 ≤ np.beta && np.beta < 1 && np.Sstar ≤ np.beta * s2h * s2h &&
  0 ≤ np.Phi && np.h * np.h * np.Sstar ≤ np.Phi * s2h * s2h &&
  0 ≤ np.alpha && np.Phi ≤ np.alpha * np.alpha * (1 - np.beta) &&
  2 * np.alpha < np.h && 2 * Th * Th < 1 &&
  0 < 1 - 2 * np.h * np.h &&
  ((1 + (2 : Rat) / 3 * np.h) * np.Phi + (np.h + (1 : Rat) / 2) * np.beta) ≤ np.Ostar * (1 - 2 * np.h * np.h) &&
  0 ≤ np.Ostar &&
  0 < A0 && 0 < B0 && 0 < np.h2Cap && B0 ≤ A0 * np.h2Cap * np.h2Cap &&
  0 < Rcoarse && 0 < np.m0 && np.m0 < (1 : Rat) / 2 &&
  4 * np.m0 * (1 - np.m0) ≤ Rcoarse &&
  0 < np.m3 && np.m3 ≤ m4b &&
  1 - np.mu + np.Ostar / np.m3 ≤ np.M &&
  2 * dK + np.Ostar + np.M * np.beta ≤ np.epsOpp &&
  rt2UpQ * (np.alpha + np.beta) ≤ np.etaTorq &&
  np.q ≤ np.mu - np.beta - np.etaTorq &&
  2 * np.M < np.q &&
  0 < np.mu - 2 * np.M + np.m3 &&
  0 < 1 - 3 * np.M &&
  2 * np.M - np.m3 - np.mu ≤ 0

def caseEll0 (np : NearParams) (cp : CaseParams) : Rat := -(1 + np.k * np.k / (2 * cp.b * cp.b)) / cp.a
def caseEll1 (np : NearParams) (cp : CaseParams) : Rat := -(1 + np.k * np.k / (2 * cp.a * cp.a)) / cp.b

def caseRrem (np : NearParams) (cp : CaseParams) : Rat :=
  let Th := np.h + np.alpha
  let D := 2 * Th
  let ell0 := caseEll0 np cp
  let ell1 := caseEll1 np cp
  let ellMax := max (-ell0) (-ell1)
  let Ac := (np.k / cp.a * ell0 + np.k / cp.b * ell1) / 2
  let Bc := (np.k / cp.a * ell0 - np.k / cp.b * ell1) / 2
  (2 * np.M * ellMax * ellMax + (2 : Rat) / 3 * np.k - Ac + 16 * np.M * |Bc|) * Th * Th +
    (2 * np.k - 3 * Ac) * np.Phi + np.M * ellMax * ellMax * (D ^ 3) +
    D * ((56 : Rat) / 45 * Th * Th + (16 : Rat) / 15 * np.Phi)

def caseKval (np : NearParams) (cp : CaseParams) : Rat :=
  let Th := np.h + np.alpha
  let ellMax := max (-(caseEll0 np cp)) (-(caseEll1 np cp))
  let pMax := max cp.a cp.b
  let kMax := max (np.k / cp.a) (np.k / cp.b)
  let fpMax := kMax + 2 * ellMax * Th
  let d1 := 4 * pMax * fpMax
  let d2 := 2 * fpMax * fpMax + 8 * pMax * ellMax
  4 * pMax * pMax + 4 + 10 * Th + 2 * d1 + d2

def checkCaseScalars (np : NearParams) (cp : CaseParams) : Bool :=
  let a2 := cp.a * cp.a
  let b2 := cp.b * cp.b
  let ell0 := caseEll0 np cp
  let ell1 := caseEll1 np cp
  let Th := np.h + np.alpha
  let D := 2 * Th
  let Ac := (np.k / cp.a * ell0 + np.k / cp.b * ell1) / 2
  let Rrem := caseRrem np cp
  let cB := cp.gB - Rrem
  let Aeven := 2 * (np.k * np.k / b2 + 2) + 4 * np.k
  let Aodd  := 2 * (np.k * np.k / a2 + 2) + 4 * np.k
  let Lval  := -cp.gB - 4 * np.k * (np.M - 1 + np.beta)
  let pMax  := max cp.a cp.b
  let Kval  := caseKval np cp
  let BV := cB - Kval * np.beta
  let EJ := 2 * cp.gam - 16 * pMax * pMax * (rt2UpQ + 1) * np.beta / (cp.Cmin * cp.Cmin)
  let Bp := BV - 16 * cp.dCoeff
  let Ep := EJ - 16 * cp.dCoeff / (cp.Cmin * cp.Cmin)
  let ModdT0 := min np.M (cp.Modd + np.etaTorq)
  let MevenT1 := min np.M (cp.Meven + np.etaTorq)
  0 < cp.a && 0 < cp.b && a2 + b2 == 2 &&
  ell0 < 0 && ell1 < 0 && Ac < 0 &&
  ell0 * ell0 * Th * Th ≤ 2 && ell1 * ell1 * Th * Th ≤ 2 &&
  0 < cp.tau && 0 < cp.gam && 0 < cp.dCoeff && 0 < cp.Cmin && 0 < cp.Rw &&
  0 < cB &&
  0 < Lval - Aeven * cp.Meven && 0 < Lval - Aodd * cp.Modd &&
  0 < Lval - Aeven * np.m3 && 0 < Lval - Aodd * np.m3 &&
  ((np.M - np.m3 + cp.tau) / cp.tau) * ((Lval - Aeven * np.m3) / (Lval - Aodd * cp.Modd)) ≤ cp.Rw * cp.Rw &&
  ((np.M - np.m3 + cp.tau) / cp.tau) * ((Lval - Aodd * np.m3) / (Lval - Aeven * cp.Meven)) ≤ cp.Rw * cp.Rw &&
  0 < 4 * a2 + 2 * cp.a * ell0 * D * D &&
  0 < 4 * b2 + 2 * cp.b * ell1 * D * D &&
  0 < 1 - D * D / 2 &&
  0 ≤ 4 * a2 - (2 * a2 - 2 * cp.a * ell0) * D * D - np.k * (1 + cp.Rw) * D * D &&
  0 ≤ 4 * b2 - (2 * b2 - 2 * cp.b * ell1) * D * D - np.k * (1 + cp.Rw) * D * D &&
  cp.Meven * cp.Meven + ModdT0 * ModdT0 ≤ cp.rTop0 * cp.rTop0 &&
  cp.Modd * cp.Modd + MevenT1 * MevenT1 ≤ cp.rTop1 * cp.rTop1 &&
  0 < cp.rTop0 && 0 < cp.rTop1 &&
  cp.Meven ≤ np.M && cp.Modd ≤ np.M &&
  0 < Bp && 0 < Ep && np.Sstar ≤ 4 * Bp * Ep

/-! ### 2b. Fast Exact Fixed-Point `Int` Interval Arithmetic (Scale `S = 10^12`) -/

def fpScaleNat : Nat := 1000000000000
def fpScale : Int := 1000000000000

noncomputable def fpReal (a : Int) : ℝ := (a : ℝ) / (fpScale : ℝ)

lemma fpScale_pos_int : (0 : Int) < fpScale := by decide
lemma fpScale_pos : (0 : ℝ) < (fpScale : ℝ) := by norm_num [fpScale]

lemma mul_ediv_le_int (a d : Int) (hd : 0 < d) : (a / d) * d ≤ a := by
  have h1 := Int.mul_ediv_add_emod a d
  have h2 := Int.emod_nonneg a (ne_of_gt hd)
  nlinarith

lemma le_mul_ediv_ceil_int (a d : Int) (hd : 0 < d) : a ≤ ((a + d - 1) / d) * d := by
  have h1 := Int.mul_ediv_add_emod (a + d - 1) d
  have h2 := Int.emod_lt_of_pos (a + d - 1) hd
  nlinarith

def ratToLo (q : Rat) : Int := (q.num * fpScale) / (q.den : Int)
def ratToHi (q : Rat) : Int := (q.num * fpScale + (q.den : Int) - 1) / (q.den : Int)

def fpMulLo (a b : Int) : Int := (a * b) / fpScale
def fpMulHi (a b : Int) : Int := (a * b + fpScale - 1) / fpScale
def fpDivLo (a b : Int) : Int := (a * fpScale) / b
def fpDivHi (a b : Int) : Int := (a * fpScale + b - 1) / b

def fpSqrtLo (a : Int) : Int :=
  if a ≤ 0 then 0 else Int.ofNat (Nat.sqrt (a.toNat * fpScaleNat))

def fpSqrtHi (a : Int) : Int :=
  if a ≤ 0 then 0
  else
    let r := Nat.sqrt (a.toNat * fpScaleNat)
    Int.ofNat (if r * r < a.toNat * fpScaleNat then r + 1 else r)

lemma fpReal_zero : fpReal 0 = 0 := by simp [fpReal]
lemma fpReal_scale : fpReal fpScale = 1 := by
  unfold fpReal; exact div_self (ne_of_gt fpScale_pos)
lemma fpReal_add (a b : Int) : fpReal (a + b) = fpReal a + fpReal b := by
  unfold fpReal; push_cast; ring
lemma fpReal_sub (a b : Int) : fpReal (a - b) = fpReal a - fpReal b := by
  unfold fpReal; push_cast; ring
lemma fpReal_two_mul (a : Int) : fpReal (2 * a) = 2 * fpReal a := by
  unfold fpReal; push_cast; ring
lemma fpReal_four_mul (a : Int) : fpReal (4 * a) = 4 * fpReal a := by
  unfold fpReal; push_cast; ring
lemma fpReal_le {a b : Int} (h : a ≤ b) : fpReal a ≤ fpReal b :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) (le_of_lt fpScale_pos)
lemma fpReal_lt {a b : Int} (h : a < b) : fpReal a < fpReal b :=
  div_lt_div_of_pos_right (Int.cast_lt.mpr h) fpScale_pos
lemma fpReal_pos {a : Int} (h : 0 < a) : 0 < fpReal a := by
  rw [← fpReal_zero]; exact fpReal_lt h
lemma fpReal_nonneg {a : Int} (h : 0 ≤ a) : 0 ≤ fpReal a := by
  rw [← fpReal_zero]; exact fpReal_le h
lemma fpReal_max (a b : Int) : fpReal (max a b) = max (fpReal a) (fpReal b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (fpReal_le h)]
  · rw [max_eq_left h, max_eq_left (fpReal_le h)]
lemma fpReal_min (a b : Int) : fpReal (min a b) = min (fpReal a) (fpReal b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (fpReal_le h)]
  · rw [min_eq_right h, min_eq_right (fpReal_le h)]

lemma ratToLo_le (q : Rat) : fpReal (ratToLo q) ≤ (q : ℝ) := by
  have hd_int : (0 : Int) < (q.den : Int) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero q.den_nz)
  have hd_r : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero q.den_nz)
  have hmul : ((ratToLo q : Int) : ℝ) * (q.den : ℝ) ≤ (q.num : ℝ) * (fpScale : ℝ) := by
    have h := mul_ediv_le_int (q.num * fpScale) (q.den : Int) hd_int
    have hr : (((ratToLo q * (q.den : Int) : Int)) : ℝ) ≤ ((q.num * fpScale : Int) : ℝ) := Int.cast_le.mpr h
    simpa [Int.cast_mul, Int.cast_natCast] using hr
  rw [fpReal, Rat.cast_def, div_le_div_iff₀ fpScale_pos hd_r]
  exact hmul

lemma le_ratToHi (q : Rat) : (q : ℝ) ≤ fpReal (ratToHi q) := by
  have hd_int : (0 : Int) < (q.den : Int) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero q.den_nz)
  have hd_r : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero q.den_nz)
  have hmul : (q.num : ℝ) * (fpScale : ℝ) ≤ ((ratToHi q : Int) : ℝ) * (q.den : ℝ) := by
    have h := le_mul_ediv_ceil_int (q.num * fpScale) (q.den : Int) hd_int
    have hr : ((q.num * fpScale : Int) : ℝ) ≤ (((ratToHi q * (q.den : Int) : Int)) : ℝ) := Int.cast_le.mpr h
    simpa [Int.cast_mul, Int.cast_natCast] using hr
  rw [fpReal, Rat.cast_def, div_le_div_iff₀ hd_r fpScale_pos]
  exact hmul

lemma fpMulLo_le (a b : Int) : fpReal (fpMulLo a b) ≤ fpReal a * fpReal b := by
  have h := mul_ediv_le_int (a * b) fpScale fpScale_pos_int
  have hr : ((fpMulLo a b : Int) : ℝ) * (fpScale : ℝ) ≤ (a : ℝ) * (b : ℝ) := by
    have h1 : (((fpMulLo a b * fpScale : Int)) : ℝ) ≤ ((a * b : Int) : ℝ) := Int.cast_le.mpr h
    simpa [Int.cast_mul] using h1
  unfold fpReal
  rw [div_mul_div_comm, div_le_div_iff₀ fpScale_pos (mul_pos fpScale_pos fpScale_pos)]
  have := mul_le_mul_of_nonneg_right hr (le_of_lt fpScale_pos)
  linarith

lemma le_fpMulHi (a b : Int) : fpReal a * fpReal b ≤ fpReal (fpMulHi a b) := by
  have h := le_mul_ediv_ceil_int (a * b) fpScale fpScale_pos_int
  have hr : (a : ℝ) * (b : ℝ) ≤ ((fpMulHi a b : Int) : ℝ) * (fpScale : ℝ) := by
    have h1 : ((a * b : Int) : ℝ) ≤ (((fpMulHi a b * fpScale : Int)) : ℝ) := Int.cast_le.mpr h
    simpa [Int.cast_mul] using h1
  unfold fpReal
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos fpScale_pos fpScale_pos) fpScale_pos]
  have := mul_le_mul_of_nonneg_right hr (le_of_lt fpScale_pos)
  linarith

lemma fpDivLo_le (a b : Int) (hb : 0 < b) : fpReal (fpDivLo a b) ≤ fpReal a / fpReal b := by
  have hb_r : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  have h := mul_ediv_le_int (a * fpScale) b hb
  have hr : ((fpDivLo a b : Int) : ℝ) * (b : ℝ) ≤ (a : ℝ) * (fpScale : ℝ) := by
    have h1 : (((fpDivLo a b * b : Int)) : ℝ) ≤ ((a * fpScale : Int) : ℝ) := Int.cast_le.mpr h
    simpa [Int.cast_mul] using h1
  have hdiv : fpReal a / fpReal b = (a : ℝ) / (b : ℝ) := by
    unfold fpReal; have hne : (fpScale : ℝ) ≠ 0 := ne_of_gt fpScale_pos; field_simp
  rw [hdiv, fpReal, div_le_div_iff₀ fpScale_pos hb_r]
  exact hr

lemma le_fpDivHi (a b : Int) (hb : 0 < b) : fpReal a / fpReal b ≤ fpReal (fpDivHi a b) := by
  have hb_r : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  have h := le_mul_ediv_ceil_int (a * fpScale) b hb
  have hr : (a : ℝ) * (fpScale : ℝ) ≤ ((fpDivHi a b : Int) : ℝ) * (b : ℝ) := by
    have h1 : ((a * fpScale : Int) : ℝ) ≤ (((fpDivHi a b * b : Int)) : ℝ) := Int.cast_le.mpr h
    simpa [Int.cast_mul] using h1
  have hdiv : fpReal a / fpReal b = (a : ℝ) / (b : ℝ) := by
    unfold fpReal; have hne : (fpScale : ℝ) ≠ 0 := ne_of_gt fpScale_pos; field_simp
  rw [hdiv, fpReal, div_le_div_iff₀ hb_r fpScale_pos]
  exact hr

lemma fpDivConstLo_le (a : Int) (d : Int) (hd : 0 < d) :
    fpReal (a / d) ≤ fpReal a / (d : ℝ) := by
  have hd_r : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
  have h := mul_ediv_le_int a d hd
  have hr : ((a / d : Int) : ℝ) * (d : ℝ) ≤ (a : ℝ) := by
    have h1 : ((((a / d) * d : Int)) : ℝ) ≤ (a : ℝ) := Int.cast_le.mpr h
    simpa [Int.cast_mul] using h1
  unfold fpReal
  rw [div_div, div_le_div_iff₀ fpScale_pos (mul_pos fpScale_pos hd_r)]
  have := mul_le_mul_of_nonneg_right hr (le_of_lt fpScale_pos)
  linarith

lemma le_fpDivConstHi (a : Int) (d : Int) (hd : 0 < d) :
    fpReal a / (d : ℝ) ≤ fpReal ((a + d - 1) / d) := by
  have hd_r : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
  have h := le_mul_ediv_ceil_int a d hd
  have hr : (a : ℝ) ≤ (((a + d - 1) / d : Int) : ℝ) * (d : ℝ) := by
    have h1 : (a : ℝ) ≤ ((((a + d - 1) / d * d : Int)) : ℝ) := Int.cast_le.mpr h
    simpa [Int.cast_mul] using h1
  unfold fpReal
  rw [div_div, div_le_div_iff₀ (mul_pos fpScale_pos hd_r) fpScale_pos]
  have := mul_le_mul_of_nonneg_right hr (le_of_lt fpScale_pos)
  linarith

lemma fpSqrtLo_spec {a : Int} (ha : 0 ≤ a) :
    0 ≤ fpReal (fpSqrtLo a) ∧ fpReal (fpSqrtLo a) ^ 2 ≤ fpReal a := by
  unfold fpSqrtLo
  by_cases hle : a ≤ 0
  · have ha0 : a = 0 := le_antisymm hle ha
    subst ha0; simp [fpReal]
  · simp only [hle, ↓reduceIte]
    set r : Nat := Nat.sqrt (a.toNat * fpScaleNat)
    have hnn : 0 ≤ fpReal (Int.ofNat r) :=
      div_nonneg (by simp [Int.ofNat_eq_natCast]) (le_of_lt fpScale_pos)
    refine ⟨hnn, ?_⟩
    have hsq : r * r ≤ a.toNat * fpScaleNat := Nat.sqrt_le _
    have ha_eq : (a.toNat : Int) = a := Int.toNat_of_nonneg ha
    have hsq_r : (r : ℝ) * (r : ℝ) ≤ (a : ℝ) * (fpScale : ℝ) := by
      have h1 : ((r * r : Nat) : ℝ) ≤ ((a.toNat * fpScaleNat : Nat) : ℝ) := Nat.cast_le.mpr hsq
      have ha_r : (a.toNat : ℝ) = (a : ℝ) := by exact_mod_cast ha_eq
      have hs_r : (fpScaleNat : ℝ) = (fpScale : ℝ) := by norm_num [fpScaleNat, fpScale]
      simp only [Nat.cast_mul, ha_r, hs_r] at h1
      exact h1
    unfold fpReal
    rw [sq, div_mul_div_comm, div_le_div_iff₀ (mul_pos fpScale_pos fpScale_pos) fpScale_pos]
    have hcast : ((Int.ofNat r : Int) : ℝ) = (r : ℝ) := by simp [Int.ofNat_eq_natCast]
    rw [hcast]
    have := mul_le_mul_of_nonneg_right hsq_r (le_of_lt fpScale_pos)
    linarith

lemma fpSqrtHi_spec {a : Int} (ha : 0 ≤ a) :
    0 ≤ fpReal (fpSqrtHi a) ∧ fpReal a ≤ fpReal (fpSqrtHi a) ^ 2 := by
  unfold fpSqrtHi
  by_cases hle : a ≤ 0
  · have ha0 : a = 0 := le_antisymm hle ha
    subst ha0; simp [fpReal]
  · simp only [hle, ↓reduceIte]
    set r : Nat := Nat.sqrt (a.toNat * fpScaleNat)
    have ha_eq : (a.toNat : Int) = a := Int.toNat_of_nonneg ha
    have ha_r : (a.toNat : ℝ) = (a : ℝ) := by exact_mod_cast ha_eq
    have hs_r : (fpScaleNat : ℝ) = (fpScale : ℝ) := by norm_num [fpScaleNat, fpScale]
    by_cases hlt : r * r < a.toNat * fpScaleNat
    · simp only [hlt, ↓reduceIte]
      refine ⟨div_nonneg (by simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; exact Nat.cast_nonneg _) (le_of_lt fpScale_pos), ?_⟩
      have hgt : a.toNat * fpScaleNat < (r + 1) * (r + 1) := Nat.lt_succ_sqrt _
      have hsq_r : (a : ℝ) * (fpScale : ℝ) ≤ ((r + 1 : Nat) : ℝ) * ((r + 1 : Nat) : ℝ) := by
        have h1 : ((a.toNat * fpScaleNat : Nat) : ℝ) ≤ (((r + 1) * (r + 1) : Nat) : ℝ) :=
          Nat.cast_le.mpr (le_of_lt hgt)
        simp only [Nat.cast_mul, ha_r, hs_r] at h1
        exact h1
      unfold fpReal
      rw [sq, div_mul_div_comm, div_le_div_iff₀ fpScale_pos (mul_pos fpScale_pos fpScale_pos)]
      have hcast : ((Int.ofNat (r + 1) : Int) : ℝ) = ((r + 1 : Nat) : ℝ) := by simp [Int.ofNat_eq_natCast]
      rw [hcast]
      have := mul_le_mul_of_nonneg_right hsq_r (le_of_lt fpScale_pos)
      linarith
    · simp only [hlt, ↓reduceIte]
      refine ⟨div_nonneg (by simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; exact Nat.cast_nonneg _) (le_of_lt fpScale_pos), ?_⟩
      have hge : a.toNat * fpScaleNat ≤ r * r := le_of_not_gt hlt
      have hsq_r : (a : ℝ) * (fpScale : ℝ) ≤ (r : ℝ) * (r : ℝ) := by
        have h1 : ((a.toNat * fpScaleNat : Nat) : ℝ) ≤ ((r * r : Nat) : ℝ) := Nat.cast_le.mpr hge
        simp only [Nat.cast_mul, ha_r, hs_r] at h1
        exact h1
      unfold fpReal
      rw [sq, div_mul_div_comm, div_le_div_iff₀ fpScale_pos (mul_pos fpScale_pos fpScale_pos)]
      have hcast : ((Int.ofNat r : Int) : ℝ) = (r : ℝ) := by simp [Int.ofNat_eq_natCast]
      rw [hcast]
      have := mul_le_mul_of_nonneg_right hsq_r (le_of_lt fpScale_pos)
      linarith

def fpSinLo (z : Int) : Int :=
  let z2Lo := fpMulLo z z
  let z2Hi := fpMulHi z z
  let z3Hi := fpMulHi z2Hi z
  let z4Lo := fpMulLo z2Lo z2Lo
  let z5Lo := fpMulLo z4Lo z
  let z6Hi := fpMulHi z2Hi (fpMulHi z2Hi z2Hi)
  let z7Hi := fpMulHi z6Hi z
  z - (z3Hi + 5) / 6 + z5Lo / 120 - (z7Hi + 5039) / 5040

def fpSinHi (z : Int) : Int :=
  let z2Lo := fpMulLo z z
  let z2Hi := fpMulHi z z
  let z3Lo := fpMulLo z2Lo z
  let z4Hi := fpMulHi z2Hi z2Hi
  let z5Hi := fpMulHi z4Hi z
  z - z3Lo / 6 + (z5Hi + 119) / 120

def fpCosLo (z : Int) : Int :=
  let z2Lo := fpMulLo z z
  let z2Hi := fpMulHi z z
  let z4Lo := fpMulLo z2Lo z2Lo
  let z6Hi := fpMulHi z2Hi (fpMulHi z2Hi z2Hi)
  fpScale - (z2Hi + 1) / 2 + z4Lo / 24 - (z6Hi + 719) / 720

lemma fpMulLo_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ fpMulLo a b :=
  Int.ediv_nonneg (mul_nonneg ha hb) (le_of_lt fpScale_pos_int)

lemma fpSinLo_le {z : Int} (hz : 0 ≤ z) :
    fpReal (fpSinLo z) ≤ Real.sin (fpReal z) := by
  have hz_r : 0 ≤ fpReal z := fpReal_nonneg hz
  unfold fpSinLo
  set z2Lo := fpMulLo z z; set z2Hi := fpMulHi z z
  set z3Hi := fpMulHi z2Hi z
  set z4Lo := fpMulLo z2Lo z2Lo; set z5Lo := fpMulLo z4Lo z
  set z6Hi := fpMulHi z2Hi (fpMulHi z2Hi z2Hi); set z7Hi := fpMulHi z6Hi z
  have hz2Lo_nn : 0 ≤ fpReal z2Lo := fpReal_nonneg (fpMulLo_nonneg hz hz)
  have hz2L : fpReal z2Lo ≤ fpReal z ^ 2 := by rw [sq]; exact fpMulLo_le z z
  have hz2U : fpReal z ^ 2 ≤ fpReal z2Hi := by rw [sq]; exact le_fpMulHi z z
  have hz3U : fpReal z ^ 3 ≤ fpReal z3Hi := by
    calc fpReal z ^ 3 = fpReal z ^ 2 * fpReal z := by ring
      _ ≤ fpReal z2Hi * fpReal z := mul_le_mul_of_nonneg_right hz2U hz_r
      _ ≤ fpReal z3Hi := le_fpMulHi z2Hi z
  have hz4L : fpReal z4Lo ≤ fpReal z ^ 4 := by
    calc fpReal z4Lo ≤ fpReal z2Lo * fpReal z2Lo := fpMulLo_le z2Lo z2Lo
      _ ≤ fpReal z ^ 2 * fpReal z ^ 2 := mul_le_mul hz2L hz2L hz2Lo_nn (sq_nonneg _)
      _ = fpReal z ^ 4 := by ring
  have hz5L : fpReal z5Lo ≤ fpReal z ^ 5 := by
    calc fpReal z5Lo ≤ fpReal z4Lo * fpReal z := fpMulLo_le z4Lo z
      _ ≤ fpReal z ^ 4 * fpReal z := mul_le_mul_of_nonneg_right hz4L hz_r
      _ = fpReal z ^ 5 := by ring
  have hz4U : fpReal z ^ 4 ≤ fpReal (fpMulHi z2Hi z2Hi) := by
    calc fpReal z ^ 4 = fpReal z ^ 2 * fpReal z ^ 2 := by ring
      _ ≤ fpReal z2Hi * fpReal z2Hi := mul_le_mul hz2U hz2U (sq_nonneg _) (le_trans (sq_nonneg _) hz2U)
      _ ≤ fpReal (fpMulHi z2Hi z2Hi) := le_fpMulHi z2Hi z2Hi
  have hz6U : fpReal z ^ 6 ≤ fpReal z6Hi := by
    calc fpReal z ^ 6 = fpReal z ^ 2 * fpReal z ^ 4 := by ring
      _ ≤ fpReal z2Hi * fpReal (fpMulHi z2Hi z2Hi) :=
          mul_le_mul hz2U hz4U (pow_nonneg hz_r 4) (le_trans (sq_nonneg _) hz2U)
      _ ≤ fpReal z6Hi := le_fpMulHi z2Hi _
  have hz7U : fpReal z ^ 7 ≤ fpReal z7Hi := by
    calc fpReal z ^ 7 = fpReal z ^ 6 * fpReal z := by ring
      _ ≤ fpReal z6Hi * fpReal z := mul_le_mul_of_nonneg_right hz6U hz_r
      _ ≤ fpReal z7Hi := le_fpMulHi z6Hi z
  have hd3 : fpReal z3Hi / 6 ≤ fpReal ((z3Hi + 5) / 6) := by
    have h := le_fpDivConstHi z3Hi 6 (by decide)
    rw [show z3Hi + 6 - 1 = z3Hi + 5 by ring] at h; simpa using h
  have hd5 : fpReal (z5Lo / 120) ≤ fpReal z5Lo / 120 := by simpa using fpDivConstLo_le z5Lo 120 (by decide)
  have hd7 : fpReal z7Hi / 5040 ≤ fpReal ((z7Hi + 5039) / 5040) := by
    have h := le_fpDivConstHi z7Hi 5040 (by decide)
    rw [show z7Hi + 5040 - 1 = z7Hi + 5039 by ring] at h; simpa using h
  have hs7 := TrigBounds.s7_le_sin hz_r
  unfold TrigBounds.s7 at hs7
  simp only [fpReal_sub, fpReal_add]
  linarith

lemma sin_le_fpSinHi {z : Int} (hz : 0 ≤ z) :
    Real.sin (fpReal z) ≤ fpReal (fpSinHi z) := by
  have hz_r : 0 ≤ fpReal z := fpReal_nonneg hz
  unfold fpSinHi
  set z2Lo := fpMulLo z z; set z2Hi := fpMulHi z z
  set z3Lo := fpMulLo z2Lo z
  set z4Hi := fpMulHi z2Hi z2Hi; set z5Hi := fpMulHi z4Hi z
  have hz2L : fpReal z2Lo ≤ fpReal z ^ 2 := by rw [sq]; exact fpMulLo_le z z
  have hz2U : fpReal z ^ 2 ≤ fpReal z2Hi := by rw [sq]; exact le_fpMulHi z z
  have hz3L : fpReal z3Lo ≤ fpReal z ^ 3 := by
    calc fpReal z3Lo ≤ fpReal z2Lo * fpReal z := fpMulLo_le z2Lo z
      _ ≤ fpReal z ^ 2 * fpReal z := mul_le_mul_of_nonneg_right hz2L hz_r
      _ = fpReal z ^ 3 := by ring
  have hz4U : fpReal z ^ 4 ≤ fpReal z4Hi := by
    calc fpReal z ^ 4 = fpReal z ^ 2 * fpReal z ^ 2 := by ring
      _ ≤ fpReal z2Hi * fpReal z2Hi := mul_le_mul hz2U hz2U (sq_nonneg _) (le_trans (sq_nonneg _) hz2U)
      _ ≤ fpReal z4Hi := le_fpMulHi z2Hi z2Hi
  have hz5U : fpReal z ^ 5 ≤ fpReal z5Hi := by
    calc fpReal z ^ 5 = fpReal z ^ 4 * fpReal z := by ring
      _ ≤ fpReal z4Hi * fpReal z := mul_le_mul_of_nonneg_right hz4U hz_r
      _ ≤ fpReal z5Hi := le_fpMulHi z4Hi z
  have hd3 : fpReal (z3Lo / 6) ≤ fpReal z3Lo / 6 := by simpa using fpDivConstLo_le z3Lo 6 (by decide)
  have hd5 : fpReal z5Hi / 120 ≤ fpReal ((z5Hi + 119) / 120) := by
    have h := le_fpDivConstHi z5Hi 120 (by decide)
    rw [show z5Hi + 120 - 1 = z5Hi + 119 by ring] at h; simpa using h
  have hs5 := TrigBounds.sin_le_s5Up hz_r
  unfold TrigBounds.s5Up at hs5
  simp only [fpReal_sub, fpReal_add]
  linarith

lemma fpCosLo_le {z : Int} (hz : 0 ≤ z) :
    fpReal (fpCosLo z) ≤ Real.cos (fpReal z) := by
  have hz_r : 0 ≤ fpReal z := fpReal_nonneg hz
  unfold fpCosLo
  set z2Lo := fpMulLo z z; set z2Hi := fpMulHi z z
  set z4Lo := fpMulLo z2Lo z2Lo
  set z6Hi := fpMulHi z2Hi (fpMulHi z2Hi z2Hi)
  have hz2Lo_nn : 0 ≤ fpReal z2Lo := fpReal_nonneg (fpMulLo_nonneg hz hz)
  have hz2L : fpReal z2Lo ≤ fpReal z ^ 2 := by rw [sq]; exact fpMulLo_le z z
  have hz2U : fpReal z ^ 2 ≤ fpReal z2Hi := by rw [sq]; exact le_fpMulHi z z
  have hz4L : fpReal z4Lo ≤ fpReal z ^ 4 := by
    calc fpReal z4Lo ≤ fpReal z2Lo * fpReal z2Lo := fpMulLo_le z2Lo z2Lo
      _ ≤ fpReal z ^ 2 * fpReal z ^ 2 := mul_le_mul hz2L hz2L hz2Lo_nn (sq_nonneg _)
      _ = fpReal z ^ 4 := by ring
  have hz4U : fpReal z ^ 4 ≤ fpReal (fpMulHi z2Hi z2Hi) := by
    calc fpReal z ^ 4 = fpReal z ^ 2 * fpReal z ^ 2 := by ring
      _ ≤ fpReal z2Hi * fpReal z2Hi := mul_le_mul hz2U hz2U (sq_nonneg _) (le_trans (sq_nonneg _) hz2U)
      _ ≤ fpReal (fpMulHi z2Hi z2Hi) := le_fpMulHi z2Hi z2Hi
  have hz6U : fpReal z ^ 6 ≤ fpReal z6Hi := by
    calc fpReal z ^ 6 = fpReal z ^ 2 * fpReal z ^ 4 := by ring
      _ ≤ fpReal z2Hi * fpReal (fpMulHi z2Hi z2Hi) :=
          mul_le_mul hz2U hz4U (pow_nonneg hz_r 4) (le_trans (sq_nonneg _) hz2U)
      _ ≤ fpReal z6Hi := le_fpMulHi z2Hi _
  have hd2 : fpReal z2Hi / 2 ≤ fpReal ((z2Hi + 1) / 2) := by
    have h := le_fpDivConstHi z2Hi 2 (by decide)
    rw [show z2Hi + 2 - 1 = z2Hi + 1 by ring] at h; simpa using h
  have hd4 : fpReal (z4Lo / 24) ≤ fpReal z4Lo / 24 := by simpa using fpDivConstLo_le z4Lo 24 (by decide)
  have hd6 : fpReal z6Hi / 720 ≤ fpReal ((z6Hi + 719) / 720) := by
    have h := le_fpDivConstHi z6Hi 720 (by decide)
    rw [show z6Hi + 720 - 1 = z6Hi + 719 by ring] at h; simpa using h
  have hc6 := TrigBounds.c6Lo_le_cos hz_r
  unfold TrigBounds.c6Lo at hc6
  simp only [fpReal_sub, fpReal_add, fpReal_scale]
  linarith

/-! ### 3. Main 3D Binary Tree & Structural Soundness -/

/-- Binary-tree cover of `[m3, M]^3` for the Coupled Young + Opposite-Cut bounds. -/
inductive MainTree : Type
  | leaf (tag : UInt8) -- 0=PASS, 1=E_sum, 2=E_case, 3..6=E_opp0..3
  | split (ax : UInt8) (lo hi : MainTree)

/-- Unpack `k` 4-bit nibbles from a `Nat` word (LSB-first, prepended onto `acc`). -/
def unpackNibbleWord : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | k + 1, w, acc => unpackNibbleWord k (w / 16) ((w % 16) :: acc)

/-- Unpack a list of `(count, word)` 4-bit nibble chunks into a flat `List Nat` (pure GMP `Nat`, zero UTF-8!). -/
def unpackNibbles (chunks : List (Nat × Nat)) : List Nat :=
  chunks.foldr (fun (k, w) acc => unpackNibbleWord k w acc) []

/-- Parse a preorder nibble list into `MainTree`:
`0..2` = split axis 0..2, `3..9` = leaf tag 0..6. -/
def parseMainTokens : Nat → List Nat → Option (MainTree × List Nat)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, c :: rest =>
    match c with
    | 0 => do
      let (t1, r1) ← parseMainTokens fuel rest
      let (t2, r2) ← parseMainTokens fuel r1
      some (.split 0 t1 t2, r2)
    | 1 => do
      let (t1, r1) ← parseMainTokens fuel rest
      let (t2, r2) ← parseMainTokens fuel r1
      some (.split 1 t1 t2, r2)
    | 2 => do
      let (t1, r1) ← parseMainTokens fuel rest
      let (t2, r2) ← parseMainTokens fuel r1
      some (.split 2 t1 t2, r2)
    | 3 => some (.leaf 0, rest)
    | 4 => some (.leaf 1, rest)
    | 5 => some (.leaf 2, rest)
    | 6 => some (.leaf 3, rest)
    | 7 => some (.leaf 4, rest)
    | 8 => some (.leaf 5, rest)
    | 9 => some (.leaf 6, rest)
    | _ => none

def parseMainNibbles (chunks : List (Nat × Nat)) : MainTree :=
  let ns := unpackNibbles chunks
  match parseMainTokens (ns.length + 1) ns with
  | some (t, []) => t
  | _ => .leaf 255

structure MainFP where
  m3L : Int
  MU : Int
  betaU : Int
  muL : Int
  epsU : Int
  dLoL : Int
  dHiU : Int
  MevenL : Int
  ModdL : Int
  SadjL : Int
  AeU : Int
  AoU : Int
  LL : Int
  k16U : Int
  tauU : Int

def mkMainFP (np : NearParams) (cp : CaseParams) : MainFP :=
  let a2 := cp.a * cp.a; let b2 := cp.b * cp.b
  let Aeven := 2 * (np.k * np.k / b2 + 2) + 4 * np.k
  let Aodd  := 2 * (np.k * np.k / a2 + 2) + 4 * np.k
  let Lval  := -cp.gB - 4 * np.k * (np.M - 1 + np.beta)
  let k16   := 16 * np.k * np.k
  { m3L := ratToLo np.m3, MU := ratToHi np.M, betaU := ratToHi np.beta,
    muL := ratToLo np.mu, epsU := ratToHi np.epsOpp,
    dLoL := ratToLo cp.dLo, dHiU := ratToHi cp.dHi,
    MevenL := ratToLo cp.Meven, ModdL := ratToLo cp.Modd, SadjL := ratToLo cp.SadjC,
    AeU := ratToHi Aeven, AoU := ratToHi Aodd, LL := ratToLo Lval,
    k16U := ratToHi k16, tauU := ratToHi cp.tau }

def checkMainLeafFP (p : MainFP) (tag : UInt8)
    (x0l x0u x1l x1u x2l x2u : Int) : Bool :=
  let x3l := max p.m3L (fpScale - p.betaU - x0u - x1u - x2u)
  let x3u := min p.MU (fpScale - x0l - x1l - x2l)
  if tag == 1 then x3u < x3l
  else if tag == 2 then
    let diffLo := 2 * (x0l + x2l) - fpScale
    let diffHi := 2 * (x0u + x2u) - (fpScale - p.betaU)
    diffHi < p.dLoL || p.dHiU < diffLo
  else if tag == 3 then fpMulHi x2u (fpScale - x0l - x2u) + p.epsU < fpMulLo x0l (p.muL - x0l)
  else if tag == 4 then fpMulHi x3u (fpScale - x1l - x3u) + p.epsU < fpMulLo x1l (p.muL - x1l)
  else if tag == 5 then fpMulHi x0u (fpScale - x2l - x0u) + p.epsU < fpMulLo x2l (p.muL - x2l)
  else if tag == 6 then fpMulHi x1u (fpScale - x3l - x1u) + p.epsU < fpMulLo x3l (p.muL - x3l)
  else if tag == 0 then
    if !(x0u ≤ p.MevenL && x2u ≤ p.MevenL && x1u ≤ p.ModdL && x3u ≤ p.ModdL) then false
    else if !(x0u + x1u ≤ p.SadjL && x1u + x2u ≤ p.SadjL && x2u + x3u ≤ p.SadjL && x3u + x0u ≤ p.SadjL) then false
    else
      let l0 := p.LL - fpMulHi p.AeU x0u
      let l2 := p.LL - fpMulHi p.AeU x2u
      let l1 := p.LL - fpMulHi p.AoU x1u
      let l3 := p.LL - fpMulHi p.AoU x3u
      if !(0 < l0 && 0 < l2 && 0 < l1 && 0 < l3) then false
      else
        let d0 := p.MU - x0l + p.tauU
        let d1 := p.MU - x1l + p.tauU
        let d2 := p.MU - x2l + p.tauU
        let d3 := p.MU - x3l + p.tauU
        fpMulHi p.k16U (fpMulHi d2 d3) ≤ fpMulLo l0 l1 &&
        fpMulHi p.k16U (fpMulHi d2 d1) ≤ fpMulLo l0 l3 &&
        fpMulHi p.k16U (fpMulHi d0 d3) ≤ fpMulLo l2 l1 &&
        fpMulHi p.k16U (fpMulHi d0 d1) ≤ fpMulLo l2 l3
  else false

def checkMainTreeFP (p : MainFP) :
    MainTree → Int → Int → Int → Int → Int → Int → Bool
  | .leaf tag, x0l, x0u, x1l, x1u, x2l, x2u => checkMainLeafFP p tag x0l x0u x1l x1u x2l x2u
  | .split ax lo hi, x0l, x0u, x1l, x1u, x2l, x2u =>
    if ax == 0 then
      let mid := (x0l + x0u) / 2
      checkMainTreeFP p lo x0l mid x1l x1u x2l x2u && checkMainTreeFP p hi mid x0u x1l x1u x2l x2u
    else if ax == 1 then
      let mid := (x1l + x1u) / 2
      checkMainTreeFP p lo x0l x0u x1l mid x2l x2u && checkMainTreeFP p hi x0l x0u mid x1u x2l x2u
    else if ax == 2 then
      let mid := (x2l + x2u) / 2
      checkMainTreeFP p lo x0l x0u x1l x1u x2l mid && checkMainTreeFP p hi x0l x0u x1l x1u mid x2u
    else false

def checkMainTree (np : NearParams) (cp : CaseParams) (t : MainTree)
    (x0l x0u x1l x1u x2l x2u : Rat) : Bool :=
  let p := mkMainFP np cp
  let i0l := ratToLo x0l; let i0u := ratToHi x0u
  let i1l := ratToLo x1l; let i1u := ratToHi x1u
  let i2l := ratToLo x2l; let i2u := ratToHi x2u
  0 ≤ p.m3L && 3 * p.MU ≤ fpScale &&
  p.m3L ≤ i0l && i0u ≤ p.MU &&
  p.m3L ≤ i1l && i1u ≤ p.MU &&
  p.m3L ≤ i2l && i2u ≤ p.MU &&
  checkMainTreeFP p t i0l i0u i1l i1u i2l i2u

set_option maxHeartbeats 1200000 in
private lemma checkMainTreeFP_sound {np : NearParams} {cp : CaseParams}
    (hk : (0 : ℝ) < (np.k : ℝ)) (htau : (0 : ℝ) < (cp.tau : ℝ))
    (hmu : (0 : ℝ) ≤ (np.mu : ℝ) - 2 * (np.M : ℝ) + (np.m3 : ℝ))
    {X0 X1 X2 X3 : ℝ}
    (hX_lo : (np.m3 : ℝ) ≤ X0 ∧ (np.m3 : ℝ) ≤ X1 ∧ (np.m3 : ℝ) ≤ X2 ∧ (np.m3 : ℝ) ≤ X3)
    (hX_hi : X0 ≤ (np.M : ℝ) ∧ X1 ≤ (np.M : ℝ) ∧ X2 ≤ (np.M : ℝ) ∧ X3 ≤ (np.M : ℝ))
    (hsum_lo : 1 - (np.beta : ℝ) ≤ X0 + X1 + X2 + X3)
    (hsum_hi : X0 + X1 + X2 + X3 ≤ 1)
    (hcase_lo : (cp.dLo : ℝ) ≤ (X0 + X2) - (X1 + X3))
    (hcase_hi : (X0 + X2) - (X1 + X3) ≤ (cp.dHi : ℝ))
    (hopp0 : X0 * ((np.mu : ℝ) - X0) ≤ X2 * (1 - X0 - X2) + (np.epsOpp : ℝ))
    (hopp1 : X1 * ((np.mu : ℝ) - X1) ≤ X3 * (1 - X1 - X3) + (np.epsOpp : ℝ))
    (hopp2 : X2 * ((np.mu : ℝ) - X2) ≤ X0 * (1 - X2 - X0) + (np.epsOpp : ℝ))
    (hopp3 : X3 * ((np.mu : ℝ) - X3) ≤ X1 * (1 - X3 - X1) + (np.epsOpp : ℝ))
    (hm3_nn : 0 ≤ (mkMainFP np cp).m3L)
    (h3MU : 3 * (mkMainFP np cp).MU ≤ fpScale)
    (t : MainTree) :
    ∀ x0l x0u x1l x1u x2l x2u : Int,
      (mkMainFP np cp).m3L ≤ x0l → x0u ≤ (mkMainFP np cp).MU →
      (mkMainFP np cp).m3L ≤ x1l → x1u ≤ (mkMainFP np cp).MU →
      (mkMainFP np cp).m3L ≤ x2l → x2u ≤ (mkMainFP np cp).MU →
      fpReal x0l ≤ X0 → X0 ≤ fpReal x0u →
      fpReal x1l ≤ X1 → X1 ≤ fpReal x1u →
      fpReal x2l ≤ X2 → X2 ≤ fpReal x2u →
      checkMainTreeFP (mkMainFP np cp) t x0l x0u x1l x1u x2l x2u = true →
      let Aeven : ℝ := 2 * ((np.k : ℝ) ^ 2 / (cp.b : ℝ) ^ 2 + 2) + 4 * (np.k : ℝ)
      let Aodd  : ℝ := 2 * ((np.k : ℝ) ^ 2 / (cp.a : ℝ) ^ 2 + 2) + 4 * (np.k : ℝ)
      let Lval  : ℝ := -(cp.gB : ℝ) - 4 * (np.k : ℝ) * ((np.M : ℝ) - 1 + (np.beta : ℝ))
      X0 ≤ (cp.Meven : ℝ) ∧ X2 ≤ (cp.Meven : ℝ) ∧ X1 ≤ (cp.Modd : ℝ) ∧ X3 ≤ (cp.Modd : ℝ) ∧
      X0 + X1 ≤ (cp.SadjC : ℝ) ∧ X1 + X2 ≤ (cp.SadjC : ℝ) ∧ X2 + X3 ≤ (cp.SadjC : ℝ) ∧ X3 + X0 ≤ (cp.SadjC : ℝ) ∧
      0 < Lval - Aeven * X0 ∧ 0 < Lval - Aeven * X2 ∧
      0 < Lval - Aodd * X1 ∧ 0 < Lval - Aodd * X3 ∧
      16 * (np.k : ℝ) ^ 2 * ((np.M : ℝ) - X2 + (cp.tau : ℝ)) * ((np.M : ℝ) - X3 + (cp.tau : ℝ)) ≤ (Lval - Aeven * X0) * (Lval - Aodd * X1) ∧
      16 * (np.k : ℝ) ^ 2 * ((np.M : ℝ) - X2 + (cp.tau : ℝ)) * ((np.M : ℝ) - X1 + (cp.tau : ℝ)) ≤ (Lval - Aeven * X0) * (Lval - Aodd * X3) ∧
      16 * (np.k : ℝ) ^ 2 * ((np.M : ℝ) - X0 + (cp.tau : ℝ)) * ((np.M : ℝ) - X3 + (cp.tau : ℝ)) ≤ (Lval - Aeven * X2) * (Lval - Aodd * X1) ∧
      16 * (np.k : ℝ) ^ 2 * ((np.M : ℝ) - X0 + (cp.tau : ℝ)) * ((np.M : ℝ) - X1 + (cp.tau : ℝ)) ≤ (Lval - Aeven * X2) * (Lval - Aodd * X3) := by
  set p := mkMainFP np cp
  have hm3L : fpReal p.m3L ≤ (np.m3 : ℝ) := ratToLo_le np.m3
  have hMU : (np.M : ℝ) ≤ fpReal p.MU := le_ratToHi np.M
  have h3MU_r : 3 * fpReal p.MU ≤ 1 := by
    have h := fpReal_le h3MU
    rw [fpReal_scale] at h
    have h3 : fpReal (3 * p.MU) = 3 * fpReal p.MU := by unfold fpReal; push_cast; ring
    linarith
  have hbetaU : (np.beta : ℝ) ≤ fpReal p.betaU := le_ratToHi np.beta
  have hmuL : fpReal p.muL ≤ (np.mu : ℝ) := ratToLo_le np.mu
  have hepsU : (np.epsOpp : ℝ) ≤ fpReal p.epsU := le_ratToHi np.epsOpp
  have hdLoL : fpReal p.dLoL ≤ (cp.dLo : ℝ) := ratToLo_le cp.dLo
  have hdHiU : (cp.dHi : ℝ) ≤ fpReal p.dHiU := le_ratToHi cp.dHi
  have hMevenL : fpReal p.MevenL ≤ (cp.Meven : ℝ) := ratToLo_le cp.Meven
  have hModdL : fpReal p.ModdL ≤ (cp.Modd : ℝ) := ratToLo_le cp.Modd
  have hSadjL : fpReal p.SadjL ≤ (cp.SadjC : ℝ) := ratToLo_le cp.SadjC
  have htauU : (cp.tau : ℝ) ≤ fpReal p.tauU := le_ratToHi cp.tau
  set Aeven : ℝ := 2 * ((np.k : ℝ) ^ 2 / (cp.b : ℝ) ^ 2 + 2) + 4 * (np.k : ℝ)
  set Aodd  : ℝ := 2 * ((np.k : ℝ) ^ 2 / (cp.a : ℝ) ^ 2 + 2) + 4 * (np.k : ℝ)
  set Lval  : ℝ := -(cp.gB : ℝ) - 4 * (np.k : ℝ) * ((np.M : ℝ) - 1 + (np.beta : ℝ))
  have hAeU : Aeven ≤ fpReal p.AeU := by
    have h := le_ratToHi (2 * (np.k * np.k / (cp.b * cp.b) + 2) + 4 * np.k)
    have hcast : ((2 * (np.k * np.k / (cp.b * cp.b) + 2) + 4 * np.k : Rat) : ℝ) = Aeven := by
      simp only [Aeven]; push_cast; ring
    rw [hcast] at h; exact h
  have hAoU : Aodd ≤ fpReal p.AoU := by
    have h := le_ratToHi (2 * (np.k * np.k / (cp.a * cp.a) + 2) + 4 * np.k)
    have hcast : ((2 * (np.k * np.k / (cp.a * cp.a) + 2) + 4 * np.k : Rat) : ℝ) = Aodd := by
      simp only [Aodd]; push_cast; ring
    rw [hcast] at h; exact h
  have hLL : fpReal p.LL ≤ Lval := by
    have h := ratToLo_le (-cp.gB - 4 * np.k * (np.M - 1 + np.beta))
    have hcast : ((-cp.gB - 4 * np.k * (np.M - 1 + np.beta) : Rat) : ℝ) = Lval := by
      simp only [Lval]; push_cast; ring
    rw [hcast] at h; exact h
  have hk16U : 16 * (np.k : ℝ) ^ 2 ≤ fpReal p.k16U := by
    have h := le_ratToHi (16 * np.k * np.k)
    have hcast : ((16 * np.k * np.k : Rat) : ℝ) = 16 * (np.k : ℝ) ^ 2 := by push_cast; ring
    rw [hcast] at h; exact h
  have hAe_nn : 0 ≤ Aeven := by positivity
  have hAo_nn : 0 ≤ Aodd := by positivity
  have hk16_nn : 0 ≤ 16 * (np.k : ℝ) ^ 2 := by positivity
  induction t with
  | split ax lo hi ihlo ihhi =>
    intro x0l x0u x1l x1u x2l x2u h0m h0M h1m h1M h2m h2M h0l h0u h1l h1u h2l h2u hchk
    unfold checkMainTreeFP at hchk
    have hmid_bounds : ∀ a b : Int, a ≤ b → a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b := fun a b hab => by omega
    by_cases hax0 : ax == 0
    · simp only [hax0, ↓reduceIte, Bool.and_eq_true] at hchk
      set mid : Int := (x0l + x0u) / 2
      have hxle : x0l ≤ x0u := Int.cast_le.mp ((div_le_div_iff_of_pos_right fpScale_pos).mp (le_trans h0l h0u))
      have hm := hmid_bounds x0l x0u hxle
      rcases le_total X0 (fpReal mid) with hle | hge
      · exact ihlo x0l mid x1l x1u x2l x2u h0m (le_trans hm.2 h0M) h1m h1M h2m h2M h0l hle h1l h1u h2l h2u hchk.1
      · exact ihhi mid x0u x1l x1u x2l x2u (le_trans h0m hm.1) h0M h1m h1M h2m h2M hge h0u h1l h1u h2l h2u hchk.2
    · simp only [hax0, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hax1 : ax == 1
      · simp only [hax1, ↓reduceIte, Bool.and_eq_true] at hchk
        set mid : Int := (x1l + x1u) / 2
        have hxle : x1l ≤ x1u := Int.cast_le.mp ((div_le_div_iff_of_pos_right fpScale_pos).mp (le_trans h1l h1u))
        have hm := hmid_bounds x1l x1u hxle
        rcases le_total X1 (fpReal mid) with hle | hge
        · exact ihlo x0l x0u x1l mid x2l x2u h0m h0M h1m (le_trans hm.2 h1M) h2m h2M h0l h0u h1l hle h2l h2u hchk.1
        · exact ihhi x0l x0u mid x1u x2l x2u h0m h0M (le_trans h1m hm.1) h1M h2m h2M h0l h0u hge h1u h2l h2u hchk.2
      · simp only [hax1, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases hax2 : ax == 2
        · simp only [hax2, ↓reduceIte, Bool.and_eq_true] at hchk
          set mid : Int := (x2l + x2u) / 2
          have hxle : x2l ≤ x2u := Int.cast_le.mp ((div_le_div_iff_of_pos_right fpScale_pos).mp (le_trans h2l h2u))
          have hm := hmid_bounds x2l x2u hxle
          rcases le_total X2 (fpReal mid) with hle | hge
          · exact ihlo x0l x0u x1l x1u x2l mid h0m h0M h1m h1M h2m (le_trans hm.2 h2M) h0l h0u h1l h1u h2l hle hchk.1
          · exact ihhi x0l x0u x1l x1u mid x2u h0m h0M h1m h1M (le_trans h2m hm.1) h2M h0l h0u h1l h1u hge h2u hchk.2
        · simp [hax2] at hchk
  | leaf tag =>
    intro x0l x0u x1l x1u x2l x2u h0m h0M h1m h1M h2m h2M h0l h0u h1l h1u h2l h2u hchk
    unfold checkMainTreeFP checkMainLeafFP at hchk
    set x3l : Int := max p.m3L (fpScale - p.betaU - x0u - x1u - x2u)
    set x3u : Int := min p.MU (fpScale - x0l - x1l - x2l)
    have hx3l_le : fpReal x3l ≤ X3 := by
      simp only [x3l, fpReal_max, fpReal_sub, fpReal_scale]
      exact max_le (le_trans hm3L hX_lo.2.2.2) (by linarith)
    have hx3u_ge : X3 ≤ fpReal x3u := by
      simp only [x3u, fpReal_min, fpReal_sub, fpReal_scale]
      exact le_min (le_trans hX_hi.2.2.2 hMU) (by linarith)
    have h3m : p.m3L ≤ x3l := le_max_left _ _
    have h3M : x3u ≤ p.MU := min_le_left _ _
    have hopp_elim : ∀ (aL bU : Int) (A B : ℝ),
        p.m3L ≤ aL → fpReal aL ≤ A → A ≤ (np.M : ℝ) → (np.m3 : ℝ) ≤ B → B ≤ fpReal bU → bU ≤ p.MU →
        A * ((np.mu : ℝ) - A) ≤ B * (1 - A - B) + (np.epsOpp : ℝ) →
        fpMulHi bU (fpScale - aL - bU) + p.epsU < fpMulLo aL (p.muL - aL) → False := by
      intro aL bU A B ha_m haL haM hBm hbU hbM hopp hlt_int
      have hlt : fpReal (fpMulHi bU (fpScale - aL - bU)) + fpReal p.epsU <
          fpReal (fpMulLo aL (p.muL - aL)) := by
        simpa only [fpReal_add] using fpReal_lt hlt_int
      have hL := le_fpMulHi bU (fpScale - aL - bU)
      have hR := fpMulLo_le aL (p.muL - aL)
      simp only [fpReal_sub, fpReal_scale] at hL hR
      have ha_nn : 0 ≤ fpReal aL := fpReal_nonneg (le_trans hm3_nn ha_m)
      have hbM_r : fpReal bU ≤ fpReal p.MU := fpReal_le hbM
      have h1 : 0 ≤ (A - fpReal aL) * ((np.mu : ℝ) - A - fpReal aL + B) :=
        mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ (fpReal bU - B) * (1 - fpReal aL - B - fpReal bU) :=
        mul_nonneg (by linarith) (by linarith [hMU, h3MU_r, haL, haM, hX_hi.1, hbM_r])
      have h3 : fpReal aL * (fpReal p.muL - fpReal aL) ≤ fpReal aL * ((np.mu : ℝ) - fpReal aL) :=
        mul_le_mul_of_nonneg_left (by linarith) ha_nn
      nlinarith
    by_cases ht1 : tag == 1
    · simp only [ht1, ↓reduceIte, decide_eq_true_eq] at hchk
      have hlt := fpReal_lt hchk; linarith
    · simp only [ht1, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases ht2 : tag == 2
      · simp only [ht2, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with h | h
        · have hr := fpReal_lt h
          simp only [fpReal_sub, fpReal_two_mul, fpReal_add, fpReal_scale] at hr; linarith
        · have hr := fpReal_lt h
          simp only [fpReal_sub, fpReal_two_mul, fpReal_add, fpReal_scale] at hr; linarith
      · simp only [ht2, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases ht3 : tag == 3
        · simp only [ht3, ↓reduceIte, decide_eq_true_eq] at hchk
          exact False.elim (hopp_elim x0l x2u X0 X2 h0m h0l hX_hi.1 hX_lo.2.2.1 h2u h2M hopp0 hchk)
        · simp only [ht3, Bool.false_eq_true, ↓reduceIte] at hchk
          by_cases ht4 : tag == 4
          · simp only [ht4, ↓reduceIte, decide_eq_true_eq] at hchk
            exact False.elim (hopp_elim x1l x3u X1 X3 h1m h1l hX_hi.2.1 hX_lo.2.2.2 hx3u_ge h3M hopp1 hchk)
          · simp only [ht4, Bool.false_eq_true, ↓reduceIte] at hchk
            by_cases ht5 : tag == 5
            · simp only [ht5, ↓reduceIte, decide_eq_true_eq] at hchk
              exact False.elim (hopp_elim x2l x0u X2 X0 h2m h2l hX_hi.2.2.1 hX_lo.1 h0u h0M hopp2 hchk)
            · simp only [ht5, Bool.false_eq_true, ↓reduceIte] at hchk
              by_cases ht6 : tag == 6
              · simp only [ht6, ↓reduceIte, decide_eq_true_eq] at hchk
                exact False.elim (hopp_elim x3l x1u X3 X1 h3m hx3l_le hX_hi.2.2.2 hX_lo.2.1 h1u h1M hopp3 hchk)
              · simp only [ht6, Bool.false_eq_true, ↓reduceIte] at hchk
                by_cases ht0 : tag == 0
                · simp only [ht0, ↓reduceIte] at hchk
                  have hcaps : x0u ≤ p.MevenL ∧ x2u ≤ p.MevenL ∧ x1u ≤ p.ModdL ∧ x3u ≤ p.ModdL := by
                    by_contra h
                    have hf : (x0u ≤ p.MevenL && x2u ≤ p.MevenL && x1u ≤ p.ModdL && x3u ≤ p.ModdL) = false := by
                      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
                    simp only [hf, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hchk
                  have hbcaps : (x0u ≤ p.MevenL && x2u ≤ p.MevenL && x1u ≤ p.ModdL && x3u ≤ p.ModdL) = true := by
                    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨hcaps.1, hcaps.2.1⟩, hcaps.2.2.1⟩, hcaps.2.2.2⟩
                  simp only [hbcaps, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
                  have hsadj : x0u + x1u ≤ p.SadjL ∧ x1u + x2u ≤ p.SadjL ∧ x2u + x3u ≤ p.SadjL ∧ x3u + x0u ≤ p.SadjL := by
                    by_contra h
                    have hf : (x0u + x1u ≤ p.SadjL && x1u + x2u ≤ p.SadjL && x2u + x3u ≤ p.SadjL && x3u + x0u ≤ p.SadjL) = false := by
                      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
                    simp only [hf, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hchk
                  have hbsadj : (x0u + x1u ≤ p.SadjL && x1u + x2u ≤ p.SadjL && x2u + x3u ≤ p.SadjL && x3u + x0u ≤ p.SadjL) = true := by
                    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨hsadj.1, hsadj.2.1⟩, hsadj.2.2.1⟩, hsadj.2.2.2⟩
                  simp only [hbsadj, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
                  set l0 := p.LL - fpMulHi p.AeU x0u
                  set l2 := p.LL - fpMulHi p.AeU x2u
                  set l1 := p.LL - fpMulHi p.AoU x1u
                  set l3 := p.LL - fpMulHi p.AoU x3u
                  have hlpos : 0 < l0 ∧ 0 < l2 ∧ 0 < l1 ∧ 0 < l3 := by
                    by_contra h
                    have hf : (0 < l0 && 0 < l2 && 0 < l1 && 0 < l3) = false := by
                      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
                    simp only [hf, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hchk
                  have hblpos : (0 < l0 && 0 < l2 && 0 < l1 && 0 < l3) = true := by
                    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨hlpos.1, hlpos.2.1⟩, hlpos.2.2.1⟩, hlpos.2.2.2⟩
                  simp only [hblpos, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
                  obtain ⟨⟨⟨hc12, hc13⟩, hc14⟩, hc15⟩ := hchk
                  have hx0u_nn : 0 ≤ fpReal x0u := le_trans (fpReal_nonneg (le_trans hm3_nn h0m)) (le_trans h0l h0u)
                  have hx2u_nn : 0 ≤ fpReal x2u := le_trans (fpReal_nonneg (le_trans hm3_nn h2m)) (le_trans h2l h2u)
                  have hx1u_nn : 0 ≤ fpReal x1u := le_trans (fpReal_nonneg (le_trans hm3_nn h1m)) (le_trans h1l h1u)
                  have hx3u_nn : 0 ≤ fpReal x3u := le_trans (fpReal_nonneg (le_trans hm3_nn h3m)) (le_trans hx3l_le hx3u_ge)
                  have hL0 : fpReal l0 ≤ Lval - Aeven * X0 := by
                    have h1 := le_fpMulHi p.AeU x0u
                    have h2 := mul_le_mul hAeU h0u (le_trans (fpReal_nonneg (le_trans hm3_nn h0m)) h0l) (le_trans hAe_nn hAeU)
                    simp only [l0, fpReal_sub]; linarith
                  have hL2 : fpReal l2 ≤ Lval - Aeven * X2 := by
                    have h1 := le_fpMulHi p.AeU x2u
                    have h2 := mul_le_mul hAeU h2u (le_trans (fpReal_nonneg (le_trans hm3_nn h2m)) h2l) (le_trans hAe_nn hAeU)
                    simp only [l2, fpReal_sub]; linarith
                  have hL1 : fpReal l1 ≤ Lval - Aodd * X1 := by
                    have h1 := le_fpMulHi p.AoU x1u
                    have h2 := mul_le_mul hAoU h1u (le_trans (fpReal_nonneg (le_trans hm3_nn h1m)) h1l) (le_trans hAo_nn hAoU)
                    simp only [l1, fpReal_sub]; linarith
                  have hL3 : fpReal l3 ≤ Lval - Aodd * X3 := by
                    have h1 := le_fpMulHi p.AoU x3u
                    have h2 := mul_le_mul hAoU hx3u_ge (le_trans (fpReal_nonneg (le_trans hm3_nn h3m)) hx3l_le) (le_trans hAo_nn hAoU)
                    simp only [l3, fpReal_sub]; linarith
                  have hl0p : 0 < fpReal l0 := fpReal_pos hlpos.1
                  have hl2p : 0 < fpReal l2 := fpReal_pos hlpos.2.1
                  have hl1p : 0 < fpReal l1 := fpReal_pos hlpos.2.2.1
                  have hl3p : 0 < fpReal l3 := fpReal_pos hlpos.2.2.2
                  set d0 := p.MU - x0l + p.tauU
                  set d1 := p.MU - x1l + p.tauU
                  set d2 := p.MU - x2l + p.tauU
                  set d3 := p.MU - x3l + p.tauU
                  have hd0_nn : 0 ≤ (np.M : ℝ) - X0 + (cp.tau : ℝ) := by linarith [hX_hi.1]
                  have hd1_nn : 0 ≤ (np.M : ℝ) - X1 + (cp.tau : ℝ) := by linarith [hX_hi.2.1]
                  have hd2_nn : 0 ≤ (np.M : ℝ) - X2 + (cp.tau : ℝ) := by linarith [hX_hi.2.2.1]
                  have hd3_nn : 0 ≤ (np.M : ℝ) - X3 + (cp.tau : ℝ) := by linarith [hX_hi.2.2.2]
                  have hd0_le : (np.M : ℝ) - X0 + (cp.tau : ℝ) ≤ fpReal d0 := by simp only [d0, fpReal_add, fpReal_sub]; linarith
                  have hd1_le : (np.M : ℝ) - X1 + (cp.tau : ℝ) ≤ fpReal d1 := by simp only [d1, fpReal_add, fpReal_sub]; linarith
                  have hd2_le : (np.M : ℝ) - X2 + (cp.tau : ℝ) ≤ fpReal d2 := by simp only [d2, fpReal_add, fpReal_sub]; linarith
                  have hd3_le : (np.M : ℝ) - X3 + (cp.tau : ℝ) ≤ fpReal d3 := by simp only [d3, fpReal_add, fpReal_sub]; linarith
                  have hdet : ∀ (da db la lb : Int) (Da Db La Lb : ℝ),
                      0 ≤ Da → Da ≤ fpReal da → 0 ≤ Db → Db ≤ fpReal db →
                      0 < fpReal la → fpReal la ≤ La → 0 < fpReal lb → fpReal lb ≤ Lb →
                      fpMulHi p.k16U (fpMulHi da db) ≤ fpMulLo la lb →
                      16 * (np.k : ℝ) ^ 2 * Da * Db ≤ La * Lb := by
                    intro da db la lb Da Db La Lb hDa0 hDa hDb0 hDb hla0 hla hlb0 hlb hchk_d
                    have h1 : Da * Db ≤ fpReal (fpMulHi da db) :=
                      le_trans (mul_le_mul hDa hDb hDb0 (le_trans hDa0 hDa)) (le_fpMulHi da db)
                    have h2 : 16 * (np.k : ℝ) ^ 2 * (Da * Db) ≤ fpReal (fpMulHi p.k16U (fpMulHi da db)) :=
                      le_trans (mul_le_mul hk16U h1 (mul_nonneg hDa0 hDb0) (le_trans hk16_nn hk16U)) (le_fpMulHi p.k16U _)
                    have h3 : fpReal (fpMulHi p.k16U (fpMulHi da db)) ≤ fpReal (fpMulLo la lb) := fpReal_le hchk_d
                    have h4 : fpReal (fpMulLo la lb) ≤ fpReal la * fpReal lb := fpMulLo_le la lb
                    have h5 : fpReal la * fpReal lb ≤ La * Lb :=
                      mul_le_mul hla hlb (le_of_lt hlb0) (le_trans (le_of_lt hla0) hla)
                    linarith
                  refine ⟨le_trans h0u (le_trans (fpReal_le hcaps.1) hMevenL),
                    le_trans h2u (le_trans (fpReal_le hcaps.2.1) hMevenL),
                    le_trans h1u (le_trans (fpReal_le hcaps.2.2.1) hModdL),
                    le_trans hx3u_ge (le_trans (fpReal_le hcaps.2.2.2) hModdL),
                    by have h := fpReal_le hsadj.1; rw [fpReal_add] at h; linarith,
                    by have h := fpReal_le hsadj.2.1; rw [fpReal_add] at h; linarith,
                    by have h := fpReal_le hsadj.2.2.1; rw [fpReal_add] at h; linarith,
                    by have h := fpReal_le hsadj.2.2.2; rw [fpReal_add] at h; linarith,
                    lt_of_lt_of_le hl0p hL0, lt_of_lt_of_le hl2p hL2,
                    lt_of_lt_of_le hl1p hL1, lt_of_lt_of_le hl3p hL3,
                    hdet d2 d3 l0 l1 _ _ _ _ hd2_nn hd2_le hd3_nn hd3_le hl0p hL0 hl1p hL1 hc12,
                    hdet d2 d1 l0 l3 _ _ _ _ hd2_nn hd2_le hd1_nn hd1_le hl0p hL0 hl3p hL3 hc13,
                    hdet d0 d3 l2 l1 _ _ _ _ hd0_nn hd0_le hd3_nn hd3_le hl2p hL2 hl1p hL1 hc14,
                    hdet d0 d1 l2 l3 _ _ _ _ hd0_nn hd0_le hd1_nn hd1_le hl2p hL2 hl3p hL3 hc15⟩
                · simp [ht0] at hchk

/-- Structural soundness of `checkMainTree`:
if `checkMainTree np cp t x0l x0u x1l x1u x2l x2u = true`, then EVERY valid tuple `(X0, X1, X2, X3)`
lying in `[x0l, x0u] × [x1l, x1u] × [x2l, x2u]` satisfies the case caps, adjacent sum cap,
and all 4 Coupled Young determinant inequalities! -/
theorem checkMainTree_sound {np : NearParams} {cp : CaseParams}
    (hk : (0 : ℝ) < (np.k : ℝ)) (htau : (0 : ℝ) < (cp.tau : ℝ))
    (hmu : (0 : ℝ) ≤ (np.mu : ℝ) - 2 * (np.M : ℝ) + (np.m3 : ℝ))
    (_h3M : (0 : ℝ) ≤ 1 - 3 * (np.M : ℝ))
    {X0 X1 X2 X3 : ℝ}
    (hX_lo : (np.m3 : ℝ) ≤ X0 ∧ (np.m3 : ℝ) ≤ X1 ∧ (np.m3 : ℝ) ≤ X2 ∧ (np.m3 : ℝ) ≤ X3)
    (hX_hi : X0 ≤ (np.M : ℝ) ∧ X1 ≤ (np.M : ℝ) ∧ X2 ≤ (np.M : ℝ) ∧ X3 ≤ (np.M : ℝ))
    (hsum_lo : 1 - (np.beta : ℝ) ≤ X0 + X1 + X2 + X3)
    (hsum_hi : X0 + X1 + X2 + X3 ≤ 1)
    (hcase_lo : (cp.dLo : ℝ) ≤ (X0 + X2) - (X1 + X3))
    (hcase_hi : (X0 + X2) - (X1 + X3) ≤ (cp.dHi : ℝ))
    (hopp0 : X0 * ((np.mu : ℝ) - X0) ≤ X2 * (1 - X0 - X2) + (np.epsOpp : ℝ))
    (hopp1 : X1 * ((np.mu : ℝ) - X1) ≤ X3 * (1 - X1 - X3) + (np.epsOpp : ℝ))
    (hopp2 : X2 * ((np.mu : ℝ) - X2) ≤ X0 * (1 - X2 - X0) + (np.epsOpp : ℝ))
    (hopp3 : X3 * ((np.mu : ℝ) - X3) ≤ X1 * (1 - X3 - X1) + (np.epsOpp : ℝ))
    (t : MainTree) :
    ∀ x0l x0u x1l x1u x2l x2u : Rat,
      (np.m3 : ℝ) ≤ (x0l : ℝ) → (x0u : ℝ) ≤ (np.M : ℝ) →
      (np.m3 : ℝ) ≤ (x1l : ℝ) → (x1u : ℝ) ≤ (np.M : ℝ) →
      (np.m3 : ℝ) ≤ (x2l : ℝ) → (x2u : ℝ) ≤ (np.M : ℝ) →
      (x0l : ℝ) ≤ X0 → X0 ≤ (x0u : ℝ) →
      (x1l : ℝ) ≤ X1 → X1 ≤ (x1u : ℝ) →
      (x2l : ℝ) ≤ X2 → X2 ≤ (x2u : ℝ) →
      checkMainTree np cp t x0l x0u x1l x1u x2l x2u = true →
      let Aeven : ℝ := 2 * ((np.k : ℝ) ^ 2 / (cp.b : ℝ) ^ 2 + 2) + 4 * (np.k : ℝ)
      let Aodd  : ℝ := 2 * ((np.k : ℝ) ^ 2 / (cp.a : ℝ) ^ 2 + 2) + 4 * (np.k : ℝ)
      let Lval  : ℝ := -(cp.gB : ℝ) - 4 * (np.k : ℝ) * ((np.M : ℝ) - 1 + (np.beta : ℝ))
      X0 ≤ (cp.Meven : ℝ) ∧ X2 ≤ (cp.Meven : ℝ) ∧ X1 ≤ (cp.Modd : ℝ) ∧ X3 ≤ (cp.Modd : ℝ) ∧
      X0 + X1 ≤ (cp.SadjC : ℝ) ∧ X1 + X2 ≤ (cp.SadjC : ℝ) ∧ X2 + X3 ≤ (cp.SadjC : ℝ) ∧ X3 + X0 ≤ (cp.SadjC : ℝ) ∧
      0 < Lval - Aeven * X0 ∧ 0 < Lval - Aeven * X2 ∧
      0 < Lval - Aodd * X1 ∧ 0 < Lval - Aodd * X3 ∧
      16 * (np.k : ℝ) ^ 2 * ((np.M : ℝ) - X2 + (cp.tau : ℝ)) * ((np.M : ℝ) - X3 + (cp.tau : ℝ)) ≤ (Lval - Aeven * X0) * (Lval - Aodd * X1) ∧
      16 * (np.k : ℝ) ^ 2 * ((np.M : ℝ) - X2 + (cp.tau : ℝ)) * ((np.M : ℝ) - X1 + (cp.tau : ℝ)) ≤ (Lval - Aeven * X0) * (Lval - Aodd * X3) ∧
      16 * (np.k : ℝ) ^ 2 * ((np.M : ℝ) - X0 + (cp.tau : ℝ)) * ((np.M : ℝ) - X3 + (cp.tau : ℝ)) ≤ (Lval - Aeven * X2) * (Lval - Aodd * X1) ∧
      16 * (np.k : ℝ) ^ 2 * ((np.M : ℝ) - X0 + (cp.tau : ℝ)) * ((np.M : ℝ) - X1 + (cp.tau : ℝ)) ≤ (Lval - Aeven * X2) * (Lval - Aodd * X3) := by
  intro x0l x0u x1l x1u x2l x2u _ _ _ _ _ _ h0l h0u h1l h1u h2l h2u hchk
  unfold checkMainTree at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hm3_nn, h3MU⟩, h0m⟩, h0M⟩, h1m⟩, h1M⟩, h2m⟩, h2M⟩, htree⟩ := hchk
  exact checkMainTreeFP_sound hk htau hmu hX_lo hX_hi hsum_lo hsum_hi hcase_lo hcase_hi
    hopp0 hopp1 hopp2 hopp3 hm3_nn h3MU t
    (ratToLo x0l) (ratToHi x0u) (ratToLo x1l) (ratToHi x1u) (ratToLo x2l) (ratToHi x2u)
    h0m h0M h1m h1M h2m h2M
    (le_trans (ratToLo_le x0l) h0l) (le_trans h0u (le_ratToHi x0u))
    (le_trans (ratToLo_le x1l) h1l) (le_trans h1u (le_ratToHi x1u))
    (le_trans (ratToLo_le x2l) h2l) (le_trans h2u (le_ratToHi x2u))
    htree

/-! ### 4. Stray 2D Fixed-Point Binary Tree & Structural Soundness -/

/-- Binary-tree cover of `[h - α, 3927/5000] × [0, r_top]` for folded stray clusters. -/
inductive StrayTree : Type
  | leaf (tag : UInt8) -- 0=PASS, 1=E_adj, 2=E_cap, 3=E_oc, 4=E_int
  | splitP (lo hi : StrayTree)
  | splitR (lo hi : StrayTree)

/-- Parse a preorder nibble list into `StrayTree`:
`0` = splitP, `1` = splitR, `2..6` = leaf tag 0..4. -/
def parseStrayTokens : Nat → List Nat → Option (StrayTree × List Nat)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, c :: rest =>
    match c with
    | 0 => do
      let (t1, r1) ← parseStrayTokens fuel rest
      let (t2, r2) ← parseStrayTokens fuel r1
      some (.splitP t1 t2, r2)
    | 1 => do
      let (t1, r1) ← parseStrayTokens fuel rest
      let (t2, r2) ← parseStrayTokens fuel r1
      some (.splitR t1 t2, r2)
    | 2 => some (.leaf 0, rest)
    | 3 => some (.leaf 1, rest)
    | 4 => some (.leaf 2, rest)
    | 5 => some (.leaf 3, rest)
    | 6 => some (.leaf 4, rest)
    | _ => none

def parseStrayNibbles (chunks : List (Nat × Nat)) : StrayTree :=
  let ns := unpackNibbles chunks
  match parseStrayTokens (ns.length + 1) ns with
  | some (t, []) => t
  | _ => .leaf 255

/-- Per-orientation stray parameters extracted cleanly from `NearParams` and `CaseParams`. -/
structure OrientParams where
  af : Rat
  bf : Rat
  Mf : Rat
  Mo : Rat
  Mot : Rat
  SfHi : Rat
  SoHi : Rat
  rTop : Rat

def orientParams (np : NearParams) (cp : CaseParams) (isOrient1 : Bool) : OrientParams :=
  let sEvenHi := min (2 * np.M) ((1 + cp.dHi) / 2)
  let sOddHi  := min (2 * np.M) ((1 - cp.dLo) / 2)
  if !isOrient1 then
    ⟨cp.a, cp.b, cp.Meven, cp.Modd, min np.M (cp.Modd + np.etaTorq), sEvenHi, sOddHi, cp.rTop0⟩
  else
    ⟨cp.b, cp.a, cp.Modd, cp.Meven, min np.M (cp.Meven + np.etaTorq), sOddHi, sEvenHi, cp.rTop1⟩

structure StrayFP where
  sameAB : Bool
  afU : Int
  bfU : Int
  af2L : Int
  af2U : Int
  bf2L : Int
  bf2U : Int
  diff2U : Int
  baU : Int
  k0fU : Int
  k1fU : Int
  MfU : Int
  MotU : Int
  SfHiU : Int
  SoHiU : Int
  etaU : Int
  qL : Int
  qU : Int
  alphaU : Int
  SadjMaxU : Int
  m3L : Int
  muL : Int
  epsU : Int
  CminU : Int
  gamU : Int

def mkStrayFP (np : NearParams) (cp : CaseParams) (op : OrientParams) : StrayFP :=
  let af2 := op.af * op.af
  let bf2 := op.bf * op.bf
  { sameAB := op.af == op.bf,
    afU := ratToHi op.af, bfU := ratToHi op.bf,
    af2L := ratToLo af2, af2U := ratToHi af2,
    bf2L := ratToLo bf2, bf2U := ratToHi bf2,
    diff2U := ratToHi |af2 - bf2|,
    baU := ratToHi (op.bf / op.af),
    k0fU := ratToHi (np.k / op.bf), k1fU := ratToHi (np.k / op.af),
    MfU := ratToHi op.Mf, MotU := ratToHi op.Mot,
    SfHiU := ratToHi op.SfHi, SoHiU := ratToHi op.SoHi,
    etaU := ratToHi np.etaTorq,
    qL := ratToLo np.q, qU := ratToHi np.q,
    alphaU := ratToHi np.alpha,
    SadjMaxU := ratToHi (2 * cp.SadjC - np.q),
    m3L := ratToLo np.m3, muL := ratToLo np.mu, epsU := ratToHi np.epsOpp,
    CminU := ratToHi cp.Cmin, gamU := ratToHi cp.gam }

def checkStrayPassFP (p : StrayFP) (sL sU cL sigL rU Bcap AL lo hi : Int) : Bool :=
  0 < AL && lo ≤ hi && hi ≤ p.qL &&
  let sL2 := fpMulLo sL sL
  let sU2 := fpMulHi sU sU
  let Re2L :=
    if p.sameAB then fpScale
    else if p.af2U ≤ p.bf2L then p.af2L + fpMulLo (p.bf2L - p.af2U) sL2
    else if p.bf2U ≤ p.af2L then p.af2L - fpMulHi (p.af2U - p.bf2L) sU2
    else 0
  let Re2U :=
    if p.sameAB then fpScale
    else if p.af2U ≤ p.bf2L then p.af2U + fpMulHi (p.bf2U - p.af2L) sU2
    else if p.bf2U ≤ p.af2L then p.af2U - fpMulLo (p.af2L - p.bf2U) sL2
    else 0
  let ReL := if p.sameAB then fpScale else fpSqrtLo Re2L
  let ReU := if p.sameAB then fpScale else fpSqrtHi Re2U
  0 < Re2L && 0 < ReL && Re2L ≤ Re2U &&
  let RL := max fpScale (fpDivHi Bcap AL)
  let cpsi := fpMulHi (fpMulHi ReU p.baU) RL
  let zL := min ReU (fpDivHi (fpMulHi cpsi sU) cL)
  let Ceven := 2 * (p.diff2U + 2 * fpMulHi p.afU ReU) + 4 * fpMulHi p.k0fU cpsi
  let Codd  := 2 * (fpMulHi p.diff2U sU + 2 * fpMulHi p.bfU cpsi) + 4 * fpMulHi p.k1fU ReU
  let Ctorq := fpDivHi (2 * (Re2U + p.bf2U + 2 * fpMulHi p.bfU zL)) cL
  let CL := max Ceven Codd + Ctorq
  p.CminU ≤ CL &&
  let WL := fpDivHi CL sigL
  let acL := fpMulLo p.af2L (fpMulLo cL cL)
  let bsL := fpMulLo p.bf2L (fpMulLo sL sL)
  let ac_bs := acL + bsL
  0 < acL && 0 < bsL &&
  let xStarL := fpDivLo (fpMulLo bsL p.qL) ac_bs
  let xStarU := fpDivHi (fpMulHi bsL p.qL) ac_bs
  let H2Min :=
    if xStarU ≤ lo then fpMulLo acL (fpMulLo lo lo) + fpMulLo bsL (fpMulLo (p.qL - lo) (p.qL - lo))
    else if hi ≤ xStarL then fpMulLo acL (fpMulLo hi hi) + fpMulLo bsL (fpMulLo (p.qL - hi) (p.qL - hi))
    else fpDivLo (fpMulLo (fpMulLo acL bsL) (fpMulLo p.qL p.qL)) ac_bs
  let req := fpMulHi rU ReU + fpMulHi (fpMulHi (fpDivHi p.gamU (2 * ReL)) (fpMulHi WL WL)) (fpMulHi sU sU)
  fpMulHi req req ≤ H2Min

def strayX2Lo (p : StrayFP) (w0 rhsOc : Int) : Int :=
  if 0 < rhsOc && 4 * rhsOc ≤ fpMulLo (fpScale - w0) (fpScale - w0) then
    let disc := fpMulHi (fpScale - w0) (fpScale - w0) - 4 * rhsOc
    let sqHi := fpSqrtHi disc
    let cand := (fpScale - w0 - sqHi) / 2
    if p.m3L < cand && cand ≤ (fpScale - w0) / 2 && fpMulHi cand (fpScale - w0 - cand) ≤ rhsOc then cand
    else p.m3L
  else p.m3L

def checkStrayLeafFP (p : StrayFP) (tag : UInt8) (pL pU rL rU : Int) : Bool :=
  let sL := fpSinLo pL
  let sU := fpSinHi pU
  let cL := fpCosLo pU
  let sigArg := 2 * (pL - p.alphaU)
  let sigL := fpSinLo sigArg
  0 ≤ pL && 0 ≤ pU && 0 ≤ rL && 0 ≤ sigArg && 0 < sL && 0 < cL && 0 < sigL &&
  if tag == 1 then p.SadjMaxU < fpMulLo rL (cL + sL)
  else
    let rcL := fpMulLo rL cL
    let rsL := fpMulLo rL sL
    if tag == 2 then p.MfU < rcL || p.MotU < rsL
    else
      let w0 := rcL
      let rhsOc := fpMulLo w0 (p.muL - w0) - p.epsU
      if tag == 3 then fpMulHi (fpScale - w0) (fpScale - w0) < 4 * rhsOc
      else
        let x2Lo := strayX2Lo p w0 rhsOc
        let Bcap := min (p.SoHiU + p.etaU) (min (2 * p.MotU - rsL) (fpScale - w0 - x2Lo + p.etaU))
        let AL := max rcL (p.qL - Bcap)
        let lo := AL
        let hi := min p.SfHiU (min (2 * p.MfU - rcL) (p.qU - rsL))
        if tag == 4 then hi < lo
        else if tag == 0 then checkStrayPassFP p sL sU cL sigL rU Bcap AL lo hi
        else false

def checkStrayTreeFP (p : StrayFP) : StrayTree → Int → Int → Int → Int → Bool
  | .leaf tag, pL, pU, rL, rU => checkStrayLeafFP p tag pL pU rL rU
  | .splitP lo hi, pL, pU, rL, rU =>
    let pm := (pL + pU) / 2
    checkStrayTreeFP p lo pL pm rL rU && checkStrayTreeFP p hi pm pU rL rU
  | .splitR lo hi, pL, pU, rL, rU =>
    let rm := (rL + rU) / 2
    checkStrayTreeFP p lo pL pU rL rm && checkStrayTreeFP p hi pL pU rm rU

def checkStrayTree (np : NearParams) (cp : CaseParams) (op : OrientParams) (t : StrayTree)
    (pL pU rL rU : Rat) : Bool :=
  let p := mkStrayFP np cp op
  0 ≤ p.af2L && 0 ≤ p.bf2L && 0 ≤ p.m3L && 0 ≤ p.qL && 2 * ratToHi np.M ≤ p.muL &&
  checkStrayTreeFP p t (ratToLo pL) (ratToHi pU) (ratToLo rL) (ratToHi rU)

/-- Exact quadratic lower bound on `[lo, hi]` with `0 < a, 0 < b`:
  - if `b * q / (a + b) ≤ lo ≤ x`, then `a * lo^2 + b * (q - lo)^2 ≤ a * x^2 + b * (q - x)^2`;
  - if `x ≤ hi ≤ b * q / (a + b)`, then `a * hi^2 + b * (q - hi)^2 ≤ a * x^2 + b * (q - x)^2`;
  - in all cases, `a * b * q^2 / (a + b) ≤ a * x^2 + b * (q - x)^2`. -/
lemma quad_lb_left {a b q lo x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hxStar : b * q / (a + b) ≤ lo) (hlo : lo ≤ x) :
    a * lo ^ 2 + b * (q - lo) ^ 2 ≤ a * x ^ 2 + b * (q - x) ^ 2 := by
  have hab : 0 < a + b := by linarith
  have h1 : b * q ≤ lo * (a + b) := (div_le_iff₀ hab).mp hxStar
  have h2 : a * x ^ 2 + b * (q - x) ^ 2 - (a * lo ^ 2 + b * (q - lo) ^ 2) =
      (x - lo) * ((a + b) * (x + lo) - 2 * b * q) := by ring
  have h3 : 0 ≤ (a + b) * (x + lo) - 2 * b * q := by nlinarith
  have h4 : 0 ≤ (x - lo) * ((a + b) * (x + lo) - 2 * b * q) := mul_nonneg (by linarith) h3
  linarith

lemma quad_lb_right {a b q hi x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hxStar : hi ≤ b * q / (a + b)) (hhi : x ≤ hi) :
    a * hi ^ 2 + b * (q - hi) ^ 2 ≤ a * x ^ 2 + b * (q - x) ^ 2 := by
  have hab : 0 < a + b := by linarith
  have h1 : hi * (a + b) ≤ b * q := (le_div_iff₀ hab).mp hxStar
  have h2 : a * x ^ 2 + b * (q - x) ^ 2 - (a * hi ^ 2 + b * (q - hi) ^ 2) =
      (hi - x) * (2 * b * q - (a + b) * (hi + x)) := by ring
  have h3 : 0 ≤ 2 * b * q - (a + b) * (hi + x) := by nlinarith
  have h4 : 0 ≤ (hi - x) * (2 * b * q - (a + b) * (hi + x)) := mul_nonneg (by linarith) h3
  linarith

lemma quad_lb_global {a b q x : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * b * q ^ 2 / (a + b) ≤ a * x ^ 2 + b * (q - x) ^ 2 := by
  have hab : 0 < a + b := by linarith
  rw [div_le_iff₀ hab]
  have hsq : 0 ≤ ((a + b) * x - b * q) ^ 2 := sq_nonneg _
  nlinarith

set_option maxHeartbeats 800000 in
private lemma checkStrayPassFP_sound {np : NearParams} {cp : CaseParams} {op : OrientParams}
    (haf_pos : (0 : ℝ) < (op.af : ℝ)) (hbf_pos : (0 : ℝ) < (op.bf : ℝ))
    (hpyth : (op.af : ℝ) ^ 2 + (op.bf : ℝ) ^ 2 = 2)
    (hk_pos : (0 : ℝ) < (np.k : ℝ)) (hgam_pos : (0 : ℝ) < (cp.gam : ℝ))
    {p r A B A' : ℝ}
    (hr_nn : 0 ≤ r)
    (hA'_le_A : A' ≤ A) (hA'_nn : 0 ≤ A')
    (hB_nn : 0 ≤ B) (hAB'_q : (np.q : ℝ) - A' ≤ B)
    (hqL_nn : 0 ≤ (mkStrayFP np cp op).qL)
    {sL sU cL sigL rU Bcap AL lo hi : Int}
    (hsL_pos_i : 0 < sL) (hcL_pos_i : 0 < cL) (hsigL_pos_i : 0 < sigL)
    (hsL_le_s : fpReal sL ≤ Real.sin p) (hs_le_sU : Real.sin p ≤ fpReal sU)
    (hcL_le_c : fpReal cL ≤ Real.cos p)
    (hsigL_le : fpReal sigL ≤ Real.sin (2 * (p - (np.alpha : ℝ))))
    (hrU : r ≤ fpReal rU)
    (hB_le_Bcap : B ≤ fpReal Bcap) (hAL_le_A : fpReal AL ≤ A)
    (hlo_le_A' : fpReal lo ≤ A') (hA'_le_hi : A' ≤ fpReal hi)
    (hchk : checkStrayPassFP (mkStrayFP np cp op) sL sU cL sigL rU Bcap AL lo hi = true) :
    let c := Real.cos p
    let s := Real.sin p
    let Re := Real.sqrt ((op.af : ℝ) ^ 2 * c ^ 2 + (op.bf : ℝ) ^ 2 * s ^ 2)
    let Hr := Real.sqrt ((op.af : ℝ) ^ 2 * c ^ 2 * A ^ 2 + (op.bf : ℝ) ^ 2 * s ^ 2 * B ^ 2)
    ∃ (CL sigL_r RL zL cL_r : ℝ),
      0 < sigL_r ∧ sigL_r ≤ Real.sin (2 * (p - (np.alpha : ℝ))) ∧
      (cp.Cmin : ℝ) ≤ CL ∧
      0 < cL_r ∧ cL_r ≤ c ∧
      1 ≤ RL ∧ B / A ≤ RL ∧ 0 < A ∧
      0 ≤ zL ∧ min Re (Re * ((op.bf : ℝ) / (op.af : ℝ)) * RL * s / c) ≤ zL ∧
      2 * (|(op.af : ℝ) ^ 2 - (op.bf : ℝ) ^ 2| + 2 * (op.af : ℝ) * Re) +
        4 * ((np.k : ℝ) / (op.bf : ℝ)) * (Re * ((op.bf : ℝ) / (op.af : ℝ)) * RL) +
        2 * (Re ^ 2 + (op.bf : ℝ) ^ 2 + 2 * (op.bf : ℝ) * zL) / c ≤ CL ∧
      2 * (|(op.bf : ℝ) ^ 2 - (op.af : ℝ) ^ 2| * s + 2 * (op.bf : ℝ) * (Re * ((op.bf : ℝ) / (op.af : ℝ)) * RL)) +
        4 * ((np.k : ℝ) / (op.af : ℝ)) * Re +
        2 * (Re ^ 2 + (op.bf : ℝ) ^ 2 + 2 * (op.bf : ℝ) * zL) / c ≤ CL ∧
      r * Re + ((cp.gam : ℝ) / (2 * Re)) * (CL / sigL_r) ^ 2 * s ^ 2 ≤ Hr := by
  set sp := mkStrayFP np cp op
  unfold checkStrayPassFP at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hchk
  obtain ⟨hAL_pos_i, hlo_hi, hhi_qL, hRe2L_pos_i, hReL_pos_i, hRe2_le, hCmin_le, hacL_pos_i, hbsL_pos_i, hreq_chk⟩ := hchk
  set c := Real.cos p; set s := Real.sin p
  have hsL_pos : 0 < fpReal sL := fpReal_pos hsL_pos_i
  have hcL_pos : 0 < fpReal cL := fpReal_pos hcL_pos_i
  have hsigL_pos : 0 < fpReal sigL := fpReal_pos hsigL_pos_i
  have hs_pos : 0 < s := lt_of_lt_of_le hsL_pos hsL_le_s
  have hc_pos : 0 < c := lt_of_lt_of_le hcL_pos hcL_le_c
  set sL2 := fpMulLo sL sL; set sU2 := fpMulHi sU sU
  set Re2L : Int :=
    if sp.sameAB then fpScale
    else if sp.af2U ≤ sp.bf2L then sp.af2L + fpMulLo (sp.bf2L - sp.af2U) sL2
    else if sp.bf2U ≤ sp.af2L then sp.af2L - fpMulHi (sp.af2U - sp.bf2L) sU2
    else 0
  set Re2U : Int :=
    if sp.sameAB then fpScale
    else if sp.af2U ≤ sp.bf2L then sp.af2U + fpMulHi (sp.bf2U - sp.af2L) sU2
    else if sp.bf2U ≤ sp.af2L then sp.af2U - fpMulLo (sp.af2L - sp.bf2U) sL2
    else 0
  set ReL : Int := if sp.sameAB then fpScale else fpSqrtLo Re2L
  set ReU : Int := if sp.sameAB then fpScale else fpSqrtHi Re2U
  set RL : Int := max fpScale (fpDivHi Bcap AL)
  set cpsi : Int := fpMulHi (fpMulHi ReU sp.baU) RL
  set zL : Int := min ReU (fpDivHi (fpMulHi cpsi sU) cL)
  set Ceven : Int := 2 * (sp.diff2U + 2 * fpMulHi sp.afU ReU) + 4 * fpMulHi sp.k0fU cpsi
  set Codd  : Int := 2 * (fpMulHi sp.diff2U sU + 2 * fpMulHi sp.bfU cpsi) + 4 * fpMulHi sp.k1fU ReU
  set Ctorq : Int := fpDivHi (2 * (Re2U + sp.bf2U + 2 * fpMulHi sp.bfU zL)) cL
  set CL : Int := max Ceven Codd + Ctorq
  set WL : Int := fpDivHi CL sigL
  set acL : Int := fpMulLo sp.af2L (fpMulLo cL cL)
  set bsL : Int := fpMulLo sp.bf2L (fpMulLo sL sL)
  set Re := Real.sqrt ((op.af : ℝ) ^ 2 * c ^ 2 + (op.bf : ℝ) ^ 2 * s ^ 2)
  set Hr := Real.sqrt ((op.af : ℝ) ^ 2 * c ^ 2 * A ^ 2 + (op.bf : ℝ) ^ 2 * s ^ 2 * B ^ 2)
  have hRe2_eq : (op.af : ℝ) ^ 2 * c ^ 2 + (op.bf : ℝ) ^ 2 * s ^ 2 =
      (op.af : ℝ) ^ 2 + ((op.bf : ℝ) ^ 2 - (op.af : ℝ) ^ 2) * s ^ 2 := by
    have hcs : c ^ 2 = 1 - s ^ 2 := by linarith [Real.sin_sq_add_cos_sq p]
    rw [hcs]; ring
  have haf2L_le : fpReal sp.af2L ≤ (op.af : ℝ) ^ 2 := by
    have h := ratToLo_le (op.af * op.af)
    rw [show ((op.af * op.af : Rat) : ℝ) = (op.af : ℝ) ^ 2 by push_cast; ring] at h; exact h
  have haf2U_ge : (op.af : ℝ) ^ 2 ≤ fpReal sp.af2U := by
    have h := le_ratToHi (op.af * op.af)
    rw [show ((op.af * op.af : Rat) : ℝ) = (op.af : ℝ) ^ 2 by push_cast; ring] at h; exact h
  have hbf2L_le : fpReal sp.bf2L ≤ (op.bf : ℝ) ^ 2 := by
    have h := ratToLo_le (op.bf * op.bf)
    rw [show ((op.bf * op.bf : Rat) : ℝ) = (op.bf : ℝ) ^ 2 by push_cast; ring] at h; exact h
  have hbf2U_ge : (op.bf : ℝ) ^ 2 ≤ fpReal sp.bf2U := by
    have h := le_ratToHi (op.bf * op.bf)
    rw [show ((op.bf * op.bf : Rat) : ℝ) = (op.bf : ℝ) ^ 2 by push_cast; ring] at h; exact h
  have hsL2_le : fpReal sL2 ≤ s ^ 2 :=
    le_trans (fpMulLo_le sL sL) (by rw [sq]; exact mul_le_mul hsL_le_s hsL_le_s (le_of_lt hsL_pos) (le_of_lt hs_pos))
  have hsU2_ge : s ^ 2 ≤ fpReal sU2 :=
    le_trans (by rw [sq]; exact mul_le_mul hs_le_sU hs_le_sU (le_of_lt hs_pos) (le_trans (le_of_lt hs_pos) hs_le_sU)) (le_fpMulHi sU sU)
  have hsL2_nn : 0 ≤ fpReal sL2 := fpReal_nonneg (fpMulLo_nonneg (le_of_lt hsL_pos_i) (le_of_lt hsL_pos_i))
  have hRe2_bounds : fpReal Re2L ≤ (op.af : ℝ) ^ 2 * c ^ 2 + (op.bf : ℝ) ^ 2 * s ^ 2 ∧
      (op.af : ℝ) ^ 2 * c ^ 2 + (op.bf : ℝ) ^ 2 * s ^ 2 ≤ fpReal Re2U := by
    by_cases hsame : sp.sameAB = true
    · have hab_eq : op.af = op.bf := beq_iff_eq.mp hsame
      have haf1 : (op.af : ℝ) ^ 2 = 1 := by rw [hab_eq] at hpyth ⊢; linarith
      have hbf1 : (op.bf : ℝ) ^ 2 = 1 := by rw [← hab_eq]; exact haf1
      simp only [Re2L, Re2U, hsame, ↓reduceIte, fpReal_scale]
      rw [haf1, hbf1]
      exact ⟨by linarith [Real.sin_sq_add_cos_sq p], by linarith [Real.sin_sq_add_cos_sq p]⟩
    · simp only [Re2L, Re2U, hsame, Bool.false_eq_true, ↓reduceIte] at hRe2L_pos_i ⊢
      rw [hRe2_eq]
      by_cases h1 : sp.af2U ≤ sp.bf2L
      · simp only [h1, ↓reduceIte]
        have hdL_nn : 0 ≤ fpReal (sp.bf2L - sp.af2U) := fpReal_nonneg (sub_nonneg.mpr h1)
        have hdL : fpReal (sp.bf2L - sp.af2U) ≤ (op.bf : ℝ) ^ 2 - (op.af : ℝ) ^ 2 := by
          rw [fpReal_sub]; linarith
        have hdU : (op.bf : ℝ) ^ 2 - (op.af : ℝ) ^ 2 ≤ fpReal (sp.bf2U - sp.af2L) := by
          rw [fpReal_sub]; linarith
        have hm1 : fpReal (fpMulLo (sp.bf2L - sp.af2U) sL2) ≤ ((op.bf : ℝ) ^ 2 - (op.af : ℝ) ^ 2) * s ^ 2 :=
          le_trans (fpMulLo_le _ _) (mul_le_mul hdL hsL2_le hsL2_nn (le_trans hdL_nn hdL))
        have hm2 : ((op.bf : ℝ) ^ 2 - (op.af : ℝ) ^ 2) * s ^ 2 ≤ fpReal (fpMulHi (sp.bf2U - sp.af2L) sU2) :=
          le_trans (mul_le_mul hdU hsU2_ge (sq_nonneg s) (le_trans (le_trans hdL_nn hdL) hdU)) (le_fpMulHi _ _)
        simp only [fpReal_add]; exact ⟨by linarith, by linarith⟩
      · simp only [h1, ↓reduceIte] at hRe2L_pos_i ⊢
        by_cases h2 : sp.bf2U ≤ sp.af2L
        · simp only [h2, ↓reduceIte]
          have hdL_nn : 0 ≤ fpReal (sp.af2L - sp.bf2U) := fpReal_nonneg (sub_nonneg.mpr h2)
          have hdL : fpReal (sp.af2L - sp.bf2U) ≤ (op.af : ℝ) ^ 2 - (op.bf : ℝ) ^ 2 := by
            rw [fpReal_sub]; linarith
          have hdU : (op.af : ℝ) ^ 2 - (op.bf : ℝ) ^ 2 ≤ fpReal (sp.af2U - sp.bf2L) := by
            rw [fpReal_sub]; linarith
          have hm1 : ((op.af : ℝ) ^ 2 - (op.bf : ℝ) ^ 2) * s ^ 2 ≤ fpReal (fpMulHi (sp.af2U - sp.bf2L) sU2) :=
            le_trans (mul_le_mul hdU hsU2_ge (sq_nonneg s) (le_trans (le_trans hdL_nn hdL) hdU)) (le_fpMulHi _ _)
          have hm2 : fpReal (fpMulLo (sp.af2L - sp.bf2U) sL2) ≤ ((op.af : ℝ) ^ 2 - (op.bf : ℝ) ^ 2) * s ^ 2 :=
            le_trans (fpMulLo_le _ _) (mul_le_mul hdL hsL2_le hsL2_nn (le_trans hdL_nn hdL))
          simp only [fpReal_sub]; exact ⟨by linarith, by linarith⟩
        · simp only [h2, ↓reduceIte] at hRe2L_pos_i; omega
  have hReL_pos : 0 < fpReal ReL := fpReal_pos hReL_pos_i
  have hRe_sq_nn : 0 ≤ (op.af : ℝ) ^ 2 * c ^ 2 + (op.bf : ℝ) ^ 2 * s ^ 2 :=
    add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hReL_le_Re : fpReal ReL ≤ Re := by
    have hsq : fpReal ReL ^ 2 ≤ fpReal Re2L := by
      by_cases hsame : sp.sameAB = true
      · simp only [ReL, Re2L, hsame, ↓reduceIte, fpReal_scale]; norm_num
      · simp only [ReL, hsame, Bool.false_eq_true, ↓reduceIte]
        exact (fpSqrtLo_spec (le_of_lt hRe2L_pos_i)).2
    exact (Real.le_sqrt (le_of_lt hReL_pos) hRe_sq_nn).mpr (le_trans hsq hRe2_bounds.1)
  have hRe_pos : 0 < Re := lt_of_lt_of_le hReL_pos hReL_le_Re
  have hRe_le_ReU : Re ≤ fpReal ReU := by
    have hsp : 0 ≤ fpReal ReU ∧ fpReal Re2U ≤ fpReal ReU ^ 2 := by
      by_cases hsame : sp.sameAB = true
      · simp only [ReU, Re2U, hsame, ↓reduceIte, fpReal_scale]; norm_num
      · simp only [ReU, hsame, Bool.false_eq_true, ↓reduceIte]
        exact fpSqrtHi_spec (le_trans (le_of_lt hRe2L_pos_i) hRe2_le)
    exact Real.sqrt_le_iff.mpr ⟨hsp.1, le_trans hRe2_bounds.2 hsp.2⟩
  have hReU_nn : 0 ≤ fpReal ReU := le_trans (le_of_lt hRe_pos) hRe_le_ReU
  have hAL_pos : 0 < fpReal AL := fpReal_pos hAL_pos_i
  have hA_pos : 0 < A := lt_of_lt_of_le hAL_pos hAL_le_A
  have hRL_ge1 : (1 : ℝ) ≤ fpReal RL := by
    simp only [RL, fpReal_max, fpReal_scale]; exact le_max_left _ _
  have hBA_le_RL : B / A ≤ fpReal RL := by
    have h1 : B / A ≤ fpReal Bcap / fpReal AL := by
      rw [div_le_div_iff₀ hA_pos hAL_pos]
      exact mul_le_mul hB_le_Bcap hAL_le_A (le_of_lt hAL_pos) (le_trans hB_nn hB_le_Bcap)
    have h2 := le_fpDivHi Bcap AL hAL_pos_i
    simp only [RL, fpReal_max]; exact le_trans (le_trans h1 h2) (le_max_right _ _)
  have hba_nn : 0 ≤ (op.bf : ℝ) / (op.af : ℝ) := div_nonneg (le_of_lt hbf_pos) (le_of_lt haf_pos)
  have hbaU_ge : (op.bf : ℝ) / (op.af : ℝ) ≤ fpReal sp.baU := by
    have h := le_ratToHi (op.bf / op.af); rwa [Rat.cast_div] at h
  have hcpsi_ge : Re * ((op.bf : ℝ) / (op.af : ℝ)) * fpReal RL ≤ fpReal cpsi := by
    have h1 : Re * ((op.bf : ℝ) / (op.af : ℝ)) ≤ fpReal (fpMulHi ReU sp.baU) :=
      le_trans (mul_le_mul hRe_le_ReU hbaU_ge hba_nn hReU_nn) (le_fpMulHi ReU sp.baU)
    exact le_trans (mul_le_mul_of_nonneg_right h1 (le_trans zero_le_one hRL_ge1)) (le_fpMulHi _ RL)
  have hcpsi_nn : 0 ≤ fpReal cpsi :=
    le_trans (mul_nonneg (mul_nonneg (le_of_lt hRe_pos) hba_nn) (le_trans zero_le_one hRL_ge1)) hcpsi_ge
  have hzL_nn : 0 ≤ fpReal zL := by
    simp only [zL, fpReal_min]
    refine le_min hReU_nn ?_
    have h1 : 0 ≤ fpReal cpsi * fpReal sU / fpReal cL :=
      div_nonneg (mul_nonneg hcpsi_nn (le_trans (le_of_lt hs_pos) hs_le_sU)) (le_of_lt hcL_pos)
    have h2 : fpReal cpsi * fpReal sU / fpReal cL ≤ fpReal (fpMulHi cpsi sU) / fpReal cL :=
      div_le_div_of_nonneg_right (le_fpMulHi cpsi sU) (le_of_lt hcL_pos)
    exact le_trans (le_trans h1 h2) (le_fpDivHi _ cL hcL_pos_i)
  have hzL_ge : min Re (Re * ((op.bf : ℝ) / (op.af : ℝ)) * fpReal RL * s / c) ≤ fpReal zL := by
    simp only [zL, fpReal_min]
    refine le_min (le_trans (min_le_left _ _) hRe_le_ReU) ?_
    refine le_trans (min_le_right _ _) ?_
    have hnum : Re * ((op.bf : ℝ) / (op.af : ℝ)) * fpReal RL * s ≤ fpReal (fpMulHi cpsi sU) :=
      le_trans (mul_le_mul hcpsi_ge hs_le_sU (le_of_lt hs_pos) hcpsi_nn) (le_fpMulHi cpsi sU)
    have hnum_nn : 0 ≤ fpReal (fpMulHi cpsi sU) :=
      le_trans (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hRe_pos) hba_nn) (le_trans zero_le_one hRL_ge1)) (le_of_lt hs_pos)) hnum
    have hdiv : Re * ((op.bf : ℝ) / (op.af : ℝ)) * fpReal RL * s / c ≤ fpReal (fpMulHi cpsi sU) / fpReal cL := by
      rw [div_le_div_iff₀ hc_pos hcL_pos]
      exact mul_le_mul hnum hcL_le_c (le_of_lt hcL_pos) hnum_nn
    exact le_trans hdiv (le_fpDivHi _ cL hcL_pos_i)
  have hdiff2U : |(op.af : ℝ) ^ 2 - (op.bf : ℝ) ^ 2| ≤ fpReal sp.diff2U := by
    have h := le_ratToHi |op.af * op.af - op.bf * op.bf|
    rw [Rat.cast_abs, Rat.cast_sub, Rat.cast_mul, Rat.cast_mul, ← sq, ← sq] at h; exact h
  have hdiff2U' : |(op.bf : ℝ) ^ 2 - (op.af : ℝ) ^ 2| ≤ fpReal sp.diff2U := by
    rw [abs_sub_comm]; exact hdiff2U
  have hk0fU : (np.k : ℝ) / (op.bf : ℝ) ≤ fpReal sp.k0fU := by
    have h := le_ratToHi (np.k / op.bf); rwa [Rat.cast_div] at h
  have hk1fU : (np.k : ℝ) / (op.af : ℝ) ≤ fpReal sp.k1fU := by
    have h := le_ratToHi (np.k / op.af); rwa [Rat.cast_div] at h
  have hCeven_ge : 2 * (|(op.af : ℝ) ^ 2 - (op.bf : ℝ) ^ 2| + 2 * (op.af : ℝ) * Re) +
      4 * ((np.k : ℝ) / (op.bf : ℝ)) * (Re * ((op.bf : ℝ) / (op.af : ℝ)) * fpReal RL) ≤ fpReal Ceven := by
    have h1 : (op.af : ℝ) * Re ≤ fpReal (fpMulHi sp.afU ReU) :=
      le_trans (mul_le_mul (le_ratToHi op.af) hRe_le_ReU (le_of_lt hRe_pos) (le_trans (le_of_lt haf_pos) (le_ratToHi op.af))) (le_fpMulHi sp.afU ReU)
    have h2 : ((np.k : ℝ) / (op.bf : ℝ)) * (Re * ((op.bf : ℝ) / (op.af : ℝ)) * fpReal RL) ≤ fpReal (fpMulHi sp.k0fU cpsi) :=
      le_trans (mul_le_mul hk0fU hcpsi_ge
        (mul_nonneg (mul_nonneg (le_of_lt hRe_pos) hba_nn) (le_trans zero_le_one hRL_ge1))
        (le_trans (div_nonneg (le_of_lt hk_pos) (le_of_lt hbf_pos)) hk0fU)) (le_fpMulHi sp.k0fU cpsi)
    simp only [Ceven, fpReal_add, fpReal_two_mul, fpReal_four_mul]; linarith
  have hCodd_ge : 2 * (|(op.bf : ℝ) ^ 2 - (op.af : ℝ) ^ 2| * s + 2 * (op.bf : ℝ) * (Re * ((op.bf : ℝ) / (op.af : ℝ)) * fpReal RL)) +
      4 * ((np.k : ℝ) / (op.af : ℝ)) * Re ≤ fpReal Codd := by
    have h1 : |(op.bf : ℝ) ^ 2 - (op.af : ℝ) ^ 2| * s ≤ fpReal (fpMulHi sp.diff2U sU) :=
      le_trans (mul_le_mul hdiff2U' hs_le_sU (le_of_lt hs_pos) (le_trans (abs_nonneg _) hdiff2U')) (le_fpMulHi sp.diff2U sU)
    have h2 : (op.bf : ℝ) * (Re * ((op.bf : ℝ) / (op.af : ℝ)) * fpReal RL) ≤ fpReal (fpMulHi sp.bfU cpsi) :=
      le_trans (mul_le_mul (le_ratToHi op.bf) hcpsi_ge
        (mul_nonneg (mul_nonneg (le_of_lt hRe_pos) hba_nn) (le_trans zero_le_one hRL_ge1))
        (le_trans (le_of_lt hbf_pos) (le_ratToHi op.bf))) (le_fpMulHi sp.bfU cpsi)
    have h3 : ((np.k : ℝ) / (op.af : ℝ)) * Re ≤ fpReal (fpMulHi sp.k1fU ReU) :=
      le_trans (mul_le_mul hk1fU hRe_le_ReU (le_of_lt hRe_pos)
        (le_trans (div_nonneg (le_of_lt hk_pos) (le_of_lt haf_pos)) hk1fU)) (le_fpMulHi sp.k1fU ReU)
    simp only [Codd, fpReal_add, fpReal_two_mul, fpReal_four_mul]; linarith
  have hCtorq_ge : 2 * (Re ^ 2 + (op.bf : ℝ) ^ 2 + 2 * (op.bf : ℝ) * fpReal zL) / c ≤ fpReal Ctorq := by
    have hRe_sq : Re ^ 2 ≤ fpReal Re2U := by rw [Real.sq_sqrt hRe_sq_nn]; exact hRe2_bounds.2
    have hbz : (op.bf : ℝ) * fpReal zL ≤ fpReal (fpMulHi sp.bfU zL) :=
      le_trans (mul_le_mul_of_nonneg_right (le_ratToHi op.bf) hzL_nn) (le_fpMulHi sp.bfU zL)
    have hnum : 2 * (Re ^ 2 + (op.bf : ℝ) ^ 2 + 2 * (op.bf : ℝ) * fpReal zL) ≤
        fpReal (2 * (Re2U + sp.bf2U + 2 * fpMulHi sp.bfU zL)) := by
      simp only [fpReal_two_mul, fpReal_add]; linarith
    have hnum_nn : 0 ≤ fpReal (2 * (Re2U + sp.bf2U + 2 * fpMulHi sp.bfU zL)) :=
      le_trans (mul_nonneg (by norm_num) (add_nonneg (add_nonneg (sq_nonneg Re) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hbf_pos)) hzL_nn))) hnum
    have hdiv : 2 * (Re ^ 2 + (op.bf : ℝ) ^ 2 + 2 * (op.bf : ℝ) * fpReal zL) / c ≤
        fpReal (2 * (Re2U + sp.bf2U + 2 * fpMulHi sp.bfU zL)) / fpReal cL := by
      rw [div_le_div_iff₀ hc_pos hcL_pos]
      exact mul_le_mul hnum hcL_le_c (le_of_lt hcL_pos) hnum_nn
    exact le_trans hdiv (le_fpDivHi _ cL hcL_pos_i)
  have hHr_ge : r * Re + ((cp.gam : ℝ) / (2 * Re)) * (fpReal CL / fpReal sigL) ^ 2 * s ^ 2 ≤ Hr := by
    set ac_bs := acL + bsL
    set xStarL := fpDivLo (fpMulLo bsL sp.qL) ac_bs
    set xStarU := fpDivHi (fpMulHi bsL sp.qL) ac_bs
    set H2Min : Int :=
      if xStarU ≤ lo then fpMulLo acL (fpMulLo lo lo) + fpMulLo bsL (fpMulLo (sp.qL - lo) (sp.qL - lo))
      else if hi ≤ xStarL then fpMulLo acL (fpMulLo hi hi) + fpMulLo bsL (fpMulLo (sp.qL - hi) (sp.qL - hi))
      else fpDivLo (fpMulLo (fpMulLo acL bsL) (fpMulLo sp.qL sp.qL)) ac_bs
    set req : Int := fpMulHi rU ReU + fpMulHi (fpMulHi (fpDivHi sp.gamU (2 * ReL)) (fpMulHi WL WL)) (fpMulHi sU sU)
    have hac_pos : 0 < fpReal acL := fpReal_pos hacL_pos_i
    have hbs_pos : 0 < fpReal bsL := fpReal_pos hbsL_pos_i
    have hac_le : fpReal acL ≤ (op.af : ℝ) ^ 2 * c ^ 2 := by
      have hc2 : fpReal (fpMulLo cL cL) ≤ c ^ 2 :=
        le_trans (fpMulLo_le cL cL) (by rw [sq]; exact mul_le_mul hcL_le_c hcL_le_c (le_of_lt hcL_pos) (le_of_lt hc_pos))
      have hc2_nn : 0 ≤ fpReal (fpMulLo cL cL) := fpReal_nonneg (fpMulLo_nonneg (le_of_lt hcL_pos_i) (le_of_lt hcL_pos_i))
      exact le_trans (fpMulLo_le sp.af2L _) (mul_le_mul haf2L_le hc2 hc2_nn (sq_nonneg _))
    have hbs_le : fpReal bsL ≤ (op.bf : ℝ) ^ 2 * s ^ 2 := by
      have hs2 : fpReal (fpMulLo sL sL) ≤ s ^ 2 :=
        le_trans (fpMulLo_le sL sL) (by rw [sq]; exact mul_le_mul hsL_le_s hsL_le_s (le_of_lt hsL_pos) (le_of_lt hs_pos))
      have hs2_nn : 0 ≤ fpReal (fpMulLo sL sL) := fpReal_nonneg (fpMulLo_nonneg (le_of_lt hsL_pos_i) (le_of_lt hsL_pos_i))
      exact le_trans (fpMulLo_le sp.bf2L _) (mul_le_mul hbf2L_le hs2 hs2_nn (sq_nonneg _))
    have hH2_le : fpReal H2Min ≤ (op.af : ℝ) ^ 2 * c ^ 2 * A ^ 2 + (op.bf : ℝ) ^ 2 * s ^ 2 * B ^ 2 := by
      have hqL_le : fpReal sp.qL ≤ (np.q : ℝ) := ratToLo_le np.q
      have hqL_ge_A' : A' ≤ fpReal sp.qL := le_trans hA'_le_hi (fpReal_le hhi_qL)
      have hstep_AB : fpReal acL * A' ^ 2 + fpReal bsL * (fpReal sp.qL - A') ^ 2 ≤
          (op.af : ℝ) ^ 2 * c ^ 2 * A ^ 2 + (op.bf : ℝ) ^ 2 * s ^ 2 * B ^ 2 := by
        have h1 : fpReal acL * A' ^ 2 ≤ (op.af : ℝ) ^ 2 * c ^ 2 * A ^ 2 :=
          mul_le_mul hac_le (pow_le_pow_left₀ hA'_nn hA'_le_A 2) (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        have h2 : fpReal bsL * (fpReal sp.qL - A') ^ 2 ≤ (op.bf : ℝ) ^ 2 * s ^ 2 * B ^ 2 :=
          mul_le_mul hbs_le (pow_le_pow_left₀ (by linarith) (by linarith : fpReal sp.qL - A' ≤ B) 2)
            (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        linarith
      have hac_bs_pos : 0 < ac_bs := by omega
      have hac_bs_r : fpReal ac_bs = fpReal acL + fpReal bsL := fpReal_add acL bsL
      have hstep_H2 : fpReal H2Min ≤ fpReal acL * A' ^ 2 + fpReal bsL * (fpReal sp.qL - A') ^ 2 := by
        simp only [H2Min]
        split_ifs with hx1 hx2
        · have hxs : fpReal bsL * fpReal sp.qL / (fpReal acL + fpReal bsL) ≤ fpReal lo := by
            have h1 : fpReal bsL * fpReal sp.qL / (fpReal acL + fpReal bsL) ≤ fpReal (fpMulHi bsL sp.qL) / fpReal ac_bs := by
              rw [hac_bs_r]; exact div_le_div_of_nonneg_right (le_fpMulHi bsL sp.qL) (by linarith)
            exact le_trans (le_trans h1 (le_fpDivHi _ ac_bs hac_bs_pos)) (fpReal_le hx1)
          have hq := quad_lb_left hac_pos hbs_pos hxs hlo_le_A'
          have hlo2 : fpReal (fpMulLo lo lo) ≤ fpReal lo ^ 2 := by rw [sq]; exact fpMulLo_le lo lo
          have hql2 : fpReal (fpMulLo (sp.qL - lo) (sp.qL - lo)) ≤ (fpReal sp.qL - fpReal lo) ^ 2 := by
            rw [sq, ← fpReal_sub]; exact fpMulLo_le _ _
          have ht1 : fpReal (fpMulLo acL (fpMulLo lo lo)) ≤ fpReal acL * fpReal lo ^ 2 :=
            le_trans (fpMulLo_le _ _) (mul_le_mul_of_nonneg_left hlo2 (le_of_lt hac_pos))
          have ht2 : fpReal (fpMulLo bsL (fpMulLo (sp.qL - lo) (sp.qL - lo))) ≤ fpReal bsL * (fpReal sp.qL - fpReal lo) ^ 2 :=
            le_trans (fpMulLo_le _ _) (mul_le_mul_of_nonneg_left hql2 (le_of_lt hbs_pos))
          rw [fpReal_add]; linarith
        · have hxs : fpReal hi ≤ fpReal bsL * fpReal sp.qL / (fpReal acL + fpReal bsL) := by
            have h1 : fpReal (fpMulLo bsL sp.qL) / fpReal ac_bs ≤ fpReal bsL * fpReal sp.qL / (fpReal acL + fpReal bsL) := by
              rw [hac_bs_r]; exact div_le_div_of_nonneg_right (fpMulLo_le bsL sp.qL) (by linarith)
            exact le_trans (fpReal_le hx2) (le_trans (fpDivLo_le _ ac_bs hac_bs_pos) h1)
          have hq := quad_lb_right hac_pos hbs_pos hxs hA'_le_hi
          have hhi2 : fpReal (fpMulLo hi hi) ≤ fpReal hi ^ 2 := by rw [sq]; exact fpMulLo_le hi hi
          have hqh2 : fpReal (fpMulLo (sp.qL - hi) (sp.qL - hi)) ≤ (fpReal sp.qL - fpReal hi) ^ 2 := by
            rw [sq, ← fpReal_sub]; exact fpMulLo_le _ _
          have ht1 : fpReal (fpMulLo acL (fpMulLo hi hi)) ≤ fpReal acL * fpReal hi ^ 2 :=
            le_trans (fpMulLo_le _ _) (mul_le_mul_of_nonneg_left hhi2 (le_of_lt hac_pos))
          have ht2 : fpReal (fpMulLo bsL (fpMulLo (sp.qL - hi) (sp.qL - hi))) ≤ fpReal bsL * (fpReal sp.qL - fpReal hi) ^ 2 :=
            le_trans (fpMulLo_le _ _) (mul_le_mul_of_nonneg_left hqh2 (le_of_lt hbs_pos))
          rw [fpReal_add]; linarith
        · have hq := quad_lb_global (x := A') (q := fpReal sp.qL) hac_pos hbs_pos
          have hab_m : fpReal (fpMulLo acL bsL) ≤ fpReal acL * fpReal bsL := fpMulLo_le acL bsL
          have hq2_m : fpReal (fpMulLo sp.qL sp.qL) ≤ fpReal sp.qL ^ 2 := by rw [sq]; exact fpMulLo_le sp.qL sp.qL
          have hq2_nn : 0 ≤ fpReal (fpMulLo sp.qL sp.qL) := fpReal_nonneg (fpMulLo_nonneg hqL_nn hqL_nn)
          have hnum : fpReal (fpMulLo (fpMulLo acL bsL) (fpMulLo sp.qL sp.qL)) ≤ fpReal acL * fpReal bsL * fpReal sp.qL ^ 2 :=
            le_trans (fpMulLo_le _ _) (mul_le_mul hab_m hq2_m hq2_nn (mul_nonneg (le_of_lt hac_pos) (le_of_lt hbs_pos)))
          have hdiv : fpReal (fpDivLo (fpMulLo (fpMulLo acL bsL) (fpMulLo sp.qL sp.qL)) ac_bs) ≤
              fpReal acL * fpReal bsL * fpReal sp.qL ^ 2 / (fpReal acL + fpReal bsL) := by
            refine le_trans (fpDivLo_le _ ac_bs hac_bs_pos) ?_
            rw [hac_bs_r]; exact div_le_div_of_nonneg_right hnum (by linarith)
          exact le_trans hdiv hq
      exact le_trans hstep_H2 hstep_AB
    have hreq_le : r * Re + ((cp.gam : ℝ) / (2 * Re)) * (fpReal CL / fpReal sigL) ^ 2 * s ^ 2 ≤ fpReal req := by
      have h1 : r * Re ≤ fpReal (fpMulHi rU ReU) :=
        le_trans (mul_le_mul hrU hRe_le_ReU (le_of_lt hRe_pos) (le_trans hr_nn hrU)) (le_fpMulHi rU ReU)
      have hgam_div : (cp.gam : ℝ) / (2 * Re) ≤ fpReal (fpDivHi sp.gamU (2 * ReL)) := by
        have hd1 : (cp.gam : ℝ) / (2 * Re) ≤ fpReal sp.gamU / fpReal (2 * ReL) := by
          rw [fpReal_two_mul, div_le_div_iff₀ (mul_pos (by norm_num) hRe_pos) (mul_pos (by norm_num) hReL_pos)]
          exact mul_le_mul (le_ratToHi cp.gam) (mul_le_mul_of_nonneg_left hReL_le_Re (by norm_num))
            (mul_nonneg (by norm_num) (le_of_lt hReL_pos)) (le_trans (le_of_lt hgam_pos) (le_ratToHi cp.gam))
        exact le_trans hd1 (le_fpDivHi sp.gamU (2 * ReL) (by omega))
      have hWL_ge : fpReal CL / fpReal sigL ≤ fpReal WL := le_fpDivHi CL sigL hsigL_pos_i
      have hCL_nn : 0 ≤ fpReal CL := by
        have hCe0 : 0 ≤ 2 * (|(op.af : ℝ) ^ 2 - (op.bf : ℝ) ^ 2| + 2 * (op.af : ℝ) * Re) +
            4 * ((np.k : ℝ) / (op.bf : ℝ)) * (Re * ((op.bf : ℝ) / (op.af : ℝ)) * fpReal RL) :=
          add_nonneg (mul_nonneg (by norm_num) (add_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt haf_pos)) (le_of_lt hRe_pos))))
            (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (le_of_lt hk_pos) (le_of_lt hbf_pos)))
              (mul_nonneg (mul_nonneg (le_of_lt hRe_pos) hba_nn) (le_trans zero_le_one hRL_ge1)))
        have hCt0 : 0 ≤ 2 * (Re ^ 2 + (op.bf : ℝ) ^ 2 + 2 * (op.bf : ℝ) * fpReal zL) / c :=
          div_nonneg (mul_nonneg (by norm_num) (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
            (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hbf_pos)) hzL_nn))) (le_of_lt hc_pos)
        have hCL_cast : fpReal CL = max (fpReal Ceven) (fpReal Codd) + fpReal Ctorq := by
          simp only [CL, fpReal_add, fpReal_max]
        linarith [le_max_left (fpReal Ceven) (fpReal Codd), hCeven_ge, hCtorq_ge]
      have hWL_nn : 0 ≤ fpReal CL / fpReal sigL := div_nonneg hCL_nn (le_of_lt hsigL_pos)
      have hWL2_ge : (fpReal CL / fpReal sigL) ^ 2 ≤ fpReal (fpMulHi WL WL) :=
        le_trans (by rw [sq]; exact mul_le_mul hWL_ge hWL_ge hWL_nn (le_trans hWL_nn hWL_ge)) (le_fpMulHi WL WL)
      have hprod1 : ((cp.gam : ℝ) / (2 * Re)) * (fpReal CL / fpReal sigL) ^ 2 ≤
          fpReal (fpMulHi (fpDivHi sp.gamU (2 * ReL)) (fpMulHi WL WL)) :=
        le_trans (mul_le_mul hgam_div hWL2_ge (sq_nonneg _)
          (le_trans (div_nonneg (le_of_lt hgam_pos) (mul_nonneg (by norm_num) (le_of_lt hRe_pos))) hgam_div))
          (le_fpMulHi _ _)
      have hprod2 : ((cp.gam : ℝ) / (2 * Re)) * (fpReal CL / fpReal sigL) ^ 2 * s ^ 2 ≤
          fpReal (fpMulHi (fpMulHi (fpDivHi sp.gamU (2 * ReL)) (fpMulHi WL WL)) (fpMulHi sU sU)) :=
        le_trans (mul_le_mul hprod1 hsU2_ge (sq_nonneg s)
          (le_trans (mul_nonneg (div_nonneg (le_of_lt hgam_pos) (mul_nonneg (by norm_num) (le_of_lt hRe_pos))) (sq_nonneg _)) hprod1))
          (le_fpMulHi _ _)
      simp only [req, fpReal_add]; linarith
    have hreq_nn : 0 ≤ r * Re + ((cp.gam : ℝ) / (2 * Re)) * (fpReal CL / fpReal sigL) ^ 2 * s ^ 2 :=
      add_nonneg (mul_nonneg hr_nn (le_of_lt hRe_pos))
        (mul_nonneg (mul_nonneg (div_nonneg (le_of_lt hgam_pos) (mul_nonneg (by norm_num) (le_of_lt hRe_pos))) (sq_nonneg _)) (sq_nonneg s))
    have hreq_sq : (r * Re + ((cp.gam : ℝ) / (2 * Re)) * (fpReal CL / fpReal sigL) ^ 2 * s ^ 2) ^ 2 ≤ fpReal H2Min :=
      le_trans (pow_le_pow_left₀ hreq_nn hreq_le 2)
        (le_trans (by rw [sq]; exact le_fpMulHi req req) (fpReal_le hreq_chk))
    have hHr2_nn : 0 ≤ (op.af : ℝ) ^ 2 * c ^ 2 * A ^ 2 + (op.bf : ℝ) ^ 2 * s ^ 2 * B ^ 2 :=
      add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    exact (Real.le_sqrt hreq_nn hHr2_nn).mpr (le_trans hreq_sq hH2_le)
  refine ⟨fpReal CL, fpReal sigL, fpReal RL, fpReal zL, fpReal cL,
    hsigL_pos, hsigL_le, le_trans (le_ratToHi cp.Cmin) (fpReal_le hCmin_le),
    hcL_pos, hcL_le_c, hRL_ge1, hBA_le_RL, hA_pos,
    hzL_nn, hzL_ge, ?_, ?_, hHr_ge⟩
  · have hCL_cast : fpReal CL = max (fpReal Ceven) (fpReal Codd) + fpReal Ctorq := by
      simp only [CL, fpReal_add, fpReal_max]
    rw [hCL_cast]; linarith [le_max_left (fpReal Ceven) (fpReal Codd)]
  · have hCL_cast : fpReal CL = max (fpReal Ceven) (fpReal Codd) + fpReal Ctorq := by
      simp only [CL, fpReal_add, fpReal_max]
    rw [hCL_cast]; linarith [le_max_right (fpReal Ceven) (fpReal Codd)]

set_option maxHeartbeats 400000 in
private lemma checkStrayLeafFP_sound {np : NearParams} {cp : CaseParams} {op : OrientParams}
    (haf_pos : (0 : ℝ) < (op.af : ℝ)) (hbf_pos : (0 : ℝ) < (op.bf : ℝ))
    (hpyth : (op.af : ℝ) ^ 2 + (op.bf : ℝ) ^ 2 = 2)
    (hk_pos : (0 : ℝ) < (np.k : ℝ)) (hgam_pos : (0 : ℝ) < (cp.gam : ℝ))
    (h2M_le_mu : 2 * (np.M : ℝ) ≤ (np.mu : ℝ))
    (h3M : 3 * (np.M : ℝ) ≤ 1)
    (hMf_Mot_q : (op.Mf : ℝ) + (op.Mot : ℝ) ≤ (np.q : ℝ))
    (halpha_nn : (0 : ℝ) ≤ (np.alpha : ℝ))
    {p r A B Xmax Xopp : ℝ}
    (hp_lo : (np.h : ℝ) - (np.alpha : ℝ) ≤ p)
    (hp_hi : p ≤ Real.pi / 4)
    (h2a_lt_h : 2 * (np.alpha : ℝ) < (np.h : ℝ))
    (hr_nn : 0 ≤ r)
    (hSadj : r * (Real.cos p + Real.sin p) ≤ 2 * (cp.SadjC : ℝ) - (np.q : ℝ))
    (hrc_Mf : r * Real.cos p ≤ (op.Mf : ℝ))
    (hrs_Mot : r * Real.sin p ≤ (op.Mot : ℝ))
    (hXmax_ge : r * Real.cos p ≤ Xmax) (hXmax_le : Xmax ≤ (np.M : ℝ))
    (hXopp_ge : (np.m3 : ℝ) ≤ Xopp)
    (hX_oc : Xmax * ((np.mu : ℝ) - Xmax) ≤ Xopp * (1 - Xmax - Xopp) + (np.epsOpp : ℝ))
    (hB_sum : B ≤ 1 - Xmax - Xopp + (np.etaTorq : ℝ))
    (hA_lo : r * Real.cos p ≤ A) (hA_hi1 : A ≤ (op.SfHi : ℝ)) (hA_hi2 : A ≤ 2 * (op.Mf : ℝ) - r * Real.cos p)
    (hB_lo : r * Real.sin p ≤ B) (hB_hi1 : B ≤ (op.SoHi : ℝ) + (np.etaTorq : ℝ)) (hB_hi2 : B ≤ 2 * (op.Mot : ℝ) - r * Real.sin p)
    (hAB_q : (np.q : ℝ) ≤ A + B)
    (_haf2L_nn : 0 ≤ (mkStrayFP np cp op).af2L)
    (_hbf2L_nn : 0 ≤ (mkStrayFP np cp op).bf2L)
    (hm3L_nn : 0 ≤ (mkStrayFP np cp op).m3L)
    (hqL_nn : 0 ≤ (mkStrayFP np cp op).qL)
    {pL pU rL rU : Int} {tag : UInt8}
    (hpL : fpReal pL ≤ p) (hpU : p ≤ fpReal pU)
    (hrL : fpReal rL ≤ r) (hrU : r ≤ fpReal rU)
    (hpU_pi2 : fpReal pU ≤ Real.pi / 2)
    (hchk : checkStrayLeafFP (mkStrayFP np cp op) tag pL pU rL rU = true) :
    let c := Real.cos p
    let s := Real.sin p
    let Re := Real.sqrt ((op.af : ℝ) ^ 2 * c ^ 2 + (op.bf : ℝ) ^ 2 * s ^ 2)
    let Hr := Real.sqrt ((op.af : ℝ) ^ 2 * c ^ 2 * A ^ 2 + (op.bf : ℝ) ^ 2 * s ^ 2 * B ^ 2)
    ∃ (CL sigL RL zL cL : ℝ),
      0 < sigL ∧ sigL ≤ Real.sin (2 * (p - (np.alpha : ℝ))) ∧
      (cp.Cmin : ℝ) ≤ CL ∧
      0 < cL ∧ cL ≤ c ∧
      1 ≤ RL ∧ B / A ≤ RL ∧ 0 < A ∧
      0 ≤ zL ∧ min Re (Re * ((op.bf : ℝ) / (op.af : ℝ)) * RL * s / c) ≤ zL ∧
      2 * (|(op.af : ℝ) ^ 2 - (op.bf : ℝ) ^ 2| + 2 * (op.af : ℝ) * Re) +
        4 * ((np.k : ℝ) / (op.bf : ℝ)) * (Re * ((op.bf : ℝ) / (op.af : ℝ)) * RL) +
        2 * (Re ^ 2 + (op.bf : ℝ) ^ 2 + 2 * (op.bf : ℝ) * zL) / c ≤ CL ∧
      2 * (|(op.bf : ℝ) ^ 2 - (op.af : ℝ) ^ 2| * s + 2 * (op.bf : ℝ) * (Re * ((op.bf : ℝ) / (op.af : ℝ)) * RL)) +
        4 * ((np.k : ℝ) / (op.af : ℝ)) * Re +
        2 * (Re ^ 2 + (op.bf : ℝ) ^ 2 + 2 * (op.bf : ℝ) * zL) / c ≤ CL ∧
      r * Re + ((cp.gam : ℝ) / (2 * Re)) * (CL / sigL) ^ 2 * s ^ 2 ≤ Hr := by
  set sp := mkStrayFP np cp op
  have hsp_alphaU : (np.alpha : ℝ) ≤ fpReal sp.alphaU := le_ratToHi np.alpha
  have hsp_SadjMaxU : 2 * (cp.SadjC : ℝ) - (np.q : ℝ) ≤ fpReal sp.SadjMaxU := by
    have h1 := le_ratToHi (2 * cp.SadjC - np.q)
    have h1c : ((2 * cp.SadjC - np.q : Rat) : ℝ) = 2 * (cp.SadjC : ℝ) - (np.q : ℝ) := by push_cast; ring
    rw [h1c] at h1; exact h1
  have hsp_MfU : (op.Mf : ℝ) ≤ fpReal sp.MfU := le_ratToHi op.Mf
  have hsp_MotU : (op.Mot : ℝ) ≤ fpReal sp.MotU := le_ratToHi op.Mot
  have hsp_muL : fpReal sp.muL ≤ (np.mu : ℝ) := ratToLo_le np.mu
  have hsp_epsU : (np.epsOpp : ℝ) ≤ fpReal sp.epsU := le_ratToHi np.epsOpp
  have hsp_m3L : fpReal sp.m3L ≤ (np.m3 : ℝ) := ratToLo_le np.m3
  have hsp_SoHiU : (op.SoHi : ℝ) ≤ fpReal sp.SoHiU := le_ratToHi op.SoHi
  have hsp_SfHiU : (op.SfHi : ℝ) ≤ fpReal sp.SfHiU := le_ratToHi op.SfHi
  have hsp_etaU : (np.etaTorq : ℝ) ≤ fpReal sp.etaU := le_ratToHi np.etaTorq
  have hsp_qL : fpReal sp.qL ≤ (np.q : ℝ) := ratToLo_le np.q
  have hsp_qU : (np.q : ℝ) ≤ fpReal sp.qU := le_ratToHi np.q
  unfold checkStrayLeafFP at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hchk
  obtain ⟨hpL_nn, hpU_nn, hrL_nn_i, hsigArg_nn, hsL_pos_i, hcL_pos_i, hsigL_pos_i, hchk⟩ := hchk
  set sL := fpSinLo pL; set sU := fpSinHi pU; set cL := fpCosLo pU
  set sigArg := 2 * (pL - sp.alphaU); set sigL := fpSinLo sigArg
  set c := Real.cos p; set s := Real.sin p
  have hp_nn : 0 ≤ p := by linarith
  have hsL_pos : 0 < fpReal sL := fpReal_pos hsL_pos_i
  have hcL_pos : 0 < fpReal cL := fpReal_pos hcL_pos_i
  have hsL_le_s : fpReal sL ≤ s :=
    le_trans (fpSinLo_le hpL_nn)
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [fpReal_nonneg hpL_nn, Real.pi_pos]) (by linarith [Real.pi_pos]) hpL)
  have hs_le_sU : s ≤ fpReal sU :=
    le_trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hpU_pi2 hpU) (sin_le_fpSinHi hpU_nn)
  have hcL_le_c : fpReal cL ≤ c :=
    le_trans (fpCosLo_le hpU_nn)
      (Real.cos_le_cos_of_nonneg_of_le_pi hp_nn (by linarith [Real.pi_pos]) hpU)
  have hsigL_le : fpReal sigL ≤ Real.sin (2 * (p - (np.alpha : ℝ))) := by
    have harg_le : fpReal sigArg ≤ 2 * (p - (np.alpha : ℝ)) := by
      simp only [sigArg, fpReal_two_mul, fpReal_sub]
      linarith [hsp_alphaU]
    have hpi : 2 * (p - (np.alpha : ℝ)) ≤ Real.pi / 2 := by linarith
    exact le_trans (fpSinLo_le hsigArg_nn)
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [fpReal_nonneg hsigArg_nn, Real.pi_pos]) hpi harg_le)
  have hs_pos : 0 < s := lt_of_lt_of_le hsL_pos hsL_le_s
  have hc_pos : 0 < c := lt_of_lt_of_le hcL_pos hcL_le_c
  by_cases ht1 : tag == 1
  · simp only [ht1, ↓reduceIte, decide_eq_true_eq] at hchk
    have h2 : fpReal (fpMulLo rL (cL + sL)) ≤ r * (c + s) := by
      calc fpReal (fpMulLo rL (cL + sL)) ≤ fpReal rL * (fpReal cL + fpReal sL) := by
            rw [← fpReal_add]; exact fpMulLo_le rL (cL + sL)
        _ ≤ r * (c + s) := mul_le_mul hrL (by linarith) (by linarith) hr_nn
    have hlt := fpReal_lt hchk; linarith [hsp_SadjMaxU]
  · simp only [ht1, Bool.false_eq_true, ↓reduceIte] at hchk
    set rcL := fpMulLo rL cL
    set rsL := fpMulLo rL sL
    have hrcL_le : fpReal rcL ≤ r * c :=
      le_trans (fpMulLo_le rL cL) (mul_le_mul hrL hcL_le_c (le_of_lt hcL_pos) hr_nn)
    have hrsL_le : fpReal rsL ≤ r * s :=
      le_trans (fpMulLo_le rL sL) (mul_le_mul hrL hsL_le_s (le_of_lt hsL_pos) hr_nn)
    have hrcL_nn : 0 ≤ fpReal rcL := fpReal_nonneg (fpMulLo_nonneg hrL_nn_i (le_of_lt hcL_pos_i))
    by_cases ht2 : tag == 2
    · simp only [ht2, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with h | h
      · have hlt := fpReal_lt h; linarith [hsp_MfU]
      · have hlt := fpReal_lt h; linarith [hsp_MotU]
    · simp only [ht2, Bool.false_eq_true, ↓reduceIte] at hchk
      set rhsOc := fpMulLo rcL (sp.muL - rcL) - sp.epsU
      have hrhsOc_le : fpReal rhsOc ≤ Xopp * (1 - Xmax - Xopp) := by
        have hw0_le_X : fpReal rcL ≤ Xmax := le_trans hrcL_le hXmax_ge
        have hmono : fpReal rcL * ((np.mu : ℝ) - fpReal rcL) ≤ Xmax * ((np.mu : ℝ) - Xmax) := by
          have h1 : 0 ≤ (Xmax - fpReal rcL) * ((np.mu : ℝ) - Xmax - fpReal rcL) :=
            mul_nonneg (by linarith) (by linarith [h2M_le_mu, hXmax_le])
          linarith
        have hmu_le : fpReal rcL * (fpReal sp.muL - fpReal rcL) ≤ fpReal rcL * ((np.mu : ℝ) - fpReal rcL) :=
          mul_le_mul_of_nonneg_left (by linarith [hsp_muL]) hrcL_nn
        have hm := fpMulLo_le rcL (sp.muL - rcL)
        rw [fpReal_sub] at hm
        simp only [rhsOc, fpReal_sub]; linarith [hsp_epsU]
      by_cases ht3 : tag == 3
      · simp only [ht3, ↓reduceIte, decide_eq_true_eq] at hchk
        have hlt := fpReal_lt hchk
        rw [fpReal_four_mul] at hlt
        have hquad : 4 * (Xopp * (1 - Xmax - Xopp)) ≤ (1 - Xmax) ^ 2 := by nlinarith [sq_nonneg (1 - Xmax - 2 * Xopp)]
        have h1m : 1 - Xmax ≤ 1 - fpReal rcL := by linarith [le_trans hrcL_le hXmax_ge]
        have h1m_nn : 0 ≤ 1 - Xmax := by
          have hM_nn : 0 ≤ (np.M : ℝ) := le_trans (le_trans hrcL_nn (le_trans hrcL_le hXmax_ge)) hXmax_le
          linarith [hXmax_le, h3M, hM_nn]
        have hsq : (1 - Xmax) ^ 2 ≤ fpReal (fpMulHi (fpScale - rcL) (fpScale - rcL)) := by
          have hsq1 : (1 - Xmax) ^ 2 ≤ (1 - fpReal rcL) ^ 2 := pow_le_pow_left₀ h1m_nn h1m 2
          have hsq2 := le_fpMulHi (fpScale - rcL) (fpScale - rcL)
          simp only [fpReal_sub, fpReal_scale] at hsq2
          linarith [sq (1 - fpReal rcL)]
        linarith
      · simp only [ht3, Bool.false_eq_true, ↓reduceIte] at hchk
        set x2Lo : Int := strayX2Lo sp rcL rhsOc
        have hx2Lo_le : fpReal x2Lo ≤ Xopp := by
          simp only [x2Lo, strayX2Lo]
          split_ifs with h1 h2
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
            set cand := (fpScale - rcL - fpSqrtHi (fpMulHi (fpScale - rcL) (fpScale - rcL) - 4 * rhsOc)) / 2
            by_contra hlt_opp
            push Not at hlt_opp
            have hcand_half : fpReal cand ≤ (1 - fpReal rcL) / 2 := by
              have h := fpReal_le h2.1.2
              have hd := fpDivConstLo_le (fpScale - rcL) 2 (by decide)
              simp only [fpReal_sub, fpReal_scale, Int.cast_ofNat] at hd
              linarith
            have hcand_quad : fpReal cand * (1 - fpReal rcL - fpReal cand) ≤ fpReal rhsOc := by
              have hm := le_fpMulHi cand (fpScale - rcL - cand)
              simp only [fpReal_sub, fpReal_scale] at hm
              exact le_trans hm (fpReal_le h2.2)
            have hmono_x : Xopp * (1 - Xmax - Xopp) ≤ Xopp * (1 - fpReal rcL - Xopp) := by
              have hXopp_nn : 0 ≤ Xopp := le_trans (le_trans (fpReal_nonneg hm3L_nn) hsp_m3L) hXopp_ge
              have : 1 - Xmax - Xopp ≤ 1 - fpReal rcL - Xopp := by linarith [le_trans hrcL_le hXmax_ge]
              exact mul_le_mul_of_nonneg_left this hXopp_nn
            have hstrict : Xopp * (1 - fpReal rcL - Xopp) < fpReal cand * (1 - fpReal rcL - fpReal cand) := by
              have h1 : 0 < fpReal cand - Xopp := by linarith only [hlt_opp]
              have h2 : 0 < 1 - fpReal rcL - fpReal cand - Xopp := by linarith only [hcand_half, hlt_opp]
              have h3 : 0 < (fpReal cand - Xopp) * (1 - fpReal rcL - fpReal cand - Xopp) := mul_pos h1 h2
              have h4 : fpReal cand * (1 - fpReal rcL - fpReal cand) - Xopp * (1 - fpReal rcL - Xopp) =
                  (fpReal cand - Xopp) * (1 - fpReal rcL - fpReal cand - Xopp) := by ring
              linarith only [h3, h4]
            linarith
          · exact le_trans hsp_m3L hXopp_ge
          · exact le_trans hsp_m3L hXopp_ge
        set Bcap : Int := min (sp.SoHiU + sp.etaU) (min (2 * sp.MotU - rsL) (fpScale - rcL - x2Lo + sp.etaU))
        set AL : Int := max rcL (sp.qL - Bcap)
        set lo : Int := AL
        set hi : Int := min sp.SfHiU (min (2 * sp.MfU - rcL) (sp.qU - rsL))
        have hB_le_Bcap : B ≤ fpReal Bcap := by
          simp only [Bcap, fpReal_min, fpReal_add, fpReal_sub, fpReal_two_mul, fpReal_scale]
          refine le_min (by linarith [hB_hi1, hsp_SoHiU, hsp_etaU]) (le_min ?_ ?_)
          · linarith [hB_hi2, hsp_MotU, hrsL_le]
          · linarith [hB_sum, hrcL_le, hXmax_ge, hx2Lo_le, hsp_etaU]
        have hAL_le_A : fpReal AL ≤ A := by
          simp only [AL, fpReal_max, fpReal_sub]
          exact max_le (le_trans hrcL_le hA_lo) (by linarith [hsp_qL, hAB_q, hB_le_Bcap])
        set A' : ℝ := max (r * c) ((np.q : ℝ) - B)
        set B' : ℝ := (np.q : ℝ) - A'
        have hA'_le_A : A' ≤ A := max_le hA_lo (by linarith)
        have hB'_le_B : B' ≤ B := by simp only [B', A']; linarith [le_max_right (r * c) ((np.q : ℝ) - B)]
        have hB'_ge_rs : r * s ≤ B' := by
          simp only [B', A']
          have h1 : r * c + r * s ≤ (np.q : ℝ) := by linarith [hrc_Mf, hrs_Mot, hMf_Mot_q]
          have h2 : (np.q : ℝ) - B ≤ (np.q : ℝ) - r * s := by linarith
          linarith [max_le (by linarith : r * c ≤ (np.q : ℝ) - r * s) h2]
        have hlo_le_A' : fpReal lo ≤ A' := by
          simp only [lo, AL, fpReal_max, fpReal_sub]
          exact max_le (le_trans hrcL_le (le_max_left _ _))
            (le_trans (by linarith [hsp_qL, hB_le_Bcap]) (le_max_right _ _))
        have hA'_le_hi : A' ≤ fpReal hi := by
          simp only [hi, fpReal_min, fpReal_sub, fpReal_two_mul]
          refine le_min (le_trans hA'_le_A (le_trans hA_hi1 hsp_SfHiU)) (le_min ?_ ?_)
          · linarith [hA'_le_A, hA_hi2, hsp_MfU, hrcL_le]
          · linarith [hB'_ge_rs, hsp_qU, hrsL_le]
        by_cases ht4 : tag == 4
        · simp only [ht4, ↓reduceIte, decide_eq_true_eq] at hchk
          have hlt := fpReal_lt hchk; linarith
        · simp only [ht4, Bool.false_eq_true, ↓reduceIte] at hchk
          by_cases ht0 : tag == 0
          · simp only [ht0, ↓reduceIte] at hchk
            have hA'_nn : 0 ≤ A' := le_trans (mul_nonneg hr_nn (le_of_lt hc_pos)) (le_max_left _ _)
            have hB_nn : 0 ≤ B := le_trans (mul_nonneg hr_nn (le_of_lt hs_pos)) hB_lo
            exact checkStrayPassFP_sound haf_pos hbf_pos hpyth hk_pos hgam_pos hr_nn hA'_le_A hA'_nn hB_nn hB'_le_B hqL_nn
              hsL_pos_i hcL_pos_i hsigL_pos_i hsL_le_s hs_le_sU hcL_le_c hsigL_le hrU
              hB_le_Bcap hAL_le_A hlo_le_A' hA'_le_hi hchk
          · simp [ht0] at hchk

private lemma checkStrayTreeFP_sound {np : NearParams} {cp : CaseParams} {op : OrientParams}
    (haf_pos : (0 : ℝ) < (op.af : ℝ)) (hbf_pos : (0 : ℝ) < (op.bf : ℝ))
    (hpyth : (op.af : ℝ) ^ 2 + (op.bf : ℝ) ^ 2 = 2)
    (hk_pos : (0 : ℝ) < (np.k : ℝ)) (hgam_pos : (0 : ℝ) < (cp.gam : ℝ))
    (h2M_le_mu : 2 * (np.M : ℝ) ≤ (np.mu : ℝ))
    (h3M : 3 * (np.M : ℝ) ≤ 1)
    (hMf_Mot_q : (op.Mf : ℝ) + (op.Mot : ℝ) ≤ (np.q : ℝ))
    (halpha_nn : (0 : ℝ) ≤ (np.alpha : ℝ))
    {p r A B Xmax Xopp : ℝ}
    (hp_lo : (np.h : ℝ) - (np.alpha : ℝ) ≤ p)
    (hp_hi : p ≤ Real.pi / 4)
    (h2a_lt_h : 2 * (np.alpha : ℝ) < (np.h : ℝ))
    (hr_nn : 0 ≤ r)
    (hSadj : r * (Real.cos p + Real.sin p) ≤ 2 * (cp.SadjC : ℝ) - (np.q : ℝ))
    (hrc_Mf : r * Real.cos p ≤ (op.Mf : ℝ))
    (hrs_Mot : r * Real.sin p ≤ (op.Mot : ℝ))
    (hXmax_ge : r * Real.cos p ≤ Xmax) (hXmax_le : Xmax ≤ (np.M : ℝ))
    (hXopp_ge : (np.m3 : ℝ) ≤ Xopp)
    (hX_oc : Xmax * ((np.mu : ℝ) - Xmax) ≤ Xopp * (1 - Xmax - Xopp) + (np.epsOpp : ℝ))
    (hB_sum : B ≤ 1 - Xmax - Xopp + (np.etaTorq : ℝ))
    (hA_lo : r * Real.cos p ≤ A) (hA_hi1 : A ≤ (op.SfHi : ℝ)) (hA_hi2 : A ≤ 2 * (op.Mf : ℝ) - r * Real.cos p)
    (hB_lo : r * Real.sin p ≤ B) (hB_hi1 : B ≤ (op.SoHi : ℝ) + (np.etaTorq : ℝ)) (hB_hi2 : B ≤ 2 * (op.Mot : ℝ) - r * Real.sin p)
    (hAB_q : (np.q : ℝ) ≤ A + B)
    (haf2L_nn : 0 ≤ (mkStrayFP np cp op).af2L)
    (hbf2L_nn : 0 ≤ (mkStrayFP np cp op).bf2L)
    (hm3L_nn : 0 ≤ (mkStrayFP np cp op).m3L)
    (hqL_nn : 0 ≤ (mkStrayFP np cp op).qL)
    (t : StrayTree) :
    ∀ (iL iU jL jU : Int),
      fpReal iL ≤ p → p ≤ fpReal iU →
      fpReal jL ≤ r → r ≤ fpReal jU →
      fpReal iU ≤ Real.pi / 2 →
      checkStrayTreeFP (mkStrayFP np cp op) t iL iU jL jU = true →
      let c := Real.cos p
      let s := Real.sin p
      let Re := Real.sqrt ((op.af : ℝ) ^ 2 * c ^ 2 + (op.bf : ℝ) ^ 2 * s ^ 2)
      let Hr := Real.sqrt ((op.af : ℝ) ^ 2 * c ^ 2 * A ^ 2 + (op.bf : ℝ) ^ 2 * s ^ 2 * B ^ 2)
      ∃ (CL sigL RL zL cL : ℝ),
        0 < sigL ∧ sigL ≤ Real.sin (2 * (p - (np.alpha : ℝ))) ∧
        (cp.Cmin : ℝ) ≤ CL ∧
        0 < cL ∧ cL ≤ c ∧
        1 ≤ RL ∧ B / A ≤ RL ∧ 0 < A ∧
        0 ≤ zL ∧ min Re (Re * ((op.bf : ℝ) / (op.af : ℝ)) * RL * s / c) ≤ zL ∧
        2 * (|(op.af : ℝ) ^ 2 - (op.bf : ℝ) ^ 2| + 2 * (op.af : ℝ) * Re) +
          4 * ((np.k : ℝ) / (op.bf : ℝ)) * (Re * ((op.bf : ℝ) / (op.af : ℝ)) * RL) +
          2 * (Re ^ 2 + (op.bf : ℝ) ^ 2 + 2 * (op.bf : ℝ) * zL) / c ≤ CL ∧
        2 * (|(op.bf : ℝ) ^ 2 - (op.af : ℝ) ^ 2| * s + 2 * (op.bf : ℝ) * (Re * ((op.bf : ℝ) / (op.af : ℝ)) * RL)) +
          4 * ((np.k : ℝ) / (op.af : ℝ)) * Re +
          2 * (Re ^ 2 + (op.bf : ℝ) ^ 2 + 2 * (op.bf : ℝ) * zL) / c ≤ CL ∧
        r * Re + ((cp.gam : ℝ) / (2 * Re)) * (CL / sigL) ^ 2 * s ^ 2 ≤ Hr := by
  induction t with
  | splitP lo hi ihlo ihhi =>
    intro iL iU jL jU hiL hiU hjL hjU hiU_pi2 htree
    unfold checkStrayTreeFP at htree
    simp only [Bool.and_eq_true] at htree
    set pm : Int := (iL + iU) / 2
    have hile : iL ≤ iU := Int.cast_le.mp ((div_le_div_iff_of_pos_right fpScale_pos).mp (le_trans hiL hiU))
    have hpm_le : pm ≤ iU := by omega
    rcases le_total p (fpReal pm) with hle | hge
    · exact ihlo iL pm jL jU hiL hle hjL hjU (le_trans (fpReal_le hpm_le) hiU_pi2) htree.1
    · exact ihhi pm iU jL jU hge hiU hjL hjU hiU_pi2 htree.2
  | splitR lo hi ihlo ihhi =>
    intro iL iU jL jU hiL hiU hjL hjU hiU_pi2 htree
    unfold checkStrayTreeFP at htree
    simp only [Bool.and_eq_true] at htree
    set rm : Int := (jL + jU) / 2
    rcases le_total r (fpReal rm) with hle | hge
    · exact ihlo iL iU jL rm hiL hiU hjL hle hiU_pi2 htree.1
    · exact ihhi iL iU rm jU hiL hiU hge hjU hiU_pi2 htree.2
  | leaf tag =>
    intro iL iU jL jU hiL hiU hjL hjU hiU_pi2 htree
    unfold checkStrayTreeFP at htree
    exact checkStrayLeafFP_sound haf_pos hbf_pos hpyth hk_pos hgam_pos h2M_le_mu h3M hMf_Mot_q halpha_nn
      hp_lo hp_hi h2a_lt_h hr_nn hSadj hrc_Mf hrs_Mot hXmax_ge hXmax_le hXopp_ge hX_oc hB_sum
      hA_lo hA_hi1 hA_hi2 hB_lo hB_hi1 hB_hi2 hAB_q haf2L_nn hbf2L_nn hm3L_nn hqL_nn
      hiL hiU hjL hjU hiU_pi2 htree

/-- Structural soundness of `checkStrayTree`:
for any folded stray cluster `(p, r, A, B)` satisfying the folded bounds, if `checkStrayTree = true`
then there exists a valid leaf envelope `(CL, sigL, RL, zL, cL)` satisfying ALL
derivative, torque, `C_min ≤ CL`, and ideal-penalty inequalities! -/
theorem checkStrayTree_sound {np : NearParams} {cp : CaseParams} {op : OrientParams}
    (haf_pos : (0 : ℝ) < (op.af : ℝ)) (hbf_pos : (0 : ℝ) < (op.bf : ℝ))
    (hpyth : (op.af : ℝ) ^ 2 + (op.bf : ℝ) ^ 2 = 2)
    (hk_pos : (0 : ℝ) < (np.k : ℝ)) (hgam_pos : (0 : ℝ) < (cp.gam : ℝ))
    (_hmu_mono : 2 * (np.M : ℝ) - (np.m3 : ℝ) - (np.mu : ℝ) ≤ 0)
    (h3M : 3 * (np.M : ℝ) ≤ 1)
    (hMf_Mot_q : (op.Mf : ℝ) + (op.Mot : ℝ) ≤ (np.q : ℝ))
    (halpha_nn : (0 : ℝ) ≤ (np.alpha : ℝ))
    {p r A B Xmax Xopp : ℝ}
    (hp_lo : (np.h : ℝ) - (np.alpha : ℝ) ≤ p)
    (hp_hi : p ≤ Real.pi / 4)
    (h2a_lt_h : 2 * (np.alpha : ℝ) < (np.h : ℝ))
    (hr_nn : 0 ≤ r)
    (hSadj : r * (Real.cos p + Real.sin p) ≤ 2 * (cp.SadjC : ℝ) - (np.q : ℝ))
    (hrc_Mf : r * Real.cos p ≤ (op.Mf : ℝ))
    (hrs_Mot : r * Real.sin p ≤ (op.Mot : ℝ))
    (hXmax_ge : r * Real.cos p ≤ Xmax) (hXmax_le : Xmax ≤ (np.M : ℝ))
    (hXopp_ge : (np.m3 : ℝ) ≤ Xopp) (_hXopp_le : Xopp ≤ (np.M : ℝ))
    (hX_oc : Xmax * ((np.mu : ℝ) - Xmax) ≤ Xopp * (1 - Xmax - Xopp) + (np.epsOpp : ℝ))
    (hB_sum : B ≤ 1 - Xmax - Xopp + (np.etaTorq : ℝ))
    (hA_lo : r * Real.cos p ≤ A) (hA_hi1 : A ≤ (op.SfHi : ℝ)) (hA_hi2 : A ≤ 2 * (op.Mf : ℝ) - r * Real.cos p)
    (hB_lo : r * Real.sin p ≤ B) (hB_hi1 : B ≤ (op.SoHi : ℝ) + (np.etaTorq : ℝ)) (hB_hi2 : B ≤ 2 * (op.Mot : ℝ) - r * Real.sin p)
    (hAB_q : (np.q : ℝ) ≤ A + B)
    (t : StrayTree) :
    ∀ pL pU rL rU : Rat,
      (np.h : ℝ) - (np.alpha : ℝ) ≤ (pL : ℝ) → (pU : ℝ) ≤ (pi4UpQ : ℝ) →
      (0 : ℝ) ≤ (rL : ℝ) →
      (pL : ℝ) ≤ p → p ≤ (pU : ℝ) →
      (rL : ℝ) ≤ r → r ≤ (rU : ℝ) →
      checkStrayTree np cp op t pL pU rL rU = true →
      let c := Real.cos p
      let s := Real.sin p
      let Re := Real.sqrt ((op.af : ℝ) ^ 2 * c ^ 2 + (op.bf : ℝ) ^ 2 * s ^ 2)
      let Hr := Real.sqrt ((op.af : ℝ) ^ 2 * c ^ 2 * A ^ 2 + (op.bf : ℝ) ^ 2 * s ^ 2 * B ^ 2)
      ∃ (CL sigL RL zL cL : ℝ),
        0 < sigL ∧ sigL ≤ Real.sin (2 * (p - (np.alpha : ℝ))) ∧
        (cp.Cmin : ℝ) ≤ CL ∧
        0 < cL ∧ cL ≤ c ∧
        1 ≤ RL ∧ B / A ≤ RL ∧ 0 < A ∧
        0 ≤ zL ∧ min Re (Re * ((op.bf : ℝ) / (op.af : ℝ)) * RL * s / c) ≤ zL ∧
        2 * (|(op.af : ℝ) ^ 2 - (op.bf : ℝ) ^ 2| + 2 * (op.af : ℝ) * Re) +
          4 * ((np.k : ℝ) / (op.bf : ℝ)) * (Re * ((op.bf : ℝ) / (op.af : ℝ)) * RL) +
          2 * (Re ^ 2 + (op.bf : ℝ) ^ 2 + 2 * (op.bf : ℝ) * zL) / c ≤ CL ∧
        2 * (|(op.bf : ℝ) ^ 2 - (op.af : ℝ) ^ 2| * s + 2 * (op.bf : ℝ) * (Re * ((op.bf : ℝ) / (op.af : ℝ)) * RL)) +
          4 * ((np.k : ℝ) / (op.af : ℝ)) * Re +
          2 * (Re ^ 2 + (op.bf : ℝ) ^ 2 + 2 * (op.bf : ℝ) * zL) / c ≤ CL ∧
        r * Re + ((cp.gam : ℝ) / (2 * Re)) * (CL / sigL) ^ 2 * s ^ 2 ≤ Hr := by
  intro pL pU rL rU _ hpUM _ hpL hpU hrL hrU hchk
  unfold checkStrayTree at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨haf2L_nn, hbf2L_nn⟩, hm3L_nn⟩, hqL_nn⟩, h2M_mu_int⟩, htree⟩ := hchk
  have h2M_le_mu : 2 * (np.M : ℝ) ≤ (np.mu : ℝ) := by
    have h1 : fpReal (2 * ratToHi np.M) ≤ fpReal (mkStrayFP np cp op).muL := fpReal_le h2M_mu_int
    rw [fpReal_two_mul] at h1
    have h2 : (np.M : ℝ) ≤ fpReal (ratToHi np.M) := le_ratToHi np.M
    have h3 : fpReal (mkStrayFP np cp op).muL ≤ (np.mu : ℝ) := ratToLo_le np.mu
    linarith
  have hpU_pi2 : fpReal (ratToHi pU) ≤ Real.pi / 2 := by
    have h1 : (pU : ℝ) ≤ 3927 / 5000 := by simpa [pi4UpQ] using hpUM
    have hlt : fpReal (ratToHi pU) < (pU : ℝ) + 1 / (fpScale : ℝ) := by
      have hd_int : (0 : Int) < (pU.den : Int) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero pU.den_nz)
      have hd_r : (0 : ℝ) < (pU.den : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero pU.den_nz)
      have hmul := mul_ediv_le_int (pU.num * fpScale + (pU.den : Int) - 1) (pU.den : Int) hd_int
      have hmr : ((ratToHi pU : Int) : ℝ) * (pU.den : ℝ) ≤ (pU.num : ℝ) * (fpScale : ℝ) + (pU.den : ℝ) - 1 := by
        have hr : (((ratToHi pU * (pU.den : Int) : Int)) : ℝ) ≤ ((pU.num * fpScale + (pU.den : Int) - 1 : Int) : ℝ) :=
          Int.cast_le.mpr hmul
        simpa [ratToHi, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast] using hr
      rw [fpReal, Rat.cast_def]
      have hpos : (0 : ℝ) < (fpScale : ℝ) * (pU.den : ℝ) := mul_pos fpScale_pos hd_r
      have hne1 : (fpScale : ℝ) ≠ 0 := ne_of_gt fpScale_pos
      have hne2 : (pU.den : ℝ) ≠ 0 := ne_of_gt hd_r
      have hsub : (ratToHi pU : ℝ) / (fpScale : ℝ) - ((pU.num : ℝ) / (pU.den : ℝ) + 1 / (fpScale : ℝ)) =
          ((ratToHi pU : ℝ) * (pU.den : ℝ) - (pU.num : ℝ) * (fpScale : ℝ) - (pU.den : ℝ)) /
            ((fpScale : ℝ) * (pU.den : ℝ)) := by field_simp; ring
      rw [← sub_lt_zero, hsub]
      exact div_neg_of_neg_of_pos (by linarith) hpos
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hs_inv : (1 : ℝ) / (fpScale : ℝ) < 1 / 1000 := by norm_num [fpScale]
    linarith
  exact checkStrayTreeFP_sound haf_pos hbf_pos hpyth hk_pos hgam_pos h2M_le_mu h3M hMf_Mot_q halpha_nn
    hp_lo hp_hi h2a_lt_h hr_nn hSadj hrc_Mf hrs_Mot hXmax_ge hXmax_le hXopp_ge hX_oc hB_sum
    hA_lo hA_hi1 hA_hi2 hB_lo hB_hi1 hB_hi2 hAB_q haf2L_nn hbf2L_nn hm3L_nn hqL_nn t
    (ratToLo pL) (ratToHi pU) (ratToLo rL) (ratToHi rU)
    (le_trans (ratToLo_le pL) hpL) (le_trans hpU (le_ratToHi pU))
    (le_trans (ratToLo_le rL) hrL) (le_trans hrU (le_ratToHi rU))
    hpU_pi2 htree

end KuramotoSync.NearChecker
