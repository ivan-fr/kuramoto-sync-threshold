import KuramotoSync.TrigBounds
import Mathlib.Tactic

/-!
# Near-Region Exact Rational Checkers & Inductive Binary-Tree Soundness

Purely computable `Rat` + `Nat.sqrt` verifiers for:
1. All base Near-Region scalar inequalities (`checkNearScalars`),
2. Per-case Pythagorean Rhombus scalar & absorption inequalities (`checkCaseScalars`),
3. Main-cluster 3D monotone binary-tree cover (`MainTree`, `checkMainTree`, `checkMainTree_sound`),
4. Stray-cluster 2D binary-tree cover (`StrayTree`, `checkStrayTree`, `checkStrayTree_sound`).

All functions are total and structurally terminating — all soundness theorems proved by
structural induction on `MainTree` and `StrayTree`.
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

/-- Exact floor rational square root at scale `10^6` using `Nat.sqrt`:
returns `r ≥ 0` with `r^2 ≤ x` whenever `x ≥ 0`. -/
def ratSqrtFloor (x : Rat) : Rat :=
  if x ≤ 0 then 0
  else
    let scale : Nat := 1000000
    let p : Nat := x.num.toNat
    let q : Nat := x.den
    let n : Nat := Nat.sqrt ((p * scale * scale) / q)
    (n : Rat) / (scale : Rat)

/-- Exact ceiling rational square root at scale `10^6` using `Nat.sqrt`:
returns `r ≥ 0` with `x ≤ r^2` whenever `x ≥ 0`. -/
def ratSqrtCeil (x : Rat) : Rat :=
  if x ≤ 0 then 0
  else
    let r := ratSqrtFloor x
    if r * r < x then r + (1 : Rat) / 1000000 else r

lemma ratSqrtFloor_spec {x : Rat} (hx : 0 ≤ x) :
    0 ≤ ratSqrtFloor x ∧ ratSqrtFloor x * ratSqrtFloor x ≤ x := by
  unfold ratSqrtFloor
  by_cases hle : x ≤ 0
  · simp [hle]; exact hx
  · simp only [hle, ↓reduceIte]
    have hxpos : 0 < x := lt_of_not_ge hle
    have hp_eq : (x.num.toNat : Int) = x.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx)
    have hq_pos : 0 < x.den := x.den_nz |> Nat.pos_of_ne_zero
    set scale : Nat := 1000000
    set p : Nat := x.num.toNat
    set q : Nat := x.den
    set n : Nat := Nat.sqrt ((p * scale * scale) / q)
    constructor
    · positivity
    · have hnsq : n * n ≤ (p * scale * scale) / q := Nat.sqrt_le _
      have hmul : n * n * q ≤ p * scale * scale :=
        le_trans (Nat.mul_le_mul_right q hnsq) (Nat.div_mul_le_self _ q)
      have hx_eq : x = (p : Rat) / (q : Rat) := by
        rw [← Rat.num_div_den x]
        congr 1; exact_mod_cast hp_eq.symm
      rw [hx_eq]
      have hsc_pos : (0 : Rat) < (scale : Rat) := by norm_num [scale]
      have hq_pos_r : (0 : Rat) < (q : Rat) := Nat.cast_pos.mpr hq_pos
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hsc_pos hsc_pos) hq_pos_r]
      have hmul_r : ((n * n * q : Nat) : Rat) ≤ ((p * scale * scale : Nat) : Rat) :=
        Nat.cast_le.mpr hmul
      push_cast at hmul_r
      linarith

lemma ratSqrtCeil_spec {x : Rat} (hx : 0 ≤ x) :
    0 ≤ ratSqrtCeil x ∧ x ≤ ratSqrtCeil x * ratSqrtCeil x := by
  unfold ratSqrtCeil
  by_cases hle : x ≤ 0
  · have hx0 : x = 0 := le_antisymm hle hx
    simp [hle, hx0]
  · simp only [hle, ↓reduceIte]
    have hfl := ratSqrtFloor_spec hx
    split_ifs with hlt
    · constructor
      · linarith [hfl.1]
      · -- (n + 1)^2 * q > p * scale^2 by Nat.lt_succ_sqrt!
        have hp_eq : (x.num.toNat : Int) = x.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx)
        have hq_pos : 0 < x.den := x.den_nz |> Nat.pos_of_ne_zero
        set scale : Nat := 1000000
        set p : Nat := x.num.toNat
        set q : Nat := x.den
        set n : Nat := Nat.sqrt ((p * scale * scale) / q)
        have hlt_sq : (p * scale * scale) / q < (n + 1) * (n + 1) := Nat.lt_succ_sqrt _
        have hge : p * scale * scale < (n + 1) * (n + 1) * q := by
          have hdiv : p * scale * scale < ((p * scale * scale) / q + 1) * q := by
            have := Nat.div_add_mod (p * scale * scale) q
            have hmod := Nat.mod_lt (p * scale * scale) hq_pos
            nlinarith
          have hle2 : ((p * scale * scale) / q + 1) ≤ (n + 1) * (n + 1) := hlt_sq
          exact lt_of_lt_of_le hdiv (Nat.mul_le_mul_right q hle2)
        have hx_eq : x = (p : Rat) / (q : Rat) := by
          rw [← Rat.num_div_den x]; congr 1; exact_mod_cast hp_eq.symm
        have hr_eq : ratSqrtFloor x + (1 : Rat) / 1000000 = ((n + 1 : Nat) : Rat) / (scale : Rat) := by
          unfold ratSqrtFloor; simp only [hle, ↓reduceIte]
          push_cast; ring
        rw [hr_eq, hx_eq]
        have hsc_pos : (0 : Rat) < (scale : Rat) := by norm_num [scale]
        have hq_pos_r : (0 : Rat) < (q : Rat) := Nat.cast_pos.mpr hq_pos
        rw [div_mul_div_comm, div_le_div_iff₀ hq_pos_r (mul_pos hsc_pos hsc_pos)]
        have hge_r : ((p * scale * scale : Nat) : Rat) ≤ (((n + 1) * (n + 1) * q : Nat) : Rat) :=
          Nat.cast_le.mpr (le_of_lt hge)
        push_cast at hge_r; linarith
    · exact ⟨hfl.1, le_of_not_gt hlt⟩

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
  let Th := np.h + np.alpha
  let D := 2 * Th
  let a2 := cp.a * cp.a
  let b2 := cp.b * cp.b
  let ell0 := caseEll0 np cp
  let ell1 := caseEll1 np cp
  let Ac := (np.k / cp.a * ell0 + np.k / cp.b * ell1) / 2
  let Rrem := caseRrem np cp
  let cB := cp.gB - Rrem
  let Aeven := 2 * (np.k * np.k / b2 + 2) + 4 * np.k
  let Aodd  := 2 * (np.k * np.k / a2 + 2) + 4 * np.k
  let Ccoef := 4 * np.k * (np.M - 1 + np.beta)
  let Lval := -cp.gB - Ccoef
  let pMax := max cp.a cp.b
  let Kval := caseKval np cp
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
  | _ => .leaf 255 -- invalid sentinel (always fails checkMainTree!)

def checkMainLeaf (np : NearParams) (cp : CaseParams) (tag : UInt8)
    (x0l x0u x1l x1u x2l x2u : Rat) : Bool :=
  let x3l := max np.m3 (1 - np.beta - x0u - x1u - x2u)
  let x3u := min np.M (1 - x0l - x1l - x2l)
  if tag == 1 then x3u < x3l
  else if tag == 2 then
    let diffLo := 2 * (x0l + x2l) - 1
    let diffHi := 2 * (x0u + x2u) - (1 - np.beta)
    diffHi < cp.dLo || cp.dHi < diffLo
  else if tag == 3 then x2u * (1 - x0l - x2u) + np.epsOpp < x0l * (np.mu - x0l)
  else if tag == 4 then x3u * (1 - x1l - x3u) + np.epsOpp < x1l * (np.mu - x1l)
  else if tag == 5 then x0u * (1 - x2l - x0u) + np.epsOpp < x2l * (np.mu - x2l)
  else if tag == 6 then x1u * (1 - x3l - x1u) + np.epsOpp < x3l * (np.mu - x3l)
  else if tag == 0 then
    let a2 := cp.a * cp.a; let b2 := cp.b * cp.b
    let Aeven := 2 * (np.k * np.k / b2 + 2) + 4 * np.k
    let Aodd  := 2 * (np.k * np.k / a2 + 2) + 4 * np.k
    let Lval := -cp.gB - 4 * np.k * (np.M - 1 + np.beta)
    let k16 := 16 * np.k * np.k
    x0u ≤ cp.Meven && x2u ≤ cp.Meven && x1u ≤ cp.Modd && x3u ≤ cp.Modd &&
    x0u + x1u ≤ cp.SadjC && x1u + x2u ≤ cp.SadjC && x2u + x3u ≤ cp.SadjC && x3u + x0u ≤ cp.SadjC &&
    0 < Lval - Aeven * x0u && 0 < Lval - Aeven * x2u &&
    0 < Lval - Aodd * x1u && 0 < Lval - Aodd * x3u &&
    k16 * (np.M - x2l + cp.tau) * (np.M - x3l + cp.tau) ≤ (Lval - Aeven * x0u) * (Lval - Aodd * x1u) &&
    k16 * (np.M - x2l + cp.tau) * (np.M - x1l + cp.tau) ≤ (Lval - Aeven * x0u) * (Lval - Aodd * x3u) &&
    k16 * (np.M - x0l + cp.tau) * (np.M - x3l + cp.tau) ≤ (Lval - Aeven * x2u) * (Lval - Aodd * x1u) &&
    k16 * (np.M - x0l + cp.tau) * (np.M - x1l + cp.tau) ≤ (Lval - Aeven * x2u) * (Lval - Aodd * x3u)
  else false

def checkMainTree (np : NearParams) (cp : CaseParams) :
    MainTree → Rat → Rat → Rat → Rat → Rat → Rat → Bool
  | .leaf tag, x0l, x0u, x1l, x1u, x2l, x2u => checkMainLeaf np cp tag x0l x0u x1l x1u x2l x2u
  | .split ax lo hi, x0l, x0u, x1l, x1u, x2l, x2u =>
    if ax == 0 then
      let mid := (x0l + x0u) / 2
      checkMainTree np cp lo x0l mid x1l x1u x2l x2u && checkMainTree np cp hi mid x0u x1l x1u x2l x2u
    else if ax == 1 then
      let mid := (x1l + x1u) / 2
      checkMainTree np cp lo x0l x0u x1l mid x2l x2u && checkMainTree np cp hi x0l x0u mid x1u x2l x2u
    else if ax == 2 then
      let mid := (x2l + x2u) / 2
      checkMainTree np cp lo x0l x0u x1l x1u x2l mid && checkMainTree np cp hi x0l x0u x1l x1u mid x2u
    else false

/-- Monotonicity of Opposite-Cut quadratic:
if `0 ≤ mu - 2M + m3` and `0 ≤ 1 - 3M`, then for `m3 ≤ xL ≤ x ≤ M` and `m3 ≤ y ≤ yU ≤ M`,
`xL*(mu - xL) - yU*(1 - xL - yU) ≤ x*(mu - x) - y*(1 - x - y)`! -/
lemma opp_cut_monotone {mu m3 M xL x y yU : ℝ}
    (hmu : 0 ≤ mu - 2 * M + m3) (h3M : 0 ≤ 1 - 3 * M)
    (hx1 : m3 ≤ xL) (hx2 : xL ≤ x) (hx3 : x ≤ M)
    (hy1 : m3 ≤ y) (hy2 : y ≤ yU) (hy3 : yU ≤ M) :
    xL * (mu - xL) - yU * (1 - xL - yU) ≤ x * (mu - x) - y * (1 - x - y) := by
  have h1 : (x - xL) * (mu - x - xL + y) ≥ 0 := by
    have : 0 ≤ mu - x - xL + y := by linarith
    exact mul_nonneg (by linarith) this
  have h2 : (yU - y) * (1 - xL - y - yU) ≥ 0 := by
    have : 0 ≤ 1 - xL - y - yU := by linarith
    exact mul_nonneg (by linarith) this
  nlinarith

/-- Structural soundness of `checkMainTree`:
if `checkMainTree np cp t x0l x0u x1l x1u x2l x2u = true`, then EVERY valid tuple `(X0, X1, X2, X3)`
lying in `[x0l, x0u] × [x1l, x1u] × [x2l, x2u]` satisfies the case caps, adjacent sum cap,
and all 4 Coupled Young determinant inequalities! -/
theorem checkMainTree_sound {np : NearParams} {cp : CaseParams}
    (hk : (0 : ℝ) < (np.k : ℝ)) (htau : (0 : ℝ) < (cp.tau : ℝ))
    (hmu : (0 : ℝ) ≤ (np.mu : ℝ) - 2 * (np.M : ℝ) + (np.m3 : ℝ))
    (h3M : (0 : ℝ) ≤ 1 - 3 * (np.M : ℝ))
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
  induction t with
  | split ax lo hi ihlo ihhi =>
    intro x0l x0u x1l x1u x2l x2u h0m h0M h1m h1M h2m h2M h0l h0u h1l h1u h2l h2u hchk
    unfold checkMainTree at hchk
    by_cases hax0 : ax == 0
    · simp only [hax0, ↓reduceIte, Bool.and_eq_true] at hchk
      set mid : Rat := (x0l + x0u) / 2
      have hmid_cast : (mid : ℝ) = ((x0l : ℝ) + (x0u : ℝ)) / 2 := by push_cast [mid]; ring
      rcases le_total X0 (mid : ℝ) with hle | hge
      · exact ihlo x0l mid x1l x1u x2l x2u h0m (by linarith) h1m h1M h2m h2M h0l hle h1l h1u h2l h2u hchk.1
      · exact ihhi mid x0u x1l x1u x2l x2u (by linarith) h0M h1m h1M h2m h2M hge h0u h1l h1u h2l h2u hchk.2
    · simp only [hax0, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hax1 : ax == 1
      · simp only [hax1, ↓reduceIte, Bool.and_eq_true] at hchk
        set mid : Rat := (x1l + x1u) / 2
        have hmid_cast : (mid : ℝ) = ((x1l : ℝ) + (x1u : ℝ)) / 2 := by push_cast [mid]; ring
        rcases le_total X1 (mid : ℝ) with hle | hge
        · exact ihlo x0l x0u x1l mid x2l x2u h0m h0M h1m (by linarith) h2m h2M h0l h0u h1l hle h2l h2u hchk.1
        · exact ihhi x0l x0u mid x1u x2l x2u h0m h0M (by linarith) h1M h2m h2M h0l h0u hge h1u h2l h2u hchk.2
      · simp only [hax1, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases hax2 : ax == 2
        · simp only [hax2, ↓reduceIte, Bool.and_eq_true] at hchk
          set mid : Rat := (x2l + x2u) / 2
          have hmid_cast : (mid : ℝ) = ((x2l : ℝ) + (x2u : ℝ)) / 2 := by push_cast [mid]; ring
          rcases le_total X2 (mid : ℝ) with hle | hge
          · exact ihlo x0l x0u x1l x1u x2l mid h0m h0M h1m h1M h2m (by linarith) h0l h0u h1l h1u h2l hle hchk.1
          · exact ihhi x0l x0u x1l x1u mid x2u h0m h0M h1m h1M (by linarith) h2M h0l h0u h1l h1u hge h2u hchk.2
        · simp [hax2] at hchk
  | leaf tag =>
    intro x0l x0u x1l x1u x2l x2u h0m h0M h1m h1M h2m h2M h0l h0u h1l h1u h2l h2u hchk
    unfold checkMainTree checkMainLeaf at hchk
    set x3l : Rat := max np.m3 (1 - np.beta - x0u - x1u - x2u)
    set x3u : Rat := min np.M (1 - x0l - x1l - x2l)
    have hx3l_le : (x3l : ℝ) ≤ X3 := by
      simp only [x3l, Rat.cast_max]; exact max_le hX_lo.2.2.2 (by push_cast; linarith)
    have hx3u_ge : X3 ≤ (x3u : ℝ) := by
      simp only [x3u, Rat.cast_min]; exact le_min hX_hi.2.2.2 (by push_cast; linarith)
    have hx3m : (np.m3 : ℝ) ≤ (x3l : ℝ) := by simp only [x3l, Rat.cast_max]; exact le_max_left _ _
    have hx3M : (x3u : ℝ) ≤ (np.M : ℝ) := by simp only [x3u, Rat.cast_min]; exact min_le_left _ _
    by_cases ht1 : tag == 1
    · simp only [ht1, ↓reduceIte, decide_eq_true_eq] at hchk
      have hlt : (x3u : ℝ) < (x3l : ℝ) := by exact_mod_cast hchk
      linarith
    · simp only [ht1, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases ht2 : tag == 2
      · simp only [ht2, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hchk
        have hdiff_lo : 2 * ((x0l : ℝ) + (x2l : ℝ)) - 1 ≤ (X0 + X2) - (X1 + X3) := by linarith
        have hdiff_hi : (X0 + X2) - (X1 + X3) ≤ 2 * ((x0u : ℝ) + (x2u : ℝ)) - (1 - (np.beta : ℝ)) := by linarith
        rcases hchk with h | h
        · have hr : 2 * ((x0u : ℝ) + (x2u : ℝ)) - (1 - (np.beta : ℝ)) < (cp.dLo : ℝ) := by exact_mod_cast h
          linarith
        · have hr : (cp.dHi : ℝ) < 2 * ((x0l : ℝ) + (x2l : ℝ)) - 1 := by exact_mod_cast h
          linarith
      · simp only [ht2, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases ht3 : tag == 3
        · simp only [ht3, ↓reduceIte, decide_eq_true_eq] at hchk
          have hr : (x2u : ℝ) * (1 - (x0l : ℝ) - (x2u : ℝ)) + (np.epsOpp : ℝ) < (x0l : ℝ) * ((np.mu : ℝ) - (x0l : ℝ)) := by
            exact_mod_cast hchk
          have hm := opp_cut_monotone hmu h3M h0m h0l hX_hi.1 hX_lo.2.2.1 h2u h2M
          linarith
        · simp only [ht3, Bool.false_eq_true, ↓reduceIte] at hchk
          by_cases ht4 : tag == 4
          · simp only [ht4, ↓reduceIte, decide_eq_true_eq] at hchk
            have hr : (x3u : ℝ) * (1 - (x1l : ℝ) - (x3u : ℝ)) + (np.epsOpp : ℝ) < (x1l : ℝ) * ((np.mu : ℝ) - (x1l : ℝ)) := by
              exact_mod_cast hchk
            have hm := opp_cut_monotone hmu h3M h1m h1l hX_hi.2.1 hX_lo.2.2.2 hx3u_ge hx3M
            linarith
          · simp only [ht4, Bool.false_eq_true, ↓reduceIte] at hchk
            by_cases ht5 : tag == 5
            · simp only [ht5, ↓reduceIte, decide_eq_true_eq] at hchk
              have hr : (x0u : ℝ) * (1 - (x2l : ℝ) - (x0u : ℝ)) + (np.epsOpp : ℝ) < (x2l : ℝ) * ((np.mu : ℝ) - (x2l : ℝ)) := by
                exact_mod_cast hchk
              have hm := opp_cut_monotone hmu h3M h2m h2l hX_hi.2.2.1 hX_lo.1 h0u h0M
              linarith
            · simp only [ht5, Bool.false_eq_true, ↓reduceIte] at hchk
              by_cases ht6 : tag == 6
              · simp only [ht6, ↓reduceIte, decide_eq_true_eq] at hchk
                have hr : (x1u : ℝ) * (1 - (x3l : ℝ) - (x1u : ℝ)) + (np.epsOpp : ℝ) < (x3l : ℝ) * ((np.mu : ℝ) - (x3l : ℝ)) := by
                  exact_mod_cast hchk
                have hm := opp_cut_monotone hmu h3M hx3m hx3l_le hX_hi.2.2.2 hX_lo.2.1 h1u h1M
                linarith
              · simp only [ht6, Bool.false_eq_true, ↓reduceIte] at hchk
                by_cases ht0 : tag == 0
                · simp only [ht0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
                  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩, hc7⟩, hc8⟩, hc9⟩, hc10⟩, hc11⟩, hc12⟩, hc13⟩, hc14⟩, hc15⟩ := hchk
                  set Aeven : ℝ := 2 * ((np.k : ℝ) ^ 2 / (cp.b : ℝ) ^ 2 + 2) + 4 * (np.k : ℝ)
                  set Aodd  : ℝ := 2 * ((np.k : ℝ) ^ 2 / (cp.a : ℝ) ^ 2 + 2) + 4 * (np.k : ℝ)
                  set Lval  : ℝ := -(cp.gB : ℝ) - 4 * (np.k : ℝ) * ((np.M : ℝ) - 1 + (np.beta : ℝ))
                  have hAe_nn : 0 ≤ Aeven := by positivity
                  have hAo_nn : 0 ≤ Aodd := by positivity
                  have hrc0 : (x0u : ℝ) ≤ (cp.Meven : ℝ) := by exact_mod_cast hc0
                  have hrc1 : (x2u : ℝ) ≤ (cp.Meven : ℝ) := by exact_mod_cast hc1
                  have hrc2 : (x1u : ℝ) ≤ (cp.Modd : ℝ) := by exact_mod_cast hc2
                  have hrc3 : (x3u : ℝ) ≤ (cp.Modd : ℝ) := by exact_mod_cast hc3
                  have hrc4 : (x0u : ℝ) + (x1u : ℝ) ≤ (cp.SadjC : ℝ) := by exact_mod_cast hc4
                  have hrc5 : (x1u : ℝ) + (x2u : ℝ) ≤ (cp.SadjC : ℝ) := by exact_mod_cast hc5
                  have hrc6 : (x2u : ℝ) + (x3u : ℝ) ≤ (cp.SadjC : ℝ) := by exact_mod_cast hc6
                  have hrc7 : (x3u : ℝ) + (x0u : ℝ) ≤ (cp.SadjC : ℝ) := by exact_mod_cast hc7
                  have hrc8 : 0 < Lval - Aeven * (x0u : ℝ) := by
                    have h : (0 : ℝ) < ((-(cp.gB) - 4 * np.k * (np.M - 1 + np.beta) - (2 * (np.k * np.k / (cp.b * cp.b) + 2) + 4 * np.k) * x0u : Rat) : ℝ) := by exact_mod_cast hc8
                    push_cast at h; convert h using 1; simp only [Lval, Aeven]; ring
                  have hrc9 : 0 < Lval - Aeven * (x2u : ℝ) := by
                    have h : (0 : ℝ) < ((-(cp.gB) - 4 * np.k * (np.M - 1 + np.beta) - (2 * (np.k * np.k / (cp.b * cp.b) + 2) + 4 * np.k) * x2u : Rat) : ℝ) := by exact_mod_cast hc9
                    push_cast at h; convert h using 1; simp only [Lval, Aeven]; ring
                  have hrc10 : 0 < Lval - Aodd * (x1u : ℝ) := by
                    have h : (0 : ℝ) < ((-(cp.gB) - 4 * np.k * (np.M - 1 + np.beta) - (2 * (np.k * np.k / (cp.a * cp.a) + 2) + 4 * np.k) * x1u : Rat) : ℝ) := by exact_mod_cast hc10
                    push_cast at h; convert h using 1; simp only [Lval, Aodd]; ring
                  have hrc11 : 0 < Lval - Aodd * (x3u : ℝ) := by
                    have h : (0 : ℝ) < ((-(cp.gB) - 4 * np.k * (np.M - 1 + np.beta) - (2 * (np.k * np.k / (cp.a * cp.a) + 2) + 4 * np.k) * x3u : Rat) : ℝ) := by exact_mod_cast hc11
                    push_cast at h; convert h using 1; simp only [Lval, Aodd]; ring
                  have hrc12 : 16 * (np.k : ℝ) ^ 2 * ((np.M : ℝ) - (x2l : ℝ) + (cp.tau : ℝ)) * ((np.M : ℝ) - (x3l : ℝ) + (cp.tau : ℝ)) ≤
                      (Lval - Aeven * (x0u : ℝ)) * (Lval - Aodd * (x1u : ℝ)) := by
                    have h : ((16 * np.k * np.k * (np.M - x2l + cp.tau) * (np.M - x3l + cp.tau) : Rat) : ℝ) ≤
                        (((-(cp.gB) - 4 * np.k * (np.M - 1 + np.beta) - (2 * (np.k * np.k / (cp.b * cp.b) + 2) + 4 * np.k) * x0u) *
                          (-(cp.gB) - 4 * np.k * (np.M - 1 + np.beta) - (2 * (np.k * np.k / (cp.a * cp.a) + 2) + 4 * np.k) * x1u) : Rat) : ℝ) := by exact_mod_cast hc12
                    push_cast at h; convert h using 1 <;> (simp only [Lval, Aeven, Aodd]; ring)
                  have hrc13 : 16 * (np.k : ℝ) ^ 2 * ((np.M : ℝ) - (x2l : ℝ) + (cp.tau : ℝ)) * ((np.M : ℝ) - (x1l : ℝ) + (cp.tau : ℝ)) ≤
                      (Lval - Aeven * (x0u : ℝ)) * (Lval - Aodd * (x3u : ℝ)) := by
                    have h : ((16 * np.k * np.k * (np.M - x2l + cp.tau) * (np.M - x1l + cp.tau) : Rat) : ℝ) ≤
                        (((-(cp.gB) - 4 * np.k * (np.M - 1 + np.beta) - (2 * (np.k * np.k / (cp.b * cp.b) + 2) + 4 * np.k) * x0u) *
                          (-(cp.gB) - 4 * np.k * (np.M - 1 + np.beta) - (2 * (np.k * np.k / (cp.a * cp.a) + 2) + 4 * np.k) * x3u) : Rat) : ℝ) := by exact_mod_cast hc13
                    push_cast at h; convert h using 1 <;> (simp only [Lval, Aeven, Aodd]; ring)
                  have hrc14 : 16 * (np.k : ℝ) ^ 2 * ((np.M : ℝ) - (x0l : ℝ) + (cp.tau : ℝ)) * ((np.M : ℝ) - (x3l : ℝ) + (cp.tau : ℝ)) ≤
                      (Lval - Aeven * (x2u : ℝ)) * (Lval - Aodd * (x1u : ℝ)) := by
                    have h : ((16 * np.k * np.k * (np.M - x0l + cp.tau) * (np.M - x3l + cp.tau) : Rat) : ℝ) ≤
                        (((-(cp.gB) - 4 * np.k * (np.M - 1 + np.beta) - (2 * (np.k * np.k / (cp.b * cp.b) + 2) + 4 * np.k) * x2u) *
                          (-(cp.gB) - 4 * np.k * (np.M - 1 + np.beta) - (2 * (np.k * np.k / (cp.a * cp.a) + 2) + 4 * np.k) * x1u) : Rat) : ℝ) := by exact_mod_cast hc14
                    push_cast at h; convert h using 1 <;> (simp only [Lval, Aeven, Aodd]; ring)
                  have hrc15 : 16 * (np.k : ℝ) ^ 2 * ((np.M : ℝ) - (x0l : ℝ) + (cp.tau : ℝ)) * ((np.M : ℝ) - (x1l : ℝ) + (cp.tau : ℝ)) ≤
                      (Lval - Aeven * (x2u : ℝ)) * (Lval - Aodd * (x3u : ℝ)) := by
                    have h : ((16 * np.k * np.k * (np.M - x0l + cp.tau) * (np.M - x1l + cp.tau) : Rat) : ℝ) ≤
                        (((-(cp.gB) - 4 * np.k * (np.M - 1 + np.beta) - (2 * (np.k * np.k / (cp.b * cp.b) + 2) + 4 * np.k) * x2u) *
                          (-(cp.gB) - 4 * np.k * (np.M - 1 + np.beta) - (2 * (np.k * np.k / (cp.a * cp.a) + 2) + 4 * np.k) * x3u) : Rat) : ℝ) := by exact_mod_cast hc15
                    push_cast at h; convert h using 1 <;> (simp only [Lval, Aeven, Aodd]; ring)
                  have hd0 : 0 ≤ (np.M : ℝ) - X0 + (cp.tau : ℝ) := by linarith [hX_hi.1]
                  have hd1 : 0 ≤ (np.M : ℝ) - X1 + (cp.tau : ℝ) := by linarith [hX_hi.2.1]
                  have hd2 : 0 ≤ (np.M : ℝ) - X2 + (cp.tau : ℝ) := by linarith [hX_hi.2.2.1]
                  have hd3 : 0 ≤ (np.M : ℝ) - X3 + (cp.tau : ℝ) := by linarith [hX_hi.2.2.2]
                  refine ⟨by linarith, by linarith, by linarith, by linarith,
                    by linarith, by linarith, by linarith, by linarith,
                    by nlinarith, by nlinarith, by nlinarith, by nlinarith,
                    ?_, ?_, ?_, ?_⟩
                  · have hL : (Lval - Aeven * (x0u : ℝ)) * (Lval - Aodd * (x1u : ℝ)) ≤ (Lval - Aeven * X0) * (Lval - Aodd * X1) := by nlinarith
                    have hR : 16 * (np.k : ℝ) ^ 2 * ((np.M : ℝ) - X2 + (cp.tau : ℝ)) * ((np.M : ℝ) - X3 + (cp.tau : ℝ)) ≤
                        16 * (np.k : ℝ) ^ 2 * ((np.M : ℝ) - (x2l : ℝ) + (cp.tau : ℝ)) * ((np.M : ℝ) - (x3l : ℝ) + (cp.tau : ℝ)) := by nlinarith [sq_nonneg (np.k : ℝ)]
                    linarith
                  · have hL : (Lval - Aeven * (x0u : ℝ)) * (Lval - Aodd * (x3u : ℝ)) ≤ (Lval - Aeven * X0) * (Lval - Aodd * X3) := by nlinarith
                    have hR : 16 * (np.k : ℝ) ^ 2 * ((np.M : ℝ) - X2 + (cp.tau : ℝ)) * ((np.M : ℝ) - X1 + (cp.tau : ℝ)) ≤
                        16 * (np.k : ℝ) ^ 2 * ((np.M : ℝ) - (x2l : ℝ) + (cp.tau : ℝ)) * ((np.M : ℝ) - (x1l : ℝ) + (cp.tau : ℝ)) := by nlinarith [sq_nonneg (np.k : ℝ)]
                    linarith
                  · have hL : (Lval - Aeven * (x2u : ℝ)) * (Lval - Aodd * (x1u : ℝ)) ≤ (Lval - Aeven * X2) * (Lval - Aodd * X1) := by nlinarith
                    have hR : 16 * (np.k : ℝ) ^ 2 * ((np.M : ℝ) - X0 + (cp.tau : ℝ)) * ((np.M : ℝ) - X3 + (cp.tau : ℝ)) ≤
                        16 * (np.k : ℝ) ^ 2 * ((np.M : ℝ) - (x0l : ℝ) + (cp.tau : ℝ)) * ((np.M : ℝ) - (x3l : ℝ) + (cp.tau : ℝ)) := by nlinarith [sq_nonneg (np.k : ℝ)]
                    linarith
                  · have hL : (Lval - Aeven * (x2u : ℝ)) * (Lval - Aodd * (x3u : ℝ)) ≤ (Lval - Aeven * X2) * (Lval - Aodd * X3) := by nlinarith
                    have hR : 16 * (np.k : ℝ) ^ 2 * ((np.M : ℝ) - X0 + (cp.tau : ℝ)) * ((np.M : ℝ) - X1 + (cp.tau : ℝ)) ≤
                        16 * (np.k : ℝ) ^ 2 * ((np.M : ℝ) - (x0l : ℝ) + (cp.tau : ℝ)) * ((np.M : ℝ) - (x1l : ℝ) + (cp.tau : ℝ)) := by nlinarith [sq_nonneg (np.k : ℝ)]
                    linarith
                · simp [ht0] at hchk

/-! ### 4. Stray 2D Binary Tree & Structural Soundness -/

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

def checkStrayLeaf (np : NearParams) (cp : CaseParams) (op : OrientParams)
    (tag : UInt8) (pL pU rL rU : Rat) : Bool :=
  let cL := c6LoQ pU
  let sL := s7Q pL
  let sU := s5UpQ pU
  let sigL := s7Q (2 * (pL - np.alpha))
  if !(0 < cL && 0 < sL && 0 < sigL) then false
  else if tag == 1 then 2 * cp.SadjC - np.q < rL * (cL + sL)
  else if tag == 2 then op.Mf < rL * cL || op.Mot < rL * sL
  else
    let w0 := rL * cL
    let rhsOc := w0 * (np.mu - w0) - np.epsOpp
    if tag == 3 then (1 - w0) * (1 - w0) < 4 * rhsOc
    else
      let x2Lo :=
        if 0 < rhsOc && 4 * rhsOc ≤ (1 - w0) * (1 - w0) then
          let disc := (1 - w0) * (1 - w0) - 4 * rhsOc
          let sqHi := ratSqrtCeil disc
          let cand := ((1 - w0) - sqHi) / 2
          if np.m3 < cand && cand ≤ (1 - w0) / 2 && cand * (1 - w0 - cand) ≤ rhsOc then cand else np.m3
        else np.m3
      let Bcap := min (op.SoHi + np.etaTorq) (min (2 * op.Mot - rL * sL) (1 - w0 - x2Lo + np.etaTorq))
      let AL := max (rL * cL) (np.q - Bcap)
      let BU := Bcap
      let lo := AL
      let hi := min op.SfHi (min (2 * op.Mf - rL * cL) (np.q - rL * sL))
      if tag == 4 then hi < lo
      else if tag == 0 then
        if !(0 < AL && lo ≤ hi) then false
        else
          let af2 := op.af * op.af; let bf2 := op.bf * op.bf
          let Re2L := if af2 ≤ bf2 then af2 + (bf2 - af2) * sL * sL else af2 + (bf2 - af2) * sU * sU
          let Re2U := if af2 ≤ bf2 then af2 + (bf2 - af2) * sU * sU else af2 + (bf2 - af2) * sL * sL
          let ReL := if op.af == op.bf then (1 : Rat) else ratSqrtFloor Re2L
          let ReU := if op.af == op.bf then (1 : Rat) else ratSqrtCeil Re2U
          if !(0 < ReL && ReL * ReL ≤ Re2L && Re2U ≤ ReU * ReU) then false
          else
            let RL := max 1 (BU / AL)
            let cpsi := ReU * (op.bf / op.af) * RL
            let zL := min ReU (cpsi * sU / cL)
            let k0f := np.k / op.bf; let k1f := np.k / op.af
            let Ceven := 2 * (|af2 - bf2| + 2 * op.af * ReU) + 4 * k0f * cpsi
            let Codd  := 2 * (|bf2 - af2| * sU + 2 * op.bf * cpsi) + 4 * k1f * ReU
            let Ctorq := 2 * (Re2U + bf2 + 2 * op.bf * zL) / cL
            let CL := max Ceven Codd + Ctorq
            if !(cp.Cmin ≤ CL) then false
            else
              let WL := CL / sigL
              let aq := af2 * cL * cL + bf2 * sL * sL
              let xStar := bf2 * sL * sL * np.q / aq
              let xOpt := if xStar < lo then lo else if hi < xStar then hi else xStar
              let H2Min := af2 * cL * cL * xOpt * xOpt + bf2 * sL * sL * (np.q - xOpt) * (np.q - xOpt)
              let req := rU * ReU + (cp.gam / (2 * ReL)) * WL * WL * sU * sU
              req * req ≤ H2Min
      else false

def checkStrayTree (np : NearParams) (cp : CaseParams) (op : OrientParams) :
    StrayTree → Rat → Rat → Rat → Rat → Bool
  | .leaf tag, pL, pU, rL, rU => checkStrayLeaf np cp op tag pL pU rL rU
  | .splitP lo hi, pL, pU, rL, rU =>
    let pm := (pL + pU) / 2
    checkStrayTree np cp op lo pL pm rL rU && checkStrayTree np cp op hi pm pU rL rU
  | .splitR lo hi, pL, pU, rL, rU =>
    let rm := (rL + rU) / 2
    checkStrayTree np cp op lo pL pU rL rm && checkStrayTree np cp op hi pL pU rm rU

/-- Exact quadratic minimum on a closed interval `[lo, hi]`:
for `a > 0, b > 0`, `a x^2 + b (q - x)^2` achieves its global minimum on `[lo, hi]`
at the clamped minimizer `xOpt = clamp(b q / (a + b), lo, hi)`. -/
lemma quad_min_on_Icc {a b q lo hi x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlo : lo ≤ x) (hhi : x ≤ hi) :
    let xStar := b * q / (a + b)
    let xOpt := if xStar < lo then lo else if hi < xStar then hi else xStar
    a * xOpt ^ 2 + b * (q - xOpt) ^ 2 ≤ a * x ^ 2 + b * (q - x) ^ 2 := by
  intro xStar xOpt
  have hab : 0 < a + b := by linarith
  have hcomp : ∀ y : ℝ, a * y ^ 2 + b * (q - y) ^ 2 = (a + b) * (y - xStar) ^ 2 + a * b * q ^ 2 / (a + b) := by
    intro y; simp only [xStar]; field_simp [ne_of_gt hab]; ring
  rw [hcomp xOpt, hcomp x]
  suffices hsq : (xOpt - xStar) ^ 2 ≤ (x - xStar) ^ 2 by nlinarith
  simp only [xOpt]
  split_ifs with h1 h2
  · have : 0 ≤ lo - xStar := by linarith
    have : lo - xStar ≤ x - xStar := by linarith
    nlinarith
  · have : 0 ≤ xStar - hi := by linarith
    have : xStar - hi ≤ xStar - x := by linarith
    nlinarith
  · exact sq_nonneg _

/-- Structural soundness of `checkStrayTree`:
for any folded stray cluster `(p, r, A, B)` satisfying the folded bounds, if `checkStrayTree = true`
then there exists a valid leaf envelope `(CL, sigL, ReL, ReU, cL, sL, sU, RL, zL)` satisfying ALL
derivative, torque, `C_min ≤ CL`, and ideal-penalty inequalities! -/
theorem checkStrayTree_sound {np : NearParams} {cp : CaseParams} {op : OrientParams}
    (haf_pos : (0 : ℝ) < (op.af : ℝ)) (hbf_pos : (0 : ℝ) < (op.bf : ℝ))
    (hpyth : (op.af : ℝ) ^ 2 + (op.bf : ℝ) ^ 2 = 2)
    (hk_pos : (0 : ℝ) < (np.k : ℝ)) (hgam_pos : (0 : ℝ) < (cp.gam : ℝ))
    (hmu_mono : 2 * (np.M : ℝ) - (np.m3 : ℝ) - (np.mu : ℝ) ≤ 0)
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
    (hXopp_ge : (np.m3 : ℝ) ≤ Xopp) (hXopp_le : Xopp ≤ (np.M : ℝ))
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
  induction t with
  | splitP lo hi ihlo ihhi =>
    intro pL pU rL rU hpLm hpUM hrL0 hpL hpU hrL hrU hchk
    unfold checkStrayTree at hchk; rw [Bool.and_eq_true] at hchk
    set pm : Rat := (pL + pU) / 2
    have hpm : (pm : ℝ) = ((pL : ℝ) + (pU : ℝ)) / 2 := by push_cast [pm]; ring
    rcases le_total p (pm : ℝ) with hle | hge
    · exact ihlo pL pm rL rU hpLm (by linarith) hrL0 hpL hle hrL hrU hchk.1
    · exact ihhi pm pU rL rU (by linarith) hpUM hrL0 hge hpU hrL hrU hchk.2
  | splitR lo hi ihlo ihhi =>
    intro pL pU rL rU hpLm hpUM hrL0 hpL hpU hrL hrU hchk
    unfold checkStrayTree at hchk; rw [Bool.and_eq_true] at hchk
    set rm : Rat := (rL + rU) / 2
    have hrm : (rm : ℝ) = ((rL : ℝ) + (rU : ℝ)) / 2 := by push_cast [rm]; ring
    rcases le_total r (rm : ℝ) with hle | hge
    · exact ihlo pL pU rL rm hpLm hpUM hrL0 hpL hpU hrL hle hchk.1
    · exact ihhi pL pU rm rU hpLm hpUM (by linarith) hpL hpU hge hrU hchk.2
  | leaf tag =>
    intro pL pU rL rU hpLm hpUM hrL0 hpL hpU hrL hrU hchk
    unfold checkStrayTree checkStrayLeaf at hchk
    set cL_q : Rat := c6LoQ pU
    set sL_q : Rat := s7Q pL
    set sU_q : Rat := s5UpQ pU
    set sigL_q : Rat := s7Q (2 * (pL - np.alpha))
    have htrig_ok : 0 < cL_q ∧ 0 < sL_q ∧ 0 < sigL_q := by
      by_contra h
      have hf : (0 < cL_q && 0 < sL_q && 0 < sigL_q) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
      simp [hf] at hchk
    have hb_trig : (0 < cL_q && 0 < sL_q && 0 < sigL_q) = true := by
      simp [htrig_ok]
    simp only [hb_trig, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    -- Establish exact real trig inequalities on [pL, pU] ⊆ (0, π/4]:
    have hpL_pos : (0 : ℝ) < (pL : ℝ) := by linarith
    have hpU_le_pi2 : (pU : ℝ) ≤ Real.pi / 2 := by
      have h1 : (pi4UpQ : ℝ) < 1 := by norm_num [pi4UpQ]
      have h2 : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
      linarith
    have hp_nn : 0 ≤ p := by linarith
    have hcL_pos : (0 : ℝ) < (cL_q : ℝ) := by exact_mod_cast htrig_ok.1
    have hsL_pos : (0 : ℝ) < (sL_q : ℝ) := by exact_mod_cast htrig_ok.2.1
    have hsigL_pos : (0 : ℝ) < (sigL_q : ℝ) := by exact_mod_cast htrig_ok.2.2
    have hcL_le_c : (cL_q : ℝ) ≤ Real.cos p := by
      have h1 : (cL_q : ℝ) ≤ Real.cos (pU : ℝ) := by
        rw [show (cL_q : ℝ) = TrigBounds.c6Lo (pU : ℝ) from c6LoQ_cast pU]
        exact TrigBounds.c6Lo_le_cos (by linarith)
      have h2 : Real.cos (pU : ℝ) ≤ Real.cos p :=
        Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
          ⟨by linarith, by linarith [Real.pi_pos]⟩ hpU
      exact le_trans h1 h2
    have hsL_le_s : (sL_q : ℝ) ≤ Real.sin p := by
      have h1 : (sL_q : ℝ) ≤ Real.sin (pL : ℝ) := by
        rw [show (sL_q : ℝ) = TrigBounds.s7 (pL : ℝ) from s7Q_cast pL]
        exact TrigBounds.s7_le_sin (le_of_lt hpL_pos)
      have h2 : Real.sin (pL : ℝ) ≤ Real.sin p :=
        Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith⟩
          ⟨by linarith [Real.pi_pos], by linarith⟩ hpL
      exact le_trans h1 h2
    have hs_le_sU : Real.sin p ≤ (sU_q : ℝ) := by
      have h1 : Real.sin p ≤ Real.sin (pU : ℝ) :=
        Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith⟩
          ⟨by linarith [Real.pi_pos], hpU_le_pi2⟩ hpU
      have h2 : Real.sin (pU : ℝ) ≤ (sU_q : ℝ) := by
        rw [show (sU_q : ℝ) = TrigBounds.s5Up (pU : ℝ) from s5UpQ_cast pU]
        exact TrigBounds.sin_le_s5Up (by linarith)
      exact le_trans h1 h2
    have hsigL_le : (sigL_q : ℝ) ≤ Real.sin (2 * (p - (np.alpha : ℝ))) := by
      have harg_nn : 0 ≤ 2 * ((pL : ℝ) - (np.alpha : ℝ)) := by linarith
      have h1 : (sigL_q : ℝ) ≤ Real.sin (2 * ((pL : ℝ) - (np.alpha : ℝ))) := by
        have hc : (sigL_q : ℝ) = TrigBounds.s7 (2 * ((pL : ℝ) - (np.alpha : ℝ))) := by
          simp only [sigL_q, s7Q_cast]; push_cast; rfl
        rw [hc]; exact TrigBounds.s7_le_sin harg_nn
      have h2 : Real.sin (2 * ((pL : ℝ) - (np.alpha : ℝ))) ≤ Real.sin (2 * (p - (np.alpha : ℝ))) :=
        Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos], by linarith⟩
          ⟨by linarith [Real.pi_pos], by linarith⟩
          (by linarith)
      exact le_trans h1 h2
    have hc_pos : 0 < Real.cos p := lt_of_lt_of_le hcL_pos hcL_le_c
    have hs_pos : 0 < Real.sin p := lt_of_lt_of_le hsL_pos hsL_le_s
    -- Handle empty tags 1, 2, 3, 4 and PASS tag 0!
    by_cases ht1 : tag == 1
    · simp only [ht1, ↓reduceIte, decide_eq_true_eq] at hchk
      have hgt : 2 * (cp.SadjC : ℝ) - (np.q : ℝ) < (rL : ℝ) * ((cL_q : ℝ) + (sL_q : ℝ)) := by exact_mod_cast hchk
      have hle : (rL : ℝ) * ((cL_q : ℝ) + (sL_q : ℝ)) ≤ r * (Real.cos p + Real.sin p) := by nlinarith
      linarith
    · simp only [ht1, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases ht2 : tag == 2
      · simp only [ht2, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with h | h
        · have hgt : (op.Mf : ℝ) < (rL : ℝ) * (cL_q : ℝ) := by exact_mod_cast h
          have hle : (rL : ℝ) * (cL_q : ℝ) ≤ r * Real.cos p := by nlinarith
          linarith
        · have hgt : (op.Mot : ℝ) < (rL : ℝ) * (sL_q : ℝ) := by exact_mod_cast h
          have hle : (rL : ℝ) * (sL_q : ℝ) ≤ r * Real.sin p := by nlinarith
          linarith
      · simp only [ht2, Bool.false_eq_true, ↓reduceIte] at hchk
        set w0 : Rat := rL * cL_q
        set rhsOc : Rat := w0 * (np.mu - w0) - np.epsOpp
        have hw0_le_Xmax : (w0 : ℝ) ≤ Xmax := by
          have : (w0 : ℝ) = (rL : ℝ) * (cL_q : ℝ) := by push_cast [w0]; rfl
          rw [this]; nlinarith
        -- Monotonicity of f(x, y) = y(1-x-y) - x(mu-x) + epsOpp in x:
        -- since 2M - m3 - mu ≤ 0 and w0 ≤ Xmax ≤ M, y = Xopp ≥ m3 => f(w0, Xopp) ≥ f(Xmax, Xopp) ≥ 0!
        have hXopp_oc : (rhsOc : ℝ) ≤ Xopp * (1 - (w0 : ℝ) - Xopp) := by
          have h1 : (Xmax - (w0 : ℝ)) * ((np.mu : ℝ) + Xopp - Xmax - (w0 : ℝ)) ≥ 0 := by
            have : 0 ≤ (np.mu : ℝ) + Xopp - Xmax - (w0 : ℝ) := by linarith
            exact mul_nonneg (by linarith) this
          have hrew : (rhsOc : ℝ) = (w0 : ℝ) * ((np.mu : ℝ) - (w0 : ℝ)) - (np.epsOpp : ℝ) := by
            push_cast [rhsOc]; rfl
          rw [hrew]; nlinarith
        by_cases ht3 : tag == 3
        · simp only [ht3, ↓reduceIte, decide_eq_true_eq] at hchk
          have hgt : (1 - (w0 : ℝ)) * (1 - (w0 : ℝ)) < 4 * (rhsOc : ℝ) := by exact_mod_cast hchk
          -- Complete square: 4 * Xopp * (1 - w0 - Xopp) = (1 - w0)^2 - (1 - w0 - 2 Xopp)^2 ≤ (1 - w0)^2 < 4 rhsOc!
          nlinarith [sq_nonneg (1 - (w0 : ℝ) - 2 * Xopp)]
        · simp only [ht3, Bool.false_eq_true, ↓reduceIte] at hchk
          set x2Lo_q : Rat :=
            if 0 < rhsOc && 4 * rhsOc ≤ (1 - w0) * (1 - w0) then
              let disc := (1 - w0) * (1 - w0) - 4 * rhsOc
              let sqHi := ratSqrtCeil disc
              let cand := ((1 - w0) - sqHi) / 2
              if np.m3 < cand && cand ≤ (1 - w0) / 2 && cand * (1 - w0 - cand) ≤ rhsOc then cand else np.m3
            else np.m3
          have hx2Lo_le_Xopp : (x2Lo_q : ℝ) ≤ Xopp := by
            simp only [x2Lo_q]
            split_ifs with hc1 hc2
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
              have hcand_le_half : (((1 - w0 - ratSqrtCeil ((1 - w0) * (1 - w0) - 4 * rhsOc)) / 2 : Rat) : ℝ) ≤ (1 - (w0 : ℝ)) / 2 := by
                exact_mod_cast hc2.1.2
              have hcand_quad : (((1 - w0 - ratSqrtCeil ((1 - w0) * (1 - w0) - 4 * rhsOc)) / 2 : Rat) : ℝ) *
                  (1 - (w0 : ℝ) - (((1 - w0 - ratSqrtCeil ((1 - w0) * (1 - w0) - 4 * rhsOc)) / 2 : Rat) : ℝ)) ≤ (rhsOc : ℝ) := by
                exact_mod_cast hc2.2
              -- Since Xopp ≤ M ≤ (1 - M)/2 ≤ (1 - w0)/2 and y ↦ y(1 - w0 - y) is strictly increasing on (-∞, (1-w0)/2]:
              by_contra hlt
              push_neg at hlt
              have hXopp_half : Xopp ≤ (1 - (w0 : ℝ)) / 2 := by linarith
              -- (cand - Xopp) * (1 - w0 - cand - Xopp) > 0 => Xopp(1-w0-Xopp) < cand(1-w0-cand) ≤ rhsOc, contradiction!
              have hdiff_pos : 0 < (((1 - w0 - ratSqrtCeil ((1 - w0) * (1 - w0) - 4 * rhsOc)) / 2 : Rat) : ℝ) - Xopp := by linarith
              have hsum_pos : 0 < 1 - (w0 : ℝ) - (((1 - w0 - ratSqrtCeil ((1 - w0) * (1 - w0) - 4 * rhsOc)) / 2 : Rat) : ℝ) - Xopp := by linarith
              nlinarith
            · exact hXopp_ge
            · exact hXopp_ge
          set Bcap_q : Rat := min (op.SoHi + np.etaTorq) (min (2 * op.Mot - rL * sL_q) (1 - w0 - x2Lo_q + np.etaTorq))
          set AL_q : Rat := max (rL * cL_q) (np.q - Bcap_q)
          set lo_q : Rat := AL_q
          set hi_q : Rat := min op.SfHi (min (2 * op.Mf - rL * cL_q) (np.q - rL * sL_q))
          have hB_le_Bcap : B ≤ (Bcap_q : ℝ) := by
            simp only [Bcap_q, Rat.cast_min, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one]
            refine le_min hB_hi1 (le_min ?_ ?_)
            · have : (rL : ℝ) * (sL_q : ℝ) ≤ r * Real.sin p := by nlinarith
              linarith
            · linarith
          have hAL_le_A : (AL_q : ℝ) ≤ A := by
            simp only [AL_q, Rat.cast_max, Rat.cast_mul, Rat.cast_sub]
            exact max_le (by nlinarith) (by linarith)
          -- Construct reduced pair (A', B') with A' + B' = q, 0 ≤ A' ≤ A, 0 ≤ B' ≤ B, A' ∈ [lo_q, hi_q]!
          let A' : ℝ := max (r * Real.cos p) ((np.q : ℝ) - B)
          let B' : ℝ := (np.q : ℝ) - A'
          have hA'_le_A : A' ≤ A := max_le hA_lo (by linarith)
          have hB'_le_B : B' ≤ B := by simp only [B', A']; linarith [le_max_right (r * Real.cos p) ((np.q : ℝ) - B)]
          have hB'_ge_rs : r * Real.sin p ≤ B' := by
            simp only [B', A']
            have h1 : r * Real.cos p + r * Real.sin p ≤ (np.q : ℝ) := by linarith
            have h2 : max (r * Real.cos p) ((np.q : ℝ) - B) ≤ (np.q : ℝ) - r * Real.sin p :=
              max_le (by linarith) (by linarith)
            linarith
          have hlo_le_A' : (lo_q : ℝ) ≤ A' := by
            simp only [lo_q, AL_q, A', Rat.cast_max, Rat.cast_mul, Rat.cast_sub]
            exact max_le (le_trans (by nlinarith) (le_max_left _ _)) (le_trans (by linarith) (le_max_right _ _))
          have hA'_le_hi : A' ≤ (hi_q : ℝ) := by
            simp only [hi_q, Rat.cast_min, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
            refine le_min (le_trans hA'_le_A hA_hi1) (le_min ?_ ?_)
            · have : (rL : ℝ) * (cL_q : ℝ) ≤ r * Real.cos p := by nlinarith
              linarith
            · have : (rL : ℝ) * (sL_q : ℝ) ≤ r * Real.sin p := by nlinarith
              linarith
          by_cases ht4 : tag == 4
          · simp only [ht4, ↓reduceIte, decide_eq_true_eq] at hchk
            have hgt : (hi_q : ℝ) < (lo_q : ℝ) := by exact_mod_cast hchk
            linarith
          · simp only [ht4, Bool.false_eq_true, ↓reduceIte] at hchk
            by_cases ht0 : tag == 0
            · simp only [ht0, ↓reduceIte] at hchk
              have hAL_lo : 0 < AL_q ∧ lo_q ≤ hi_q := by
                by_contra h
                have hf : (0 < AL_q && lo_q ≤ hi_q) = false := by
                  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
                simp [hf] at hchk
              have hb_al : (0 < AL_q && lo_q ≤ hi_q) = true := by simp [hAL_lo]
              simp only [hb_al, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
              set af2_q : Rat := op.af * op.af
              set bf2_q : Rat := op.bf * op.bf
              set Re2L_q : Rat := if af2_q ≤ bf2_q then af2_q + (bf2_q - af2_q) * sL_q * sL_q else af2_q + (bf2_q - af2_q) * sU_q * sU_q
              set Re2U_q : Rat := if af2_q ≤ bf2_q then af2_q + (bf2_q - af2_q) * sU_q * sU_q else af2_q + (bf2_q - af2_q) * sL_q * sL_q
              set ReL_q : Rat := if op.af == op.bf then (1 : Rat) else ratSqrtFloor Re2L_q
              set ReU_q : Rat := if op.af == op.bf then (1 : Rat) else ratSqrtCeil Re2U_q
              have hRe_ok : 0 < ReL_q ∧ ReL_q * ReL_q ≤ Re2L_q ∧ Re2U_q ≤ ReU_q * ReU_q := by
                by_contra h
                have hf : (0 < ReL_q && ReL_q * ReL_q ≤ Re2L_q && Re2U_q ≤ ReU_q * ReU_q) = false := by
                  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
                simp [hf] at hchk
              have hb_re : (0 < ReL_q && ReL_q * ReL_q ≤ Re2L_q && Re2U_q ≤ ReU_q * ReU_q) = true := by simp [hRe_ok]
              simp only [hb_re, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
              set RL_q : Rat := max 1 (Bcap_q / AL_q)
              set cpsi_q : Rat := ReU_q * (op.bf / op.af) * RL_q
              set zL_q : Rat := min ReU_q (cpsi_q * sU_q / cL_q)
              set k0f_q : Rat := np.k / op.bf
              set k1f_q : Rat := np.k / op.af
              set Ceven_q : Rat := 2 * (|af2_q - bf2_q| + 2 * op.af * ReU_q) + 4 * k0f_q * cpsi_q
              set Codd_q  : Rat := 2 * (|bf2_q - af2_q| * sU_q + 2 * op.bf * cpsi_q) + 4 * k1f_q * ReU_q
              set Ctorq_q : Rat := 2 * (Re2U_q + bf2_q + 2 * op.bf * zL_q) / cL_q
              set CL_q : Rat := max Ceven_q Codd_q + Ctorq_q
              have hCmin_le : cp.Cmin ≤ CL_q := by
                by_contra h
                have hf : (decide (cp.Cmin ≤ CL_q)) = false := decide_eq_false h
                simp [hf] at hchk
              have hb_cm : decide (cp.Cmin ≤ CL_q) = true := decide_eq_true hCmin_le
              simp only [hb_cm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
              -- Now deduce all real inequalities!
              set c := Real.cos p
              set s := Real.sin p
              set Re := Real.sqrt ((op.af : ℝ) ^ 2 * c ^ 2 + (op.bf : ℝ) ^ 2 * s ^ 2)
              set Hr := Real.sqrt ((op.af : ℝ) ^ 2 * c ^ 2 * A ^ 2 + (op.bf : ℝ) ^ 2 * s ^ 2 * B ^ 2)
              have hRe2_eq : (op.af : ℝ) ^ 2 * c ^ 2 + (op.bf : ℝ) ^ 2 * s ^ 2 =
                  (op.af : ℝ) ^ 2 + ((op.bf : ℝ) ^ 2 - (op.af : ℝ) ^ 2) * s ^ 2 := by
                have hcs := Real.sin_sq_add_cos_sq p
                nlinarith
              have hRe2_bounds : (Re2L_q : ℝ) ≤ (op.af : ℝ) ^ 2 * c ^ 2 + (op.bf : ℝ) ^ 2 * s ^ 2 ∧
                  (op.af : ℝ) ^ 2 * c ^ 2 + (op.bf : ℝ) ^ 2 * s ^ 2 ≤ (Re2U_q : ℝ) := by
                rw [hRe2_eq]
                simp only [Re2L_q, Re2U_q, af2_q, bf2_q]
                split_ifs with hle
                · have hle_r : (op.af : ℝ) ^ 2 ≤ (op.bf : ℝ) ^ 2 := by
                    have h : ((op.af * op.af : Rat) : ℝ) ≤ ((op.bf * op.bf : Rat) : ℝ) := by exact_mod_cast hle
                    push_cast at h; nlinarith
                  push_cast; constructor <;> nlinarith
                · have hgt_r : (op.bf : ℝ) ^ 2 < (op.af : ℝ) ^ 2 := by
                    have h : ((op.bf * op.bf : Rat) : ℝ) < ((op.af * op.af : Rat) : ℝ) := by exact_mod_cast (lt_of_not_ge hle)
                    push_cast at h; nlinarith
                  push_cast; constructor <;> nlinarith
              have hReL_pos : (0 : ℝ) < (ReL_q : ℝ) := by exact_mod_cast hRe_ok.1
              have hReL_le_Re : (ReL_q : ℝ) ≤ Re := by
                have h1 : (ReL_q : ℝ) ^ 2 ≤ (Re2L_q : ℝ) := by
                  have h : ((ReL_q * ReL_q : Rat) : ℝ) ≤ (Re2L_q : ℝ) := by exact_mod_cast hRe_ok.2.1
                  push_cast at h; nlinarith
                have h2 : (ReL_q : ℝ) ^ 2 ≤ (op.af : ℝ) ^ 2 * c ^ 2 + (op.bf : ℝ) ^ 2 * s ^ 2 := le_trans h1 hRe2_bounds.1
                rw [show Re = Real.sqrt _ from rfl]
                exact (Real.le_sqrt (le_of_lt hReL_pos) (by positivity)).mpr h2
              have hRe_pos : 0 < Re := lt_of_lt_of_le hReL_pos hReL_le_Re
              have hReU_nn : (0 : ℝ) ≤ (ReU_q : ℝ) := by
                simp only [ReU_q]
                split_ifs
                · norm_num
                · have hRe2U_nn : (0 : Rat) ≤ Re2U_q := by
                    have h : (0 : ℝ) ≤ (Re2U_q : ℝ) := le_trans (by positivity) hRe2_bounds.2
                    exact_mod_cast h
                  exact_mod_cast (ratSqrtCeil_spec hRe2U_nn).1
              have hRe_le_ReU : Re ≤ (ReU_q : ℝ) := by
                have h1 : (Re2U_q : ℝ) ≤ (ReU_q : ℝ) ^ 2 := by
                  have h : (Re2U_q : ℝ) ≤ ((ReU_q * ReU_q : Rat) : ℝ) := by exact_mod_cast hRe_ok.2.2
                  push_cast at h; nlinarith
                rw [show Re = Real.sqrt _ from rfl]
                exact Real.sqrt_le_iff.mpr ⟨hReU_nn, le_trans hRe2_bounds.2 h1⟩
              have hAL_pos : (0 : ℝ) < (AL_q : ℝ) := by exact_mod_cast hAL_lo.1
              have hA_pos : 0 < A := lt_of_lt_of_le hAL_pos hAL_le_A
              have hRL_ge1 : (1 : ℝ) ≤ (RL_q : ℝ) := by
                simp only [RL_q, Rat.cast_max, Rat.cast_one]; exact le_max_left _ _
              have hBA_le_RL : B / A ≤ (RL_q : ℝ) := by
                have hB_nn : 0 ≤ B := le_trans (mul_nonneg hr_nn (le_of_lt hs_pos)) hB_lo
                have h1 : B / A ≤ (Bcap_q : ℝ) / (AL_q : ℝ) := by
                  rw [div_le_div_iff₀ hA_pos hAL_pos]; nlinarith
                calc B / A ≤ (Bcap_q : ℝ) / (AL_q : ℝ) := h1
                  _ ≤ (RL_q : ℝ) := by simp only [RL_q, Rat.cast_max, Rat.cast_div]; exact le_max_right _ _
              have hcpsi_ge : Re * ((op.bf : ℝ) / (op.af : ℝ)) * (RL_q : ℝ) ≤ (cpsi_q : ℝ) := by
                have h1 : 0 ≤ (op.bf : ℝ) / (op.af : ℝ) * (RL_q : ℝ) := by positivity
                have h2 : (cpsi_q : ℝ) = (ReU_q : ℝ) * ((op.bf : ℝ) / (op.af : ℝ)) * (RL_q : ℝ) := by
                  push_cast [cpsi_q]; ring
                rw [h2]; nlinarith
              have hzL_nn : (0 : ℝ) ≤ (zL_q : ℝ) := by
                simp only [zL_q, Rat.cast_min, Rat.cast_div, Rat.cast_mul]
                refine le_min hReU_nn ?_
                have hcpsi_nn : (0 : ℝ) ≤ (cpsi_q : ℝ) := le_trans (by positivity) hcpsi_ge
                have hsU_nn : (0 : ℝ) ≤ (sU_q : ℝ) := le_trans (le_of_lt hs_pos) hs_le_sU
                positivity
              have hzL_ge : min Re (Re * ((op.bf : ℝ) / (op.af : ℝ)) * (RL_q : ℝ) * s / c) ≤ (zL_q : ℝ) := by
                simp only [zL_q, Rat.cast_min, Rat.cast_div, Rat.cast_mul]
                refine le_min (le_trans (min_le_left _ _) hRe_le_ReU) ?_
                refine le_trans (min_le_right _ _) ?_
                rw [div_le_div_iff₀ hc_pos hcL_pos]
                have hnum : Re * ((op.bf : ℝ) / (op.af : ℝ)) * (RL_q : ℝ) * s ≤ (cpsi_q : ℝ) * (sU_q : ℝ) := by
                  have h1 : 0 ≤ Re * ((op.bf : ℝ) / (op.af : ℝ)) * (RL_q : ℝ) := by positivity
                  nlinarith
                have hcs : 0 ≤ (cpsi_q : ℝ) * (sU_q : ℝ) := le_trans (by positivity) hnum
                nlinarith
              have hCtorq_ge : 2 * (Re ^ 2 + (op.bf : ℝ) ^ 2 + 2 * (op.bf : ℝ) * (zL_q : ℝ)) / c ≤ (Ctorq_q : ℝ) := by
                have hRe_sq : Re ^ 2 ≤ (Re2U_q : ℝ) := by
                  rw [Real.sq_sqrt (by positivity)]; exact hRe2_bounds.2
                have hCtorq_cast : (Ctorq_q : ℝ) = 2 * ((Re2U_q : ℝ) + (op.bf : ℝ) ^ 2 + 2 * (op.bf : ℝ) * (zL_q : ℝ)) / (cL_q : ℝ) := by
                  push_cast [Ctorq_q, bf2_q]; ring
                rw [hCtorq_cast, div_le_div_iff₀ hc_pos hcL_pos]
                nlinarith
              have hCeven_ge : 2 * (|(op.af : ℝ) ^ 2 - (op.bf : ℝ) ^ 2| + 2 * (op.af : ℝ) * Re) +
                  4 * ((np.k : ℝ) / (op.bf : ℝ)) * (Re * ((op.bf : ℝ) / (op.af : ℝ)) * (RL_q : ℝ)) ≤ (Ceven_q : ℝ) := by
                have hcast : (Ceven_q : ℝ) = 2 * (|(op.af : ℝ) ^ 2 - (op.bf : ℝ) ^ 2| + 2 * (op.af : ℝ) * (ReU_q : ℝ)) +
                    4 * ((np.k : ℝ) / (op.bf : ℝ)) * (cpsi_q : ℝ) := by
                  simp only [Ceven_q, af2_q, bf2_q, k0f_q]; push_cast; ring_nf
                rw [hcast]
                have hk0 : 0 ≤ 4 * ((np.k : ℝ) / (op.bf : ℝ)) := by positivity
                nlinarith
              have hCodd_ge : 2 * (|(op.bf : ℝ) ^ 2 - (op.af : ℝ) ^ 2| * s + 2 * (op.bf : ℝ) * (Re * ((op.bf : ℝ) / (op.af : ℝ)) * (RL_q : ℝ))) +
                  4 * ((np.k : ℝ) / (op.af : ℝ)) * Re ≤ (Codd_q : ℝ) := by
                have hcast : (Codd_q : ℝ) = 2 * (|(op.bf : ℝ) ^ 2 - (op.af : ℝ) ^ 2| * (sU_q : ℝ) + 2 * (op.bf : ℝ) * (cpsi_q : ℝ)) +
                    4 * ((np.k : ℝ) / (op.af : ℝ)) * (ReU_q : ℝ) := by
                  simp only [Codd_q, af2_q, bf2_q, k1f_q]; push_cast; ring_nf
                rw [hcast]
                have hk1 : 0 ≤ 4 * ((np.k : ℝ) / (op.af : ℝ)) := by positivity
                nlinarith [abs_nonneg ((op.bf : ℝ) ^ 2 - (op.af : ℝ) ^ 2)]
              -- Ideal penalty check: Hr ≥ req_real ≥ r * Re + (gam / (2*Re)) * (CL/sigL)^2 * s^2!
              have hHr_ge : r * Re + ((cp.gam : ℝ) / (2 * Re)) * ((CL_q : ℝ) / (sigL_q : ℝ)) ^ 2 * s ^ 2 ≤ Hr := by
                set WL_q : Rat := CL_q / sigL_q
                set aq_q : Rat := af2_q * cL_q * cL_q + bf2_q * sL_q * sL_q
                set xStar_q : Rat := bf2_q * sL_q * sL_q * np.q / aq_q
                set xOpt_q : Rat := if xStar_q < lo_q then lo_q else if hi_q < xStar_q then hi_q else xStar_q
                set H2Min_q : Rat := af2_q * cL_q * cL_q * xOpt_q * xOpt_q + bf2_q * sL_q * sL_q * (np.q - xOpt_q) * (np.q - xOpt_q)
                set req_q : Rat := rU * ReU_q + (cp.gam / (2 * ReL_q)) * WL_q * WL_q * sU_q * sU_q
                have hreq_le_H2 : (req_q : ℝ) ^ 2 ≤ (H2Min_q : ℝ) := by
                  have h : ((req_q * req_q : Rat) : ℝ) ≤ (H2Min_q : ℝ) := by exact_mod_cast hchk
                  push_cast at h; nlinarith
                -- quad_min_on_Icc gives H2Min_q ≤ a_q_c * A'^2 + b_q_s * (q - A')^2 ≤ Hr^2!
                have hquad : (H2Min_q : ℝ) ≤ (op.af : ℝ) ^ 2 * (cL_q : ℝ) ^ 2 * A' ^ 2 + (op.bf : ℝ) ^ 2 * (sL_q : ℝ) ^ 2 * B' ^ 2 := by
                  have hq := quad_min_on_Icc (a := (op.af : ℝ) ^ 2 * (cL_q : ℝ) ^ 2)
                    (b := (op.bf : ℝ) ^ 2 * (sL_q : ℝ) ^ 2) (q := (np.q : ℝ))
                    (lo := (lo_q : ℝ)) (hi := (hi_q : ℝ)) (x := A')
                    (by positivity) (by positivity) hlo_le_A' hA'_le_hi
                  have hxStar_cast : (xStar_q : ℝ) = ((op.bf : ℝ) ^ 2 * (sL_q : ℝ) ^ 2) * (np.q : ℝ) /
                      ((op.af : ℝ) ^ 2 * (cL_q : ℝ) ^ 2 + (op.bf : ℝ) ^ 2 * (sL_q : ℝ) ^ 2) := by
                    simp only [xStar_q, aq_q, af2_q, bf2_q]; push_cast; ring
                  have hxOpt_cast : (xOpt_q : ℝ) =
                      if ((op.bf : ℝ) ^ 2 * (sL_q : ℝ) ^ 2) * (np.q : ℝ) /
                          ((op.af : ℝ) ^ 2 * (cL_q : ℝ) ^ 2 + (op.bf : ℝ) ^ 2 * (sL_q : ℝ) ^ 2) < (lo_q : ℝ) then (lo_q : ℝ)
                      else if (hi_q : ℝ) < ((op.bf : ℝ) ^ 2 * (sL_q : ℝ) ^ 2) * (np.q : ℝ) /
                          ((op.af : ℝ) ^ 2 * (cL_q : ℝ) ^ 2 + (op.bf : ℝ) ^ 2 * (sL_q : ℝ) ^ 2) then (hi_q : ℝ)
                      else ((op.bf : ℝ) ^ 2 * (sL_q : ℝ) ^ 2) * (np.q : ℝ) /
                          ((op.af : ℝ) ^ 2 * (cL_q : ℝ) ^ 2 + (op.bf : ℝ) ^ 2 * (sL_q : ℝ) ^ 2) := by
                    simp only [xOpt_q, ← hxStar_cast]
                    split_ifs with h1 h2 h3
                    · rfl
                    · exact absurd (by exact_mod_cast h1 : (xStar_q : ℝ) < (lo_q : ℝ)) h2
                    · exact absurd (by exact_mod_cast h2 : xStar_q < lo_q) h1
                    · rfl
                    · exact absurd (by exact_mod_cast h3 : (hi_q : ℝ) < (xStar_q : ℝ)) ‹_›
                    · exact absurd (by exact_mod_cast ‹_› : hi_q < xStar_q) h3
                    · rfl
                  have hH2_cast : (H2Min_q : ℝ) =
                      ((op.af : ℝ) ^ 2 * (cL_q : ℝ) ^ 2) * (xOpt_q : ℝ) ^ 2 +
                      ((op.bf : ℝ) ^ 2 * (sL_q : ℝ) ^ 2) * ((np.q : ℝ) - (xOpt_q : ℝ)) ^ 2 := by
                    simp only [H2Min_q, af2_q, bf2_q]; push_cast; ring
                  rw [hH2_cast, hxOpt_cast]
                  exact hq
                have hHr2_ge : (H2Min_q : ℝ) ≤ (op.af : ℝ) ^ 2 * c ^ 2 * A ^ 2 + (op.bf : ℝ) ^ 2 * s ^ 2 * B ^ 2 := by
                  have hA'_nn : 0 ≤ A' := le_trans (mul_nonneg hr_nn (le_of_lt hc_pos)) (le_max_left _ _)
                  have hB'_nn : 0 ≤ B' := le_trans (mul_nonneg hr_nn (le_of_lt hs_pos)) hB'_ge_rs
                  have h1 : (op.af : ℝ) ^ 2 * (cL_q : ℝ) ^ 2 * A' ^ 2 ≤ (op.af : ℝ) ^ 2 * c ^ 2 * A ^ 2 := by
                    have hca : (cL_q : ℝ) * A' ≤ c * A := by nlinarith
                    have : ((cL_q : ℝ) * A') ^ 2 ≤ (c * A) ^ 2 := by nlinarith
                    have : (op.af : ℝ) ^ 2 * ((cL_q : ℝ) * A') ^ 2 ≤ (op.af : ℝ) ^ 2 * (c * A) ^ 2 :=
                      mul_le_mul_of_nonneg_left this (sq_nonneg _)
                    linarith
                  have h2 : (op.bf : ℝ) ^ 2 * (sL_q : ℝ) ^ 2 * B' ^ 2 ≤ (op.bf : ℝ) ^ 2 * s ^ 2 * B ^ 2 := by
                    have hsb : (sL_q : ℝ) * B' ≤ s * B := by nlinarith
                    have : ((sL_q : ℝ) * B') ^ 2 ≤ (s * B) ^ 2 := by nlinarith
                    have : (op.bf : ℝ) ^ 2 * ((sL_q : ℝ) * B') ^ 2 ≤ (op.bf : ℝ) ^ 2 * (s * B) ^ 2 :=
                      mul_le_mul_of_nonneg_left this (sq_nonneg _)
                    linarith
                  linarith
                have hreq_ge : r * Re + ((cp.gam : ℝ) / (2 * Re)) * ((CL_q : ℝ) / (sigL_q : ℝ)) ^ 2 * s ^ 2 ≤ (req_q : ℝ) := by
                  have hreq_cast : (req_q : ℝ) = (rU : ℝ) * (ReU_q : ℝ) +
                      ((cp.gam : ℝ) / (2 * (ReL_q : ℝ))) * ((CL_q : ℝ) / (sigL_q : ℝ)) ^ 2 * (sU_q : ℝ) ^ 2 := by
                    simp only [req_q, WL_q]; push_cast; ring
                  rw [hreq_cast]
                  have h1 : r * Re ≤ (rU : ℝ) * (ReU_q : ℝ) := by nlinarith
                  have h2 : (cp.gam : ℝ) / (2 * Re) ≤ (cp.gam : ℝ) / (2 * (ReL_q : ℝ)) := by
                    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
                  have h3 : s ^ 2 ≤ (sU_q : ℝ) ^ 2 := by nlinarith
                  have h4 : 0 ≤ ((CL_q : ℝ) / (sigL_q : ℝ)) ^ 2 := sq_nonneg _
                  have h5 : 0 ≤ (cp.gam : ℝ) / (2 * (ReL_q : ℝ)) := by positivity
                  nlinarith
                have hreq_nn : 0 ≤ r * Re + ((cp.gam : ℝ) / (2 * Re)) * ((CL_q : ℝ) / (sigL_q : ℝ)) ^ 2 * s ^ 2 := by positivity
                have hsq_le : (r * Re + ((cp.gam : ℝ) / (2 * Re)) * ((CL_q : ℝ) / (sigL_q : ℝ)) ^ 2 * s ^ 2) ^ 2 ≤
                    (op.af : ℝ) ^ 2 * c ^ 2 * A ^ 2 + (op.bf : ℝ) ^ 2 * s ^ 2 * B ^ 2 := by
                  have : (r * Re + ((cp.gam : ℝ) / (2 * Re)) * ((CL_q : ℝ) / (sigL_q : ℝ)) ^ 2 * s ^ 2) ^ 2 ≤ (req_q : ℝ) ^ 2 := by nlinarith
                  linarith
                exact (Real.le_sqrt hreq_nn (by positivity)).mpr hsq_le
              refine ⟨(CL_q : ℝ), (sigL_q : ℝ), (RL_q : ℝ), (zL_q : ℝ), (cL_q : ℝ),
                hsigL_pos, hsigL_le, by exact_mod_cast hCmin_le,
                hcL_pos, hcL_le_c, hRL_ge1, hBA_le_RL, hA_pos,
                hzL_nn, hzL_ge, ?_, ?_, hHr_ge⟩
              · have hCL_cast : (CL_q : ℝ) = max (Ceven_q : ℝ) (Codd_q : ℝ) + (Ctorq_q : ℝ) := by
                  simp only [CL_q, Rat.cast_add, Rat.cast_max]
                rw [hCL_cast]; linarith [le_max_left (Ceven_q : ℝ) (Codd_q : ℝ)]
              · have hCL_cast : (CL_q : ℝ) = max (Ceven_q : ℝ) (Codd_q : ℝ) + (Ctorq_q : ℝ) := by
                  simp only [CL_q, Rat.cast_add, Rat.cast_max]
                rw [hCL_cast]; linarith [le_max_right (Ceven_q : ℝ) (Codd_q : ℝ)]
            · simp [ht0] at hchk

end KuramotoSync.NearChecker

