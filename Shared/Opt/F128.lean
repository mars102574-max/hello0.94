import FastArith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

namespace Buthe.StageTwo.Opt

open Native Enclosure Finset FastStage2 Filter
open scoped Topology

/-! # Fast 128-bit Shift Fixed-Point Engine (`F128`)

Two-field fixed-point intervals (`c / 2^128 ± r / 2^128`) with:
- shift-based multiplication (`>>> 128`) instead of division,
- exact zero-radius conversion from Q80 coordinates (`n <<< 48`),
- depth-7 balanced binary tree trig lookup (7 kernel steps vs O(n) `Array` list scan),
- shift-based 7-term Taylor `cosSin128` and 2-term `deltaRotate128`,
- fast local `log1p128` and `arctanSmall128` (no binary-splitting per endpoint),
- 128-bit Kronecker packed dot product (`kronDot128`).
-/

abbrev BITS : Nat := 128
abbrev Q : Nat := 2 ^ BITS

theorem q_pos : 0 < Q := by decide
theorem q_eq_Q128 : Q = Q128 := rfl

structure F128 where
  c : Int
  r : Nat
  deriving Repr, DecidableEq

namespace F128

def Encloses (a : F128) (x : ℝ) : Prop :=
  |x - (a.c : ℝ) / (Q : Nat)| ≤ (a.r : ℝ) / (Q : Nat)

@[inline] def zero : F128 := ⟨0, 0⟩
@[inline] def ofInt (k : Int) : F128 := ⟨k <<< BITS, 0⟩
@[inline] def ofQ80 (n : Nat) : F128 := ⟨(n : Int) <<< 48, 0⟩
@[inline] def ofFx128 (a : Fx) : F128 := ⟨a.c, a.r⟩
@[inline] def ofFx244 (a : Fx) : F128 := ⟨a.c >>> 116, (a.r >>> 116) + 2⟩
@[inline] def add (a b : F128) : F128 := ⟨a.c + b.c, a.r + b.r⟩
@[inline] def sub (a b : F128) : F128 := ⟨a.c - b.c, a.r + b.r⟩
@[inline] def neg (a : F128) : F128 := ⟨-a.c, a.r⟩
@[inline] def smul (k : Int) (a : F128) : F128 := ⟨k * a.c, k.natAbs * a.r⟩
@[inline] def addRad (a : F128) (d : Nat) : F128 := ⟨a.c, a.r + d⟩
@[inline] def absBound (a : F128) : Nat := a.c.natAbs + a.r

@[inline] def mul (a b : F128) : F128 :=
  ⟨(a.c * b.c) >>> BITS,
    ((a.c.natAbs * b.r + b.c.natAbs * a.r + a.r * b.r) >>> BITS) + 2⟩

@[inline] def divNat (k : Nat) (a : F128) : F128 :=
  ⟨a.c / (k : Int), a.r / k + 2⟩

@[inline] def divPow2 (s : Nat) (a : F128) : F128 :=
  ⟨a.c >>> s, (a.r >>> s) + 2⟩

@[inline] def ofRat (neg : Bool) (a b : Nat) : F128 :=
  ⟨((if neg then -(a : Int) else a) <<< BITS) / (b : Int), 1⟩

@[inline] def ofEncl (e : Encl) : Option F128 :=
  if Nat.ble 1 e.cd && Nat.ble 1 e.rd then
    some ⟨((if e.neg then -(e.cn : Int) else e.cn) <<< BITS) / (e.cd : Int),
      ((e.rn <<< BITS) / e.rd) + 2⟩
  else none

@[inline] def ofBounds (a b : Nat) : F128 :=
  ⟨((a + b) >>> 1 : Nat), b - ((a + b) >>> 1)⟩

@[inline] def invPos (X : F128) : Option F128 :=
  if decide ((X.r : Int) < X.c) then
    let cN := X.c.toNat
    let lo := cN - X.r
    let hi := cN + X.r
    some (ofBounds ((1 <<< 256) / hi) (((1 <<< 256) + lo - 1) / lo))
  else none

@[inline] def inv (X : F128) : Option F128 :=
  if X.c < 0 then (invPos (neg X)).map neg else invPos X

@[inline] def sqrt (X : F128) : F128 :=
  ofBounds (Nat.sqrt ((X.c - X.r).toNat <<< BITS)) (Nat.sqrt ((X.c + X.r).toNat <<< BITS) + 1)

/-! ### Soundness lemmas for `F128` -/

theorem zero_encloses : zero.Encloses 0 := by
  simp [Encloses, zero]

theorem ofInt_encloses (k : Int) : (ofInt k).Encloses k := by
  simp only [Encloses, ofInt, Int.shiftLeft_eq, Q, BITS]
  push_cast
  have hpow : (340282366920938463463374607431768211456 : ℝ) ≠ 0 := by norm_num
  rw [mul_div_cancel_right₀ _ hpow, sub_self, abs_zero, zero_div]

theorem ofQ80_encloses (n : Nat) : (ofQ80 n).Encloses (sfrac false n (2 ^ 80)) := by
  simp only [Encloses, ofQ80, sfrac_false_div, Int.shiftLeft_eq, Q, BITS]
  push_cast
  have h1 : (n : ℝ) * 281474976710656 / 340282366920938463463374607431768211456 =
      (n : ℝ) / 1208925819614629174706176 := by ring
  rw [h1, sub_self, abs_zero, zero_div]

theorem ofFx128_encloses {a : Fx} {x : ℝ} (h : a.Encloses Q128 x) : (ofFx128 a).Encloses x :=
  h.1

theorem ofFx244_encloses {a : Fx} {x : ℝ} (h : a.Encloses (2 ^ 244) x) :
    (ofFx244 a).Encloses x := by
  have h244 : ((2 ^ 244 : ℕ) : ℝ) = ((2 ^ 116 : ℕ) : ℝ) * ((Q : ℕ) : ℝ) := by
    simp only [Q, BITS]; norm_num
  have hQR : (0 : ℝ) < (Q : ℕ) := by exact_mod_cast q_pos
  have h116 : 0 < 2 ^ 116 := by positivity
  have h116R : (0 : ℝ) < (2 ^ 116 : ℕ) := by exact_mod_cast h116
  have ha : |x - (a.c : ℝ) / (2 ^ 116 : ℕ) / (Q : ℕ)| ≤ (a.r : ℝ) / (2 ^ 116 : ℕ) / (Q : ℕ) := by
    simpa only [h244, div_mul_eq_div_div] using h.1
  have hfloor : |(a.c : ℝ) / (2 ^ 116 : ℕ) / (Q : ℕ) - ((a.c >>> 116 : Int) : ℝ) / (Q : ℕ)| ≤ 1 / (Q : ℕ) := by
    rw [Int.shiftRight_eq_div_pow]
    have ⟨h1, h2⟩ := Fx.intDiv_bounds a.c h116
    rw [← sub_div, abs_div, abs_of_pos hQR, div_le_div_iff_of_pos_right hQR, abs_le]
    constructor <;> linarith
  have hrad : (a.r : ℝ) / (2 ^ 116 : ℕ) ≤ ((a.r >>> 116 : Nat) : ℝ) + 1 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Fx.natDiv_bound a.r h116
  change |x - ((a.c >>> 116 : Int) : ℝ) / (Q : ℕ)| ≤ (((a.r >>> 116) + 2 : ℕ) : ℝ) / (Q : ℕ)
  calc |x - ((a.c >>> 116 : Int) : ℝ) / (Q : ℕ)|
      ≤ |x - (a.c : ℝ) / (2 ^ 116 : ℕ) / (Q : ℕ)| +
        |(a.c : ℝ) / (2 ^ 116 : ℕ) / (Q : ℕ) - ((a.c >>> 116 : Int) : ℝ) / (Q : ℕ)| := abs_sub_le _ _ _
    _ ≤ (a.r : ℝ) / (2 ^ 116 : ℕ) / (Q : ℕ) + 1 / (Q : ℕ) := add_le_add ha hfloor
    _ ≤ (((a.r >>> 116 : Nat) : ℝ) + 1) / (Q : ℕ) + 1 / (Q : ℕ) := by gcongr
    _ = (((a.r >>> 116) + 2 : ℕ) : ℝ) / (Q : ℕ) := by push_cast; ring

theorem add_encloses {a b : F128} {x y : ℝ} (ha : a.Encloses x) (hb : b.Encloses y) :
    (a.add b).Encloses (x + y) := by
  simp only [Encloses, add, Int.cast_add, Nat.cast_add, add_div]
  exact Fx.abs_add_sub_le ha hb

theorem neg_encloses {a : F128} {x : ℝ} (ha : a.Encloses x) :
    a.neg.Encloses (-x) := by
  simp only [Encloses, neg, Int.cast_neg, neg_div, sub_neg_eq_add]
  have : -x + (a.c : ℝ) / (Q : ℕ) = -(x - (a.c : ℝ) / (Q : ℕ)) := by ring
  rw [this, abs_neg]
  exact ha

theorem sub_encloses {a b : F128} {x y : ℝ} (ha : a.Encloses x) (hb : b.Encloses y) :
    (a.sub b).Encloses (x - y) := by
  rw [sub_eq_add_neg]
  have h := add_encloses ha (neg_encloses hb)
  simpa only [sub, add, neg, Int.sub_eq_add_neg] using h

theorem smul_encloses (k : Int) {a : F128} {x : ℝ} (ha : a.Encloses x) :
    (a.smul k).Encloses (k * x) := by
  simp only [Encloses, smul, Int.cast_mul, Nat.cast_mul, mul_div_assoc]
  rw [← mul_sub, abs_mul, Nat.cast_natAbs, Int.cast_abs]
  exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)

theorem addRad_encloses {a : F128} {x y : ℝ} {d : Nat} (ha : a.Encloses x)
    (hxy : |y - x| ≤ (d : ℝ) / (Q : Nat)) : (a.addRad d).Encloses y := by
  simp only [Encloses, addRad, Nat.cast_add, add_div]
  calc |y - (a.c : ℝ) / (Q : Nat)|
      ≤ |y - x| + |x - (a.c : ℝ) / (Q : Nat)| := abs_sub_le _ _ _
    _ ≤ (d : ℝ) / (Q : Nat) + (a.r : ℝ) / (Q : Nat) := add_le_add hxy ha
    _ = (a.r : ℝ) / (Q : Nat) + (d : ℝ) / (Q : Nat) := add_comm _ _

theorem encloses_of_abs_le {a : F128} {x y e : ℝ} {d : Nat} (ha : a.Encloses x)
    (hxy : |y - x| ≤ e) (he : e ≤ (d : ℝ) / (Q : Nat)) : (a.addRad d).Encloses y :=
  addRad_encloses ha (hxy.trans he)

theorem abs_le_absBound {a : F128} {x : ℝ} (ha : a.Encloses x) :
    |x| ≤ (a.absBound : ℝ) / (Q : Nat) := by
  have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
  have h1 := abs_add_le (x - (a.c : ℝ) / (Q : Nat)) ((a.c : ℝ) / (Q : Nat))
  rw [sub_add_cancel] at h1
  calc |x| ≤ |x - (a.c : ℝ) / (Q : Nat)| + |(a.c : ℝ) / (Q : Nat)| := h1
    _ ≤ (a.r : ℝ) / (Q : Nat) + |(a.c : ℝ)| / (Q : Nat) := by
        rw [abs_div, abs_of_pos hQR]; exact add_le_add ha le_rfl
    _ = (a.absBound : ℝ) / (Q : Nat) := by
        simp only [absBound, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs, add_div, add_comm]

theorem mul_encloses {a b : F128} {x y : ℝ} (ha : a.Encloses x) (hb : b.Encloses y) :
    (a.mul b).Encloses (x * y) := by
  have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
  have hmul : |x * y - ((a.c * b.c : Int) : ℝ) / (Q : Nat) / (Q : Nat)| ≤
      ((a.c.natAbs * b.r + b.c.natAbs * a.r + a.r * b.r : Nat) : ℝ) / (Q : Nat) / (Q : Nat) := by
    have h1 := Enclosure.abs_mul_sub ha hb
    have hEq1 : ((a.c * b.c : Int) : ℝ) / (Q : Nat) / (Q : Nat) =
        ((a.c : ℝ) / (Q : Nat)) * ((b.c : ℝ) / (Q : Nat)) := by push_cast; ring
    have hEq2 : ((a.c.natAbs * b.r + b.c.natAbs * a.r + a.r * b.r : Nat) : ℝ) / (Q : Nat) / (Q : Nat) =
        |(a.c : ℝ) / (Q : Nat)| * ((b.r : ℝ) / (Q : Nat)) +
        |(b.c : ℝ) / (Q : Nat)| * ((a.r : ℝ) / (Q : Nat)) +
        ((a.r : ℝ) / (Q : Nat)) * ((b.r : ℝ) / (Q : Nat)) := by
      push_cast
      simp only [Nat.cast_natAbs, Int.cast_abs, abs_div]
      ring
    rw [hEq1, hEq2]
    exact h1
  have hfloor : |((a.c * b.c : Int) : ℝ) / (Q : Nat) / (Q : Nat) -
      (((a.c * b.c) >>> BITS : Int) : ℝ) / (Q : Nat)| ≤ 1 / (Q : Nat) := by
    rw [Int.shiftRight_eq_div_pow]
    exact Fx.floor_grid_err (a.c * b.c) q_pos
  have hrad : ((a.c.natAbs * b.r + b.c.natAbs * a.r + a.r * b.r : Nat) : ℝ) / (Q : Nat) ≤
      (((a.c.natAbs * b.r + b.c.natAbs * a.r + a.r * b.r) >>> BITS : Nat) : ℝ) + 1 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Fx.natDiv_bound _ q_pos
  change |x * y - (((a.c * b.c) >>> BITS : Int) : ℝ) / (Q : Nat)| ≤
      ((((a.c.natAbs * b.r + b.c.natAbs * a.r + a.r * b.r) >>> BITS) + 2 : Nat) : ℝ) / (Q : Nat)
  calc _ ≤ |x * y - ((a.c * b.c : Int) : ℝ) / (Q : Nat) / (Q : Nat)| +
           |((a.c * b.c : Int) : ℝ) / (Q : Nat) / (Q : Nat) - (((a.c * b.c) >>> BITS : Int) : ℝ) / (Q : Nat)| :=
          abs_sub_le _ _ _
    _ ≤ ((a.c.natAbs * b.r + b.c.natAbs * a.r + a.r * b.r : Nat) : ℝ) / (Q : Nat) / (Q : Nat) + 1 / (Q : Nat) :=
          add_le_add hmul hfloor
    _ ≤ ((((a.c.natAbs * b.r + b.c.natAbs * a.r + a.r * b.r) >>> BITS : Nat) : ℝ) + 1) / (Q : Nat) + 1 / (Q : Nat) := by
          gcongr
    _ = _ := by push_cast; ring

theorem divNat_encloses {k : Nat} (hk : 0 < k) {a : F128} {x : ℝ} (ha : a.Encloses x) :
    (a.divNat k).Encloses (x / k) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
  have h1 : |x / k - (a.c : ℝ) / k / (Q : Nat)| ≤ (a.r : ℝ) / k / (Q : Nat) := by
    have : x / k - (a.c : ℝ) / k / (Q : Nat) = (x - (a.c : ℝ) / (Q : Nat)) / k := by ring
    rw [this, abs_div, abs_of_pos hkR, div_right_comm]
    exact div_le_div_of_nonneg_right ha hkR.le
  have h2 : |(a.c : ℝ) / k / (Q : Nat) - ((a.c / (k : Int) : Int) : ℝ) / (Q : Nat)| ≤ 1 / (Q : Nat) := by
    obtain ⟨f1, f2⟩ := Fx.intDiv_bounds a.c hk
    rw [← sub_div, abs_div, abs_of_pos hQR, div_le_div_iff_of_pos_right hQR, abs_le]
    constructor <;> linarith
  have h3 := Fx.natDiv_bound a.r hk
  change |x / k - ((a.c / (k : Int) : Int) : ℝ) / (Q : Nat)| ≤ ((a.r / k + 2 : Nat) : ℝ) / (Q : Nat)
  calc _ ≤ |x / k - (a.c : ℝ) / k / (Q : Nat)| +
           |(a.c : ℝ) / k / (Q : Nat) - ((a.c / (k : Int) : Int) : ℝ) / (Q : Nat)| := abs_sub_le _ _ _
    _ ≤ (a.r : ℝ) / k / (Q : Nat) + 1 / (Q : Nat) := add_le_add h1 h2
    _ ≤ (((a.r / k : Nat) : ℝ) + 1) / (Q : Nat) + 1 / (Q : Nat) := by gcongr
    _ = _ := by push_cast; ring

theorem divPow2_encloses (s : Nat) {a : F128} {x : ℝ} (ha : a.Encloses x) :
    (a.divPow2 s).Encloses (x / (2 ^ s : Nat)) := by
  have hs : 0 < 2 ^ s := by positivity
  have h := divNat_encloses hs ha
  simpa only [divPow2, divNat, Int.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.cast_pow,
    Nat.cast_ofNat] using h

theorem ofRat_encloses {b : Nat} (hb : 0 < b) (neg : Bool) {a : Nat} :
    (ofRat neg a b).Encloses (sfrac neg a b) := by
  have h := (Fx.ofRat_encloses q_pos hb neg (a := a)).1
  have hq : ((Q : Nat) : Int) = 2 ^ BITS := by simp [Q, BITS]
  simpa only [Encloses, ofRat, Fx.ofRat, Int.shiftLeft_eq, hq] using h

theorem ofEncl_encloses {e : Encl} {x : ℝ} (he : e.Encloses x) {f : F128}
    (h : ofEncl e = some f) : f.Encloses x := by
  have hfx : Fx.ofEncl Q e = some ⟨f.c, f.r, e.cn / e.cd + 1⟩ := by
    unfold ofEncl at h
    unfold Fx.ofEncl
    split at h
    · rename_i hc
      simp only [hc, ite_true, Option.some.injEq] at h ⊢
      subst f
      simp only [Int.shiftLeft_eq, Nat.shiftLeft_eq, Q, BITS]
      norm_cast
    · cases h
  exact (Fx.ofEncl_encloses q_pos he hfx).1

theorem invPos_encloses {X Y : F128} {x : ℝ} (hX : X.Encloses x)
    (h : invPos X = some Y) : Y.Encloses x⁻¹ := by
  have hfxX : (⟨X.c, X.r, X.c.natAbs / Q + 1⟩ : Fx).Encloses Q x :=
    ⟨hX, Fx.le_div_add_one_mul _ q_pos⟩
  unfold invPos at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    subst Y
    let z := Fx.ofBounds Q (Q * Q / (X.c.toNat + X.r)) ((Q * Q + (X.c.toNat - X.r) - 1) / (X.c.toNat - X.r))
    have hfx : Fx.invPos Q ⟨X.c, X.r, X.c.natAbs / Q + 1⟩ = some z := by
      unfold Fx.invPos
      have hq1 : Nat.ble 1 Q = true := by decide
      simp only [hq1, Bool.true_and, hc, ite_true, z]
    have hz := (Fx.invPos_encloses hfxX hfx).1
    have hq2 : (1 <<< 256) = Q * Q := by decide
    have hce : (ofBounds ((1 <<< 256) / (X.c.toNat + X.r))
        (((1 <<< 256) + (X.c.toNat - X.r) - 1) / (X.c.toNat - X.r))).c = z.c := by
      simp only [ofBounds, z, Fx.ofBounds, hq2, Nat.shiftRight_eq_div_pow, pow_one]
    have hre : (ofBounds ((1 <<< 256) / (X.c.toNat + X.r))
        (((1 <<< 256) + (X.c.toNat - X.r) - 1) / (X.c.toNat - X.r))).r = z.r := by
      simp only [ofBounds, z, Fx.ofBounds, hq2, Nat.shiftRight_eq_div_pow, pow_one]
    simpa only [Encloses, hce, hre] using hz
  · cases h

theorem invPos_pos {X Y : F128} {x : ℝ} (hX : X.Encloses x)
    (h : invPos X = some Y) : 0 < x := by
  unfold invPos at h
  split at h
  · rename_i hc
    have hlt : (X.r : Int) < X.c := of_decide_eq_true hc
    have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
    have hlo := (abs_le.mp hX).1
    have hltR : (X.r : ℝ) < (X.c : ℝ) := by exact_mod_cast hlt
    have hdiff : 0 < (X.c : ℝ) / (Q : Nat) - (X.r : ℝ) / (Q : Nat) := by
      rw [← sub_div]; exact div_pos (by linarith) hQR
    linarith
  · cases h

theorem inv_encloses {X Y : F128} {x : ℝ} (hX : X.Encloses x)
    (h : inv X = some Y) : Y.Encloses x⁻¹ := by
  unfold inv at h
  split at h
  · obtain ⟨Z, hZ, rfl⟩ := Option.map_eq_some_iff.mp h
    have := neg_encloses (invPos_encloses (neg_encloses hX) hZ)
    rwa [inv_neg, neg_neg] at this
  · exact invPos_encloses hX h

theorem inv_ne_zero {X Y : F128} {x : ℝ} (hX : X.Encloses x)
    (h : inv X = some Y) : x ≠ 0 := by
  unfold inv at h
  split at h
  · obtain ⟨Z, hZ, _⟩ := Option.map_eq_some_iff.mp h
    have hpos := invPos_pos (neg_encloses hX) hZ
    linarith
  · exact (invPos_pos hX h).ne'

theorem sqrt_encloses {X : F128} {x : ℝ} (hX : X.Encloses x) :
    (sqrt X).Encloses (Real.sqrt x) := by
  have hfxX : (⟨X.c, X.r, X.c.natAbs / Q + 1⟩ : Fx).Encloses Q x :=
    ⟨hX, Fx.le_div_add_one_mul _ q_pos⟩
  let z := Fx.ofBounds Q (Nat.sqrt ((X.c - X.r).toNat * Q)) (Nat.sqrt ((X.c + X.r).toNat * Q) + 1)
  have hfx : Fx.sqrt Q ⟨X.c, X.r, X.c.natAbs / Q + 1⟩ = some z := by
    unfold Fx.sqrt
    have hq1 : Nat.ble 1 Q = true := by decide
    simp only [hq1, ite_true, z]
  have hz := (Fx.sqrt_encloses hfxX hfx).1
  have hce : (sqrt X).c = z.c := by
    simp only [sqrt, ofBounds, z, Fx.ofBounds, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, pow_one, Q, BITS]
  have hre : (sqrt X).r = z.r := by
    simp only [sqrt, ofBounds, z, Fx.ofBounds, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, pow_one, Q, BITS]
  simpa only [Encloses, hce, hre] using hz

end F128

/-! ### Complex 128-bit Fixed-Point `C128` -/

abbrev C128 := F128 × F128

namespace C128

def Encloses (a : C128) (z : ℂ) : Prop :=
  a.1.Encloses z.re ∧ a.2.Encloses z.im

@[inline] def zero : C128 := (F128.zero, F128.zero)
@[inline] def add (a b : C128) : C128 := (a.1.add b.1, a.2.add b.2)
@[inline] def sub (a b : C128) : C128 := (a.1.sub b.1, a.2.sub b.2)
@[inline] def neg (a : C128) : C128 := (a.1.neg, a.2.neg)
@[inline] def addRad (a : C128) (d : Nat) : C128 := (a.1.addRad d, a.2.addRad d)
@[inline] def mulReal (a : C128) (s : F128) : C128 := (a.1.mul s, a.2.mul s)
@[inline] def mul (a b : C128) : C128 :=
  ((a.1.mul b.1).sub (a.2.mul b.2), (a.1.mul b.2).add (a.2.mul b.1))
@[inline] def rotate (a b : F128 × F128) : F128 × F128 :=
  ((a.1.mul b.1).sub (a.2.mul b.2), (a.2.mul b.1).add (a.1.mul b.2))

theorem zero_encloses : zero.Encloses 0 := ⟨F128.zero_encloses, F128.zero_encloses⟩

theorem add_encloses {a b : C128} {z w : ℂ} (ha : a.Encloses z) (hb : b.Encloses w) :
    (a.add b).Encloses (z + w) :=
  ⟨F128.add_encloses ha.1 hb.1, F128.add_encloses ha.2 hb.2⟩

theorem sub_encloses {a b : C128} {z w : ℂ} (ha : a.Encloses z) (hb : b.Encloses w) :
    (a.sub b).Encloses (z - w) :=
  ⟨F128.sub_encloses ha.1 hb.1, F128.sub_encloses ha.2 hb.2⟩

theorem mulReal_encloses {a : C128} {s : F128} {z : ℂ} {r : ℝ}
    (ha : a.Encloses z) (hs : s.Encloses r) : (a.mulReal s).Encloses (z * (r : ℂ)) := by
  constructor
  · simpa [mulReal, Complex.mul_re] using F128.mul_encloses ha.1 hs
  · simpa [mulReal, Complex.mul_im] using F128.mul_encloses ha.2 hs

theorem mul_encloses {a b : C128} {z w : ℂ} (ha : a.Encloses z) (hb : b.Encloses w) :
    (a.mul b).Encloses (z * w) :=
  ⟨F128.sub_encloses (F128.mul_encloses ha.1 hb.1) (F128.mul_encloses ha.2 hb.2),
   F128.add_encloses (F128.mul_encloses ha.1 hb.2) (F128.mul_encloses ha.2 hb.1)⟩

theorem rotate_encloses {a b : F128 × F128} {x y : ℝ}
    (ha : a.1.Encloses (Real.cos x) ∧ a.2.Encloses (Real.sin x))
    (hb : b.1.Encloses (Real.cos y) ∧ b.2.Encloses (Real.sin y)) :
    (rotate a b).1.Encloses (Real.cos (x + y)) ∧ (rotate a b).2.Encloses (Real.sin (x + y)) := by
  rw [Real.cos_add, Real.sin_add]
  exact ⟨F128.sub_encloses (F128.mul_encloses ha.1 hb.1) (F128.mul_encloses ha.2 hb.2),
    F128.add_encloses (F128.mul_encloses ha.2 hb.1) (F128.mul_encloses ha.1 hb.2)⟩

end C128

/-! ### Precomputed Constants and Depth-7 Balanced Binary Tree Trig Table -/

def halfPiF : F128 := F128.ofFx128 FastStage2.halfPi128
def logPiF : F128 := F128.ofFx128 FastStage2.logPi128

theorem halfPiF_encloses : halfPiF.Encloses (Real.pi / 2) :=
  F128.ofFx128_encloses FastStage2.halfPi128_encloses

theorem logPiF_encloses : logPiF.Encloses (Real.log Real.pi) :=
  F128.ofFx128_encloses FastStage2.logPi128_encloses

/-- Perfect binary tree for O(log N) kernel-time table lookup (7 steps for 128 entries). -/
inductive TrigTree where
  | leaf (v : Option (F128 × F128))
  | node (l r : TrigTree)
  deriving Repr

def TrigTree.get : Nat → TrigTree → Nat → Option (F128 × F128)
  | _, .leaf v, _ => v
  | 0, .node l _, _ => l.get 0 0
  | d + 1, .node l r, idx =>
    if (idx >>> d) &&& 1 == 0 then l.get d idx else r.get d idx

def TrigTree.build (arr : Array (Option (Fx × Fx))) : Nat → Nat → TrigTree
  | 0, base =>
    match arr[base]? with
    | some (some (c, s)) => .leaf (some (F128.ofFx128 c, F128.ofFx128 s))
    | _ => .leaf none
  | d + 1, base =>
    .node (TrigTree.build arr d base) (TrigTree.build arr d (base + (1 <<< d)))

private theorem trigTree_build_get (arr : Array (Option (Fx × Fx))) :
    ∀ d base idx, idx < 2 ^ d →
      (TrigTree.build arr d base).get d idx =
        match arr[base + idx]? with
        | some (some (c, s)) => some (F128.ofFx128 c, F128.ofFx128 s)
        | _ => none
  | 0, base, idx, hidx => by
    have h0 : idx = 0 := by omega
    subst h0
    simp [TrigTree.build]
    cases arr[base]? with
    | none => rfl
    | some o => cases o <;> rfl
  | d + 1, base, idx, hidx => by
    simp only [TrigTree.build, TrigTree.get]
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    have hshift : idx >>> d = idx / 2 ^ d := Nat.shiftRight_eq_div_pow idx d
    have hbit : (idx >>> d) &&& 1 = (idx / 2 ^ d) % 2 := by
      rw [hshift, show (1 : Nat) = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    have hlt2 : idx / 2 ^ d < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
    by_cases hlow : idx < 2 ^ d
    · have hdiv0 : idx / 2 ^ d = 0 := Nat.div_eq_of_lt hlow
      have hcond : ((idx >>> d) &&& 1 == 0) = true := by rw [hbit, hdiv0]; rfl
      simp only [hcond, ite_true]
      exact trigTree_build_get arr d base idx hlow
    · have hge : 2 ^ d ≤ idx := Nat.le_of_not_lt hlow
      have hdiv1 : idx / 2 ^ d = 1 := by
        have h1 : 1 ≤ idx / 2 ^ d := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
        omega
      have hcond : ((idx >>> d) &&& 1 == 0) = false := by rw [hbit, hdiv1]; rfl
      simp only [hcond, Bool.false_eq_true, ite_false]
      have hsub : idx - 2 ^ d < 2 ^ d := by omega
      have heqIdx : (idx >>> d) &&& 1 = 1 := by rw [hbit, hdiv1]
      -- Note: `r.get d idx` only reads the low `d` bits of `idx`, matching `idx - 2^d`!
      have hlowbits : ∀ k (t : TrigTree) (a b : Nat), a % 2 ^ k = b % 2 ^ k → t.get k a = t.get k b := by
        intro k
        induction k with
        | zero =>
          intro t a b _; cases t <;> rfl
        | succ k ih =>
          intro t a b hab
          cases t with
          | leaf v => rfl
          | node l r =>
            simp only [TrigTree.get]
            have hbitEq : ((a >>> k) &&& 1) = ((b >>> k) &&& 1) := by
              rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
                show (1 : Nat) = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
                Nat.and_two_pow_sub_one_eq_mod]
              have ha : (a % 2 ^ (k + 1)) / 2 ^ k = (a / 2 ^ k) % 2 := by
                rw [Nat.pow_succ', Nat.mod_mul_left_div_self]
              have hb : (b % 2 ^ (k + 1)) / 2 ^ k = (b / 2 ^ k) % 2 := by
                rw [Nat.pow_succ', Nat.mod_mul_left_div_self]
              rw [← ha, ← hb, hab]
            have hmodk : a % 2 ^ k = b % 2 ^ k := by
              have h1 : (a % 2 ^ (k + 1)) % 2 ^ k = a % 2 ^ k :=
                Nat.mod_mod_of_dvd a ⟨2, by ring⟩
              have h2 : (b % 2 ^ (k + 1)) % 2 ^ k = b % 2 ^ k :=
                Nat.mod_mod_of_dvd b ⟨2, by ring⟩
              rw [← h1, ← h2, hab]
            rw [hbitEq]
            split
            · exact ih l a b hmodk
            · exact ih r a b hmodk
      have hmodd : idx % 2 ^ d = (idx - 2 ^ d) % 2 ^ d := by
        conv_lhs => rw [show idx = (idx - 2 ^ d) + 2 ^ d by omega]
        rw [Nat.add_mod_right]
      rw [hlowbits d _ idx (idx - 2 ^ d) hmodd]
      have hrec := trigTree_build_get arr d (base + (1 <<< d)) (idx - 2 ^ d) hsub
      rw [hrec]
      have hadd : base + (1 <<< d) + (idx - 2 ^ d) = base + idx := by
        rw [Nat.shiftLeft_eq, one_mul]; omega
      rw [hadd]

open Lean Meta Elab Term in
elab "trig_tree128%" : term => do
  let f128 (v : F128) : Expr := mkApp2 (mkConst ``F128.mk) (toExpr v.c) (mkNatLit v.r)
  let pairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``F128) (mkConst ``F128)
  let rec emit (t : TrigTree) : MetaM Expr := do
    match t with
    | .leaf none =>
      return mkApp (mkConst ``TrigTree.leaf) (mkApp (mkConst ``Option.none [.zero]) pairTy)
    | .leaf (some (c, s)) =>
      let p ← mkAppM ``Prod.mk #[f128 c, f128 s]
      return mkApp (mkConst ``TrigTree.leaf) (mkApp2 (mkConst ``Option.some [.zero]) pairTy p)
    | .node l r =>
      return mkApp2 (mkConst ``TrigTree.node) (← emit l) (← emit r)
  emit (TrigTree.build FastStage2.angles128 7 0)

def trigTree128 : TrigTree := trig_tree128%

theorem trigTree128_eq : trigTree128 = TrigTree.build FastStage2.angles128 7 0 := by
  with_unfolding_all rfl

theorem trigTree128_spec {j : Int} {cs : F128 × F128}
    (hj : j.natAbs < 128)
    (h : (trigTree128.get 7 j.natAbs).map (fun p => if j < 0 then (p.1, p.2.neg) else p) = some cs) :
    cs.1.Encloses (Real.cos ((j : ℝ) / Fx.tableScale)) ∧
    cs.2.Encloses (Real.sin ((j : ℝ) / Fx.tableScale)) := by
  rw [trigTree128_eq, trigTree_build_get FastStage2.angles128 7 0 j.natAbs hj, Nat.zero_add] at h
  cases hget : FastStage2.angles128[j.natAbs]? with
  | none => simp [hget] at h
  | some opt =>
    cases opt with
    | none => simp [hget] at h
    | some p =>
      simp only [hget, Option.map_some, Option.some.injEq] at h
      have ⟨hhi, hval⟩ := Array.getElem?_eq_some_iff.mp hget
      have hv := FastStage2.angles128_valid j.natAbs hhi p hval
      subst cs
      by_cases hneg : j < 0
      · simp only [hneg, ite_true]
        have hjR : (j : ℝ) = -((j.natAbs : ℕ) : ℝ) := by
          have : j = -(j.natAbs : Int) := by omega
          exact_mod_cast this
        rw [hjR, neg_div, Real.cos_neg, Real.sin_neg]
        exact ⟨F128.ofFx128_encloses hv.1, F128.neg_encloses (F128.ofFx128_encloses hv.2)⟩
      · simp only [hneg, ite_false]
        have hjR : (j : ℝ) = ((j.natAbs : ℕ) : ℝ) := by
          have : j = (j.natAbs : Int) := by omega
          calc (j : ℝ) = ((j.natAbs : Int) : ℝ) := congrArg Int.cast this
            _ = ((j.natAbs : ℕ) : ℝ) := Int.cast_natCast j.natAbs
        rw [hjR]
        exact ⟨F128.ofFx128_encloses hv.1, F128.ofFx128_encloses hv.2⟩

/-! ### Shift-Based 7-Term `cosSin128` and 2-Term `deltaRotate128` -/

private def cosSeries128 (X2 : F128) : Nat → F128 × F128
  | 0 => (F128.ofInt 1, F128.zero)
  | k + 1 =>
    let ts := cosSeries128 X2 k
    (F128.divNat ((2 * k + 1) * (2 * k + 2)) (F128.neg (ts.1.mul X2)), ts.2.add ts.1)

private def sinSeries128 (X X2 : F128) : Nat → F128 × F128
  | 0 => (X, F128.zero)
  | k + 1 =>
    let ts := sinSeries128 X X2 k
    (F128.divNat ((2 * k + 2) * (2 * k + 3)) (F128.neg (ts.1.mul X2)), ts.2.add ts.1)

private theorem cosSeries128_encloses {X2 : F128} {x : ℝ} (hX2 : X2.Encloses (x ^ 2)) :
    ∀ k, (cosSeries128 X2 k).1.Encloses ((-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)) ∧
         (cosSeries128 X2 k).2.Encloses (∑ j ∈ range k, (-1 : ℝ) ^ j * x ^ (2 * j) / ((2 * j).factorial : ℝ))
  | 0 => by
    simp only [cosSeries128, pow_zero, mul_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      mul_one, range_zero, sum_empty]
    exact ⟨by simpa using F128.ofInt_encloses 1, F128.zero_encloses⟩
  | k + 1 => by
    obtain ⟨ht, hs⟩ := cosSeries128_encloses hX2 k
    refine ⟨?_, ?_⟩
    · have h1 := F128.divNat_encloses (show 0 < (2 * k + 1) * (2 * k + 2) by positivity)
        (F128.neg_encloses (F128.mul_encloses ht hX2))
      dsimp only [cosSeries128]
      convert h1 using 1
      have hfac : ((2 * (k + 1)).factorial : ℝ) =
          ((2 * k).factorial : ℝ) * (((2 * k + 1) * (2 * k + 2) : Nat) : ℝ) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      rw [hfac, pow_succ, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      field_simp
    · rw [Finset.sum_range_succ]
      exact F128.add_encloses hs ht

private theorem sinSeries128_encloses {X X2 : F128} {x : ℝ}
    (hX : X.Encloses x) (hX2 : X2.Encloses (x ^ 2)) :
    ∀ k, (sinSeries128 X X2 k).1.Encloses ((-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) ∧
         (sinSeries128 X X2 k).2.Encloses (∑ j ∈ range k, (-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))
  | 0 => by
    simp only [sinSeries128, pow_zero, mul_zero, zero_add, pow_one, Nat.factorial_one,
      Nat.cast_one, div_one, one_mul, range_zero, sum_empty]
    exact ⟨hX, F128.zero_encloses⟩
  | k + 1 => by
    obtain ⟨ht, hs⟩ := sinSeries128_encloses hX hX2 k
    refine ⟨?_, ?_⟩
    · have h1 := F128.divNat_encloses (show 0 < (2 * k + 2) * (2 * k + 3) by positivity)
        (F128.neg_encloses (F128.mul_encloses ht hX2))
      dsimp only [sinSeries128]
      convert h1 using 1
      have hfac : ((2 * (k + 1) + 1).factorial : ℝ) =
          ((2 * k + 1).factorial : ℝ) * (((2 * k + 2) * (2 * k + 3) : Nat) : ℝ) := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      rw [hfac, pow_succ, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
      field_simp
    · rw [Finset.sum_range_succ]
      exact F128.add_encloses hs ht

/-- `|cos x - ∑_{j<N} (-1)^j x^{2j}/(2j)!| ≤ 2 / (D^{2N} (2N)!)` for `|x| ≤ 1/D` (`D ≥ 1`, `N ≥ 1`). -/
private theorem cos_taylor_err {x : ℝ} {D N : Nat} (hD : 1 ≤ D) (hN : 1 ≤ N)
    (hx : |x| ≤ 1 / (D : ℝ)) :
    |Real.cos x - ∑ j ∈ range N, (-1 : ℝ) ^ j * x ^ (2 * j) / ((2 * j).factorial : ℝ)| ≤
      (2 : ℝ) / ((D : ℝ) ^ (2 * N) * ((2 * N).factorial : ℝ)) := by
  have hB1 : 1 / (D : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast (show 0 < D by omega))]; exact_mod_cast hD
  have hB0 : 0 ≤ 1 / (D : ℝ) := by positivity
  have hB : 2 * (1 / (D : ℝ)) ^ 2 ≤ (2 * (N : ℝ) + 1) ^ 2 := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hcos := Fx.cos_taylor_bound N hx hB
  refine hcos.trans_eq ?_
  rw [one_div_pow]; field_simp

private theorem sin_taylor_err {x : ℝ} {D N : Nat} (hD : 1 ≤ D) (hN : 1 ≤ N)
    (hx : |x| ≤ 1 / (D : ℝ)) :
    |Real.sin x - ∑ j ∈ range N, (-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)| ≤
      (2 : ℝ) / ((D : ℝ) ^ (2 * N + 1) * ((2 * N + 1).factorial : ℝ)) := by
  have hB1 : 1 / (D : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast (show 0 < D by omega))]; exact_mod_cast hD
  have hB0 : 0 ≤ 1 / (D : ℝ) := by positivity
  have hB : 2 * (1 / (D : ℝ)) ^ 2 ≤ (2 * (N : ℝ) + 2) ^ 2 := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hsin := Fx.sin_taylor_bound N hx hB
  refine hsin.trans_eq ?_
  rw [one_div_pow]; field_simp

/-- Fast 7-term Taylor pair on `|x| ≤ 1/128`: `(1/128)^14 / 14! < 2^-133 << 2^-128` → 1 ULP remainder! -/
@[inline] def taylorPairSmall7 (X : F128) : Option (F128 × F128) :=
  if Nat.ble (128 * X.absBound) Q then
    let X2 := X.mul X
    some ((cosSeries128 X2 7).2.addRad 1, (sinSeries128 X X2 7).2.addRad 1)
  else none

private theorem small7_cos_rem : (2 : ℝ) / ((128 : ℝ) ^ 14 * ((14).factorial : ℝ)) ≤ (1 : ℝ) / (Q : Nat) := by
  simp only [Q, BITS]; norm_num [Nat.factorial]

private theorem small7_sin_rem : (2 : ℝ) / ((128 : ℝ) ^ 15 * ((15).factorial : ℝ)) ≤ (1 : ℝ) / (Q : Nat) := by
  simp only [Q, BITS]; norm_num [Nat.factorial]

theorem taylorPairSmall7_encloses {X : F128} {x : ℝ} {cs : F128 × F128}
    (hX : X.Encloses x) (h : taylorPairSmall7 X = some cs) :
    cs.1.Encloses (Real.cos x) ∧ cs.2.Encloses (Real.sin x) := by
  unfold taylorPairSmall7 at h
  split at h
  · rename_i hok
    simp only [Option.some.injEq] at h
    subst cs
    have hle : 128 * X.absBound ≤ Q := Nat.le_of_ble_eq_true hok
    have hx : |x| ≤ 1 / (128 : ℝ) := by
      have h1 := F128.abs_le_absBound hX
      have h2 : (X.absBound : ℝ) / (Q : Nat) ≤ 1 / (128 : ℝ) := by
        rw [div_le_div_iff₀ (by exact_mod_cast q_pos) (by norm_num)]
        have : (128 : ℝ) * (X.absBound : ℝ) ≤ (Q : Nat) := by exact_mod_cast hle
        linarith
      exact h1.trans h2
    have hX2 : (X.mul X).Encloses (x ^ 2) := by
      rw [sq]; exact F128.mul_encloses hX hX
    exact ⟨F128.encloses_of_abs_le (cosSeries128_encloses hX2 7).2
        (cos_taylor_err (D := 128) (N := 7) (by omega) (by omega) hx) (by simpa using small7_cos_rem),
      F128.encloses_of_abs_le (sinSeries128_encloses hX hX2 7).2
        (sin_taylor_err (D := 128) (N := 7) (by omega) (by omega) hx) (by simpa using small7_sin_rem)⟩
  · cases h

/-- Fast 2-term tiny-angle Taylor pair on `|x| ≤ 2^-48`: `(2^-48)^4 / 4! < 2^-196 << 2^-128`. -/
@[inline] def taylorPairTiny2 (X : F128) : Option (F128 × F128) :=
  if Nat.ble (X.absBound <<< 48) Q then
    let X2 := X.mul X
    let c := (F128.ofInt 1).sub (X2.divPow2 1)
    some (c.addRad 1, X.addRad 1)
  else none

private theorem tiny2_cos_rem : (2 : ℝ) / (((2 ^ 48 : Nat) : ℝ) ^ 4 * ((4).factorial : ℝ)) ≤ (1 : ℝ) / (Q : Nat) := by
  simp only [Q, BITS]; norm_num [Nat.factorial]

private theorem tiny2_sin_rem : (2 : ℝ) / (((2 ^ 48 : Nat) : ℝ) ^ 3 * ((3).factorial : ℝ)) ≤ (1 : ℝ) / (Q : Nat) := by
  simp only [Q, BITS]; norm_num [Nat.factorial]

theorem taylorPairTiny2_encloses {X : F128} {x : ℝ} {cs : F128 × F128}
    (hX : X.Encloses x) (h : taylorPairTiny2 X = some cs) :
    cs.1.Encloses (Real.cos x) ∧ cs.2.Encloses (Real.sin x) := by
  unfold taylorPairTiny2 at h
  split at h
  · rename_i hok
    simp only [Option.some.injEq] at h
    subst cs
    have hle : (2 ^ 48) * X.absBound ≤ Q := by
      have := Nat.le_of_ble_eq_true hok
      rw [Nat.shiftLeft_eq, Nat.mul_comm] at this; exact this
    have hx : |x| ≤ 1 / ((2 ^ 48 : Nat) : ℝ) := by
      have h1 := F128.abs_le_absBound hX
      have h2 : (X.absBound : ℝ) / (Q : Nat) ≤ 1 / ((2 ^ 48 : Nat) : ℝ) := by
        rw [div_le_div_iff₀ (by exact_mod_cast q_pos) (by positivity)]
        have : ((2 ^ 48 : Nat) : ℝ) * (X.absBound : ℝ) ≤ (Q : Nat) := by exact_mod_cast hle
        linarith
      exact h1.trans h2
    have hX2 : (X.mul X).Encloses (x ^ 2) := by rw [sq]; exact F128.mul_encloses hX hX
    have hcPoly : ((F128.ofInt 1).sub ((X.mul X).divPow2 1)).Encloses
        (∑ j ∈ range 2, (-1 : ℝ) ^ j * x ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
      have hsub := F128.sub_encloses (F128.ofInt_encloses 1) (F128.divPow2_encloses 1 hX2)
      convert hsub using 1
      simp [Finset.sum_range_succ]; ring
    have hsPoly : X.Encloses
        (∑ j ∈ range 1, (-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) := by
      simpa using hX
    exact ⟨F128.encloses_of_abs_le hcPoly
        (cos_taylor_err (D := 2 ^ 48) (N := 2) (by decide) (by omega) hx) (by simpa using tiny2_cos_rem),
      F128.encloses_of_abs_le hsPoly
        (sin_taylor_err (D := 2 ^ 48) (N := 1) (by decide) (by omega) hx) (by simpa using tiny2_sin_rem)⟩
  · cases h

/-- Fast linear-plus-quadratic tiny rotation `|δ| ≤ 2^-48` without calling `cosSin128`. -/
@[inline] def deltaRotate128 (cs : F128 × F128) (d : F128) : Option (F128 × F128) :=
  (taylorPairTiny2 d).map (C128.rotate cs)

theorem deltaRotate128_encloses {cs res : F128 × F128} {d : F128} {a δ : ℝ}
    (hcs : cs.1.Encloses (Real.cos a) ∧ cs.2.Encloses (Real.sin a))
    (hd : d.Encloses δ) (h : deltaRotate128 cs d = some res) :
    res.1.Encloses (Real.cos (a + δ)) ∧ res.2.Encloses (Real.sin (a + δ)) := by
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  exact C128.rotate_encloses hcs (taylorPairTiny2_encloses hd ht)

/-- Quadrant reduction + depth-7 tree lookup + 7-term shift Taylor `cosSin128`. -/
@[inline] def quadrantCos128 (j : Nat) (C S : F128) : F128 :=
  match j % 4 with
  | 0 => C
  | 1 => S.neg
  | 2 => C.neg
  | _ => S

@[inline] def quadrantSin128 (j : Nat) (C S : F128) : F128 :=
  match j % 4 with
  | 0 => S
  | 1 => C
  | 2 => S.neg
  | _ => C.neg

private theorem quadrant128_encloses (k : Int) {C S : F128} {y : ℝ}
    (hC : C.Encloses (Real.cos y)) (hS : S.Encloses (Real.sin y)) :
    (quadrantCos128 (k % 4).toNat C S).Encloses (Real.cos (y + k * (Real.pi / 2))) ∧
    (quadrantSin128 (k % 4).toNat C S).Encloses (Real.sin (y + k * (Real.pi / 2))) := by
  have hk4 : 0 ≤ k % 4 ∧ k % 4 < 4 := ⟨Int.emod_nonneg k (by decide), Int.emod_lt_of_pos k (by decide)⟩
  set m : Nat := (k % 4).toNat
  set q : Int := k / 4
  have hkm : k = 4 * q + (m : Int) := by omega
  have harg : y + (k : ℝ) * (Real.pi / 2) = (y + (m : ℝ) * (Real.pi / 2)) + (q : ℝ) * (2 * Real.pi) := by
    have hkmR : (k : ℝ) = 4 * (q : ℝ) + (m : ℝ) := by exact_mod_cast hkm
    rw [hkmR]; ring
  rw [harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have hm4 : m < 4 := by omega
  interval_cases m
  · simp [quadrantCos128, quadrantSin128]; exact ⟨hC, hS⟩
  · simp [quadrantCos128, quadrantSin128, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    exact ⟨F128.neg_encloses hS, hC⟩
  · simp only [quadrantCos128, quadrantSin128, Nat.cast_ofNat, Nat.reduceMod]
    have h1 : y + 2 * (Real.pi / 2) = y + Real.pi := by ring
    rw [h1, Real.cos_add_pi, Real.sin_add_pi]
    exact ⟨F128.neg_encloses hC, F128.neg_encloses hS⟩
  · simp only [quadrantCos128, quadrantSin128, Nat.cast_ofNat, Nat.reduceMod]
    have h1 : y + 3 * (Real.pi / 2) = (y + Real.pi) + Real.pi / 2 := by ring
    rw [h1, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_add_pi, Real.cos_add_pi, neg_neg]
    exact ⟨hS, F128.neg_encloses hC⟩

@[inline] def cosSin128 (X : F128) : Option (F128 × F128) :=
  let k : Int := (2 * X.c + halfPiF.c) / (2 * halfPiF.c)
  let Y := X.sub (halfPiF.smul k)
  let j : Int := ((Y.c <<< 8) + (Q : Int)) >>> 129
  if j.natAbs < 128 then
    match (trigTree128.get 7 j.natAbs).map (fun p => if j < 0 then (p.1, p.2.neg) else p) with
    | none => none
    | some a =>
      let R := Y.sub ⟨j <<< 121, 0⟩
      match taylorPairSmall7 R with
      | none => none
      | some b =>
        let rot := C128.rotate a b
        let q := (k % 4).toNat
        some (quadrantCos128 q rot.1 rot.2, quadrantSin128 q rot.1 rot.2)
  else none

theorem cosSin128_encloses {X : F128} {x : ℝ} {cs : F128 × F128}
    (hX : X.Encloses x) (h : cosSin128 X = some cs) :
    cs.1.Encloses (Real.cos x) ∧ cs.2.Encloses (Real.sin x) := by
  unfold cosSin128 at h
  dsimp only at h
  set k : Int := (2 * X.c + halfPiF.c) / (2 * halfPiF.c)
  set Y := X.sub (halfPiF.smul k)
  set j : Int := ((Y.c <<< 8) + (Q : Int)) >>> 129
  split at h
  · rename_i hj
    cases htab : (trigTree128.get 7 j.natAbs).map (fun p => if j < 0 then (p.1, p.2.neg) else p) with
    | none => simp [htab] at h
    | some a =>
      simp only [htab] at h
      set R := Y.sub ⟨j <<< 121, 0⟩
      cases htay : taylorPairSmall7 R with
      | none => simp [htay] at h
      | some b =>
        simp only [htay, Option.some.injEq] at h
        subst cs
        have hY : Y.Encloses (x - k * (Real.pi / 2)) :=
          F128.sub_encloses hX (F128.smul_encloses k halfPiF_encloses)
        have hJ : (⟨j <<< 121, 0⟩ : F128).Encloses ((j : ℝ) / Fx.tableScale) := by
          simp only [F128.Encloses, Int.shiftLeft_eq, Q, BITS, Fx.tableScale]
          push_cast
          have h1 : (j : ℝ) * 2658455991569831745807614120560689152 / 340282366920938463463374607431768211456 =
              (j : ℝ) / 128 := by ring
          rw [h1, sub_self, abs_zero, zero_div]
        have hR : R.Encloses ((x - k * (Real.pi / 2)) - (j : ℝ) / Fx.tableScale) :=
          F128.sub_encloses hY hJ
        have hrot := C128.rotate_encloses (trigTree128_spec hj htab) (taylorPairSmall7_encloses hR htay)
        rw [add_sub_cancel] at hrot
        have hq := quadrant128_encloses k hrot.1 hrot.2
        rwa [sub_add_cancel] at hq
  · cases h

/-! ### Fast Local `log1p128` and `arctanSmall128` (No Binary Splitting) -/

/-- Partial sum `∑_{k=1}^{n} (-1)^{k-1} x^k / k` with running power `p = (-1)^{k-1} x^k`. -/
private def log1pAux (X : F128) : Nat → Nat → F128 → F128 → F128
  | 0, _, _, acc => acc
  | n + 1, k, p, acc =>
    let acc' := acc.add (p.divNat k)
    let p' := (p.mul X).neg
    log1pAux X n (k + 1) p' acc'

private theorem log1pAux_encloses {X : F128} {x : ℝ} (hX : X.Encloses x) :
    ∀ n k (p acc : F128),
      0 < k →
      p.Encloses ((-1 : ℝ) ^ (k - 1) * x ^ k) →
      acc.Encloses (∑ j ∈ range (k - 1), (-1 : ℝ) ^ j * x ^ (j + 1) / (j + 1 : ℝ)) →
      (log1pAux X n k p acc).Encloses
        (∑ j ∈ range (k - 1 + n), (-1 : ℝ) ^ j * x ^ (j + 1) / (j + 1 : ℝ))
  | 0, k, p, acc, _, _, hacc => by simpa [log1pAux] using hacc
  | n + 1, k, p, acc, hk, hp, hacc => by
    simp only [log1pAux]
    have hterm : (p.divNat k).Encloses ((-1 : ℝ) ^ (k - 1) * x ^ k / (k : ℝ)) :=
      F128.divNat_encloses hk hp
    have hacc' : (acc.add (p.divNat k)).Encloses
        (∑ j ∈ range ((k + 1) - 1), (-1 : ℝ) ^ j * x ^ (j + 1) / (j + 1 : ℝ)) := by
      have hk1 : (k + 1) - 1 = (k - 1) + 1 := by omega
      rw [hk1, Finset.sum_range_succ, show k - 1 + 1 = k by omega,
        show ((k - 1 : Nat) : ℝ) + 1 = (k : ℝ) by exact_mod_cast (show k - 1 + 1 = k by omega)]
      exact F128.add_encloses hacc hterm
    have hp' : (p.mul X).neg.Encloses ((-1 : ℝ) ^ ((k + 1) - 1) * x ^ (k + 1)) := by
      have h1 := F128.neg_encloses (F128.mul_encloses hp hX)
      convert h1 using 1
      rw [show (k + 1) - 1 = (k - 1) + 1 by omega, pow_succ, pow_succ]
      ring
    have hrec := log1pAux_encloses hX n (k + 1) _ _ (by omega) hp' hacc'
    simpa only [show (k + 1) - 1 + n = k - 1 + (n + 1) by omega] using hrec

/-- `log(1 + x)` for `|x| ≤ 1/D` (`D ≥ 2`) with `N` terms and geometric remainder `≤ Q / ((N+1) D^N (D-1))`. -/
def log1p128 (D N : Nat) (X : F128) : Option F128 :=
  if Nat.ble 2 D && Nat.ble (D * X.absBound) Q then
    let s := log1pAux X N 1 X F128.zero
    let denom := (N + 1) * D ^ N * (D - 1)
    let rem := (Q + denom - 1) / denom
    some (s.addRad rem)
  else none

theorem log1p128_encloses {D N : Nat} {X Y : F128} {x : ℝ}
    (hX : X.Encloses x) (h : log1p128 D N X = some Y) :
    Y.Encloses (Real.log (1 + x)) := by
  unfold log1p128 at h
  split at h
  · rename_i hok
    simp only [Option.some.injEq] at h
    subst Y
    simp only [Bool.and_eq_true] at hok
    have hD2 : 2 ≤ D := Nat.le_of_ble_eq_true hok.1
    have hle : D * X.absBound ≤ Q := Nat.le_of_ble_eq_true hok.2
    have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    have hxD : |x| ≤ 1 / (D : ℝ) := by
      have h1 := F128.abs_le_absBound hX
      have h2 : (X.absBound : ℝ) / (Q : Nat) ≤ 1 / (D : ℝ) := by
        rw [div_le_div_iff₀ (by exact_mod_cast q_pos) hDpos]
        have : (D : ℝ) * (X.absBound : ℝ) ≤ (Q : Nat) := by exact_mod_cast hle
        linarith
      exact h1.trans h2
    have hx1 : |x| < 1 := hxD.trans_lt (by
      rw [div_lt_one hDpos]; exact_mod_cast (show 1 < D by omega))
    have hneg : |-x| < 1 := by rwa [abs_neg]
    have hsumEq : -∑ i ∈ range N, (-x) ^ (i + 1) / (i + 1 : ℝ) =
        ∑ j ∈ range N, (-1 : ℝ) ^ j * x ^ (j + 1) / (j + 1 : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (-x) ^ (j + 1) = (-1 : ℝ) ^ (j + 1) * x ^ (j + 1) by rw [← mul_pow]; ring,
        pow_succ]
      ring
    have herr : |Real.log (1 + x) - ∑ j ∈ range N, (-1 : ℝ) ^ j * x ^ (j + 1) / (j + 1 : ℝ)| ≤
        1 / (((N + 1) * D ^ N * (D - 1) : Nat) : ℝ) := by
      have hhas := Real.hasSum_pow_div_log_of_abs_lt_one hneg
      have htsum : ∑' k : ℕ, (-x) ^ (k + 1) / (k + 1 : ℝ) = -Real.log (1 + x) := by
        simpa [sub_neg_eq_add] using hhas.tsum_eq
      have hsplit := hhas.summable.sum_add_tsum_nat_add N
      rw [htsum] at hsplit
      have hdiff : Real.log (1 + x) - ∑ j ∈ range N, (-1 : ℝ) ^ j * x ^ (j + 1) / (j + 1 : ℝ) =
          -(∑' k : ℕ, (-x) ^ (k + N + 1) / (k + N + 1 : ℝ)) := by
        rw [← hsumEq]; push_cast at hsplit ⊢; linarith
      rw [hdiff, abs_neg]
      have hgeom := (hasSum_geometric_of_lt_one (abs_nonneg x) hx1).mul_left
        (|x| ^ (N + 1) / (N + 1 : ℝ))
      have htail_summable : Summable (fun k : ℕ => (-x) ^ (k + N + 1) / (k + N + 1 : ℝ)) := by
        have hs := (summable_nat_add_iff N).mpr hhas.summable
        exact hs.congr fun k => by push_cast; ring_nf
      have hmaj : ∀ k : ℕ, ‖(-x) ^ (k + N + 1) / (k + N + 1 : ℝ)‖ ≤
          (|x| ^ (N + 1) / (N + 1 : ℝ)) * |x| ^ k := by
        intro k
        rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < k + N + 1),
          show k + N + 1 = (N + 1) + k by omega, pow_add, mul_div_right_comm]
        gcongr
        linarith [show (0 : ℝ) ≤ k by positivity]
      have hle_sum : |∑' k : ℕ, (-x) ^ (k + N + 1) / (k + N + 1 : ℝ)| ≤
          |x| ^ (N + 1) / (N + 1 : ℝ) * (1 - |x|)⁻¹ := by
        rw [← Real.norm_eq_abs]
        exact (norm_tsum_le_tsum_norm htail_summable.norm).trans <|
          (htail_summable.norm.tsum_le_tsum hmaj hgeom.summable).trans_eq hgeom.tsum_eq
      refine hle_sum.trans ?_
      have h1x : 1 - 1 / (D : ℝ) ≤ 1 - |x| := by linarith
      have h1dpos : 0 < 1 - 1 / (D : ℝ) := by
        have : 1 / (D : ℝ) < 1 := by rw [div_lt_one hDpos]; exact_mod_cast (show 1 < D by omega)
        linarith
      calc |x| ^ (N + 1) / (N + 1 : ℝ) * (1 - |x|)⁻¹
          ≤ (1 / (D : ℝ)) ^ (N + 1) / (N + 1 : ℝ) * (1 - 1 / (D : ℝ))⁻¹ := by
            gcongr
        _ = 1 / (((N + 1) * D ^ N * (D - 1) : Nat) : ℝ) := by
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ D),
              Nat.cast_add, Nat.cast_one, one_div_pow, pow_succ]
            have hD1 : (D : ℝ) - 1 ≠ 0 := by
              have : (1 : ℝ) < D := by exact_mod_cast (show 1 < D by omega)
              linarith
            field_simp [hDpos.ne', hD1]
    have hpoly := log1pAux_encloses hX N 1 X F128.zero (by omega)
      (by simpa using hX) (by simp [F128.zero_encloses])
    have hpoly' : (log1pAux X N 1 X F128.zero).Encloses
        (∑ j ∈ range N, (-1 : ℝ) ^ j * x ^ (j + 1) / (j + 1 : ℝ)) := by
      simpa only [Nat.sub_self, zero_add] using hpoly
    have hdenomPos : 0 < (N + 1) * D ^ N * (D - 1) := by
      have h1 : 0 < D - 1 := by omega
      have h2 : 0 < D ^ N := Nat.pow_pos (by omega)
      exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos N) h2) h1
    have hrem : 1 / (((N + 1) * D ^ N * (D - 1) : Nat) : ℝ) ≤
        (((Q + (N + 1) * D ^ N * (D - 1) - 1) / ((N + 1) * D ^ N * (D - 1)) : Nat) : ℝ) / (Q : Nat) := by
      rw [div_le_div_iff₀ (by exact_mod_cast hdenomPos) (by exact_mod_cast q_pos), one_mul]
      exact_mod_cast Fx.le_ceilDiv_mul Q hdenomPos
    exact F128.encloses_of_abs_le hpoly' herr hrem
  · cases h

/-- Partial sum `∑_{j=0}^{n-1} (-1)^j y^{2j+1}/(2j+1)`. -/
private def arctanAux (Y2 : F128) : Nat → Nat → F128 → F128 → F128
  | 0, _, _, acc => acc
  | n + 1, j, p, acc =>
    let acc' := acc.add (p.divNat (2 * j + 1))
    let p' := (p.mul Y2).neg
    arctanAux Y2 n (j + 1) p' acc'

private theorem arctanAux_encloses {Y2 : F128} {y : ℝ} (hY2 : Y2.Encloses (y ^ 2)) :
    ∀ n j (p acc : F128),
      p.Encloses ((-1 : ℝ) ^ j * y ^ (2 * j + 1)) →
      acc.Encloses (∑ i ∈ range j, (-1 : ℝ) ^ i * y ^ (2 * i + 1) / (2 * i + 1 : ℝ)) →
      (arctanAux Y2 n j p acc).Encloses
        (∑ i ∈ range (j + n), (-1 : ℝ) ^ i * y ^ (2 * i + 1) / (2 * i + 1 : ℝ))
  | 0, j, _, acc, _, hacc => by simpa [arctanAux] using hacc
  | n + 1, j, p, acc, hp, hacc => by
    simp only [arctanAux]
    have hterm : (p.divNat (2 * j + 1)).Encloses ((-1 : ℝ) ^ j * y ^ (2 * j + 1) / (2 * j + 1 : ℝ)) := by
      have := F128.divNat_encloses (show 0 < 2 * j + 1 by omega) hp
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using this
    have hacc' : (acc.add (p.divNat (2 * j + 1))).Encloses
        (∑ i ∈ range (j + 1), (-1 : ℝ) ^ i * y ^ (2 * i + 1) / (2 * i + 1 : ℝ)) := by
      rw [Finset.sum_range_succ]
      exact F128.add_encloses hacc hterm
    have hp' : (p.mul Y2).neg.Encloses ((-1 : ℝ) ^ (j + 1) * y ^ (2 * (j + 1) + 1)) := by
      have h1 := F128.neg_encloses (F128.mul_encloses hp hY2)
      convert h1 using 1
      rw [pow_succ, show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add]; ring
    have hrec := arctanAux_encloses hY2 n (j + 1) _ _ hp' hacc'
    simpa only [show j + 1 + n = j + (n + 1) by omega] using hrec

/-- `arctan(y)` for `|y| ≤ 1/D` (`D ≥ 2`) with `N` terms and remainder `≤ 1 / ((2N+1) D^(2N-1) (D^2-1))`. -/
def arctanSmall128 (D N : Nat) (Y : F128) : Option F128 :=
  if Nat.ble 2 D && Nat.ble (D * Y.absBound) Q then
    let s := arctanAux (Y.mul Y) N 0 Y F128.zero
    let denom := (2 * N + 1) * D ^ (2 * N - 1) * (D * D - 1)
    let rem := if N == 0 then Q else (Q + denom - 1) / denom
    some (s.addRad rem)
  else none

theorem arctanSmall128_encloses {D N : Nat} (hN : 1 ≤ N) {Y Z : F128} {y : ℝ}
    (hY : Y.Encloses y) (h : arctanSmall128 D N Y = some Z) :
    Z.Encloses (Real.arctan y) := by
  unfold arctanSmall128 at h
  split at h
  · rename_i hok
    simp only [Option.some.injEq] at h
    subst Z
    simp only [Bool.and_eq_true] at hok
    have hD2 : 2 ≤ D := Nat.le_of_ble_eq_true hok.1
    have hle : D * Y.absBound ≤ Q := Nat.le_of_ble_eq_true hok.2
    have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    have hyD : |y| ≤ 1 / (D : ℝ) := by
      have h1 := F128.abs_le_absBound hY
      have h2 : (Y.absBound : ℝ) / (Q : Nat) ≤ 1 / (D : ℝ) := by
        rw [div_le_div_iff₀ (by exact_mod_cast q_pos) hDpos]
        have : (D : ℝ) * (Y.absBound : ℝ) ≤ (Q : Nat) := by exact_mod_cast hle
        linarith
      exact h1.trans h2
    have hy1 : ‖y‖ < 1 := by
      rw [Real.norm_eq_abs]
      exact hyD.trans_lt (by rw [div_lt_one hDpos]; exact_mod_cast (show 1 < D by omega))
    have hhas := Real.hasSum_arctan hy1
    have hsplit := hhas.summable.sum_add_tsum_nat_add N
    rw [hhas.tsum_eq] at hsplit
    have hdiff : Real.arctan y - ∑ i ∈ range N, (-1 : ℝ) ^ i * y ^ (2 * i + 1) / (2 * i + 1 : ℝ) =
        ∑' k : ℕ, (-1 : ℝ) ^ (k + N) * y ^ (2 * (k + N) + 1) / (2 * (k + N) + 1 : ℝ) := by
      have hsum : ∑ i ∈ range N, (-1 : ℝ) ^ i * y ^ (2 * i + 1) / ((2 * i + 1 : Nat) : ℝ) =
          ∑ i ∈ range N, (-1 : ℝ) ^ i * y ^ (2 * i + 1) / (2 * (i : ℝ) + 1) :=
        Finset.sum_congr rfl fun i _ => by push_cast; rfl
      have hts : (∑' k : ℕ, (-1 : ℝ) ^ (k + N) * y ^ (2 * (k + N) + 1) / ((2 * (k + N) + 1 : Nat) : ℝ)) =
          ∑' k : ℕ, (-1 : ℝ) ^ (k + N) * y ^ (2 * (k + N) + 1) / (2 * ((k : ℝ) + (N : ℝ)) + 1) := by
        congr 1; ext k; push_cast; ring
      rw [hsum, hts] at hsplit
      linarith
    have hy2 : |y| ^ 2 < 1 := by
      have h1 : |y| < 1 := by rwa [Real.norm_eq_abs] at hy1
      nlinarith [abs_nonneg y]
    have hgeom := (hasSum_geometric_of_lt_one (sq_nonneg |y|) hy2).mul_left
      (|y| ^ (2 * N + 1) / (2 * N + 1 : ℝ))
    have htail_s : Summable (fun k : ℕ => (-1 : ℝ) ^ (k + N) * y ^ (2 * (k + N) + 1) / (2 * (k + N) + 1 : ℝ)) := by
      have h1 := (summable_nat_add_iff N).mpr hhas.summable
      exact h1.congr fun k => by push_cast; ring
    have hmaj : ∀ k : ℕ, ‖(-1 : ℝ) ^ (k + N) * y ^ (2 * (k + N) + 1) / (2 * (k + N) + 1 : ℝ)‖ ≤
        (|y| ^ (2 * N + 1) / (2 * N + 1 : ℝ)) * (|y| ^ 2) ^ k := by
      intro k
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 2 * (k + N) + 1),
        show 2 * (k + N) + 1 = (2 * N + 1) + 2 * k by omega, pow_add, pow_mul, mul_div_right_comm]
      gcongr
      linarith [show (0 : ℝ) ≤ k by positivity]
    have herr : |Real.arctan y - ∑ i ∈ range N, (-1 : ℝ) ^ i * y ^ (2 * i + 1) / (2 * i + 1 : ℝ)| ≤
        1 / (((2 * N + 1) * D ^ (2 * N - 1) * (D * D - 1) : Nat) : ℝ) := by
      rw [hdiff, ← Real.norm_eq_abs]
      refine ((norm_tsum_le_tsum_norm htail_s.norm).trans
        ((htail_s.norm.tsum_le_tsum hmaj hgeom.summable).trans_eq hgeom.tsum_eq)).trans ?_
      have h1d2 : 0 < 1 - (1 / (D : ℝ)) ^ 2 := by
        have hlt1 : 1 / (D : ℝ) < 1 := by rw [div_lt_one hDpos]; exact_mod_cast (show 1 < D by omega)
        have hnn : 0 ≤ 1 / (D : ℝ) := by positivity
        nlinarith
      calc |y| ^ (2 * N + 1) / (2 * N + 1 : ℝ) * (1 - |y| ^ 2)⁻¹
          ≤ (1 / (D : ℝ)) ^ (2 * N + 1) / (2 * N + 1 : ℝ) * (1 - (1 / (D : ℝ)) ^ 2)⁻¹ := by
            gcongr
        _ = 1 / (((2 * N + 1) * D ^ (2 * N - 1) * (D * D - 1) : Nat) : ℝ) := by
            have hD1 : (D : ℝ) * D - 1 ≠ 0 := by
              have : (2 : ℝ) ≤ D := by exact_mod_cast hD2
              nlinarith
            have hpow : (D : ℝ) ^ (2 * N + 1) = (D : ℝ) ^ (2 * N - 1) * ((D : ℝ) * D) := by
              rw [show 2 * N + 1 = (2 * N - 1) + 2 by omega, pow_add, pow_two]
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by nlinarith : 1 ≤ D * D),
              Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
              one_div_pow, one_div_pow, hpow]
            field_simp [hDpos.ne', hD1]
    have hY2 : (Y.mul Y).Encloses (y ^ 2) := by rw [sq]; exact F128.mul_encloses hY hY
    have hpoly := arctanAux_encloses hY2 N 0 Y F128.zero (by simpa using hY) (by simp [F128.zero_encloses])
    simp only [zero_add] at hpoly
    have hNne : (N == 0) = false := by
      cases N with
      | zero => omega
      | succ _ => rfl
    simp only [hNne]
    have hdenomPos : 0 < (2 * N + 1) * D ^ (2 * N - 1) * (D * D - 1) := by
      have h4 : 4 ≤ D * D := Nat.mul_le_mul hD2 hD2
      have h1 : 0 < D * D - 1 := by omega
      have h2 : 0 < D ^ (2 * N - 1) := Nat.pow_pos (by omega)
      exact Nat.mul_pos (Nat.mul_pos (by omega) h2) h1
    have hrem : 1 / (((2 * N + 1) * D ^ (2 * N - 1) * (D * D - 1) : Nat) : ℝ) ≤
        (((Q + (2 * N + 1) * D ^ (2 * N - 1) * (D * D - 1) - 1) /
          ((2 * N + 1) * D ^ (2 * N - 1) * (D * D - 1)) : Nat) : ℝ) / (Q : Nat) := by
      rw [div_le_div_iff₀ (by exact_mod_cast hdenomPos) (by exact_mod_cast q_pos), one_mul]
      exact_mod_cast Fx.le_ceilDiv_mul Q hdenomPos
    exact F128.encloses_of_abs_le hpoly herr hrem
  · cases h

/-! ### 128-bit Packed Kronecker Dot Product (`kronDot128`) -/

def listSumInt128 : List Int → Int
  | [] => 0
  | x :: xs => x + listSumInt128 xs

private theorem listSumInt128_eq_sum (xs : List Int) :
    listSumInt128 xs = ∑ i ∈ range xs.length, xs.getD i 0 := by
  induction xs with
  | nil => simp [listSumInt128]
  | cons x xs ih =>
    simp only [listSumInt128, List.length_cons, sum_range_succ', List.getD_cons_zero,
      List.getD_cons_succ, ih, add_comm]

structure PackedVec128 where
  shifted : Nat
  absolute : Nat
  radius : Nat
  sum : Int
  deriving Repr

structure PackedW128 where
  shifted : Nat
  absRad : Nat
  radius : Nat
  sum : Int
  deriving Repr

def fits128 (B : Nat) (xs : List F128) : Bool :=
  xs.all fun x => decide (x.c.natAbs + x.r < B)

def packVec128 (S B : Nat) (xs : List F128) : PackedVec128 :=
  ⟨packNat S (xs.map fun x => (x.c + (B : Int)).toNat),
   packNat S (xs.map fun x => x.c.natAbs),
   packNat S (xs.map (·.r)),
   listSumInt128 (xs.map (·.c))⟩

def packW128 (S B : Nat) (ws : List F128) : PackedW128 :=
  ⟨packNat S ((ws.map fun w => (w.c + (B : Int)).toNat).reverse),
   packNat S ((ws.map fun w => w.c.natAbs + w.r).reverse),
   packNat S ((ws.map (·.r)).reverse),
   listSumInt128 (ws.map (·.c))⟩

@[inline] def kronDot128 (S K Bc Bw : Nat) (c : PackedVec128) (w : PackedW128) : F128 :=
  let shift := (K - 1) * S
  let mask := (1 <<< S) - 1
  let rawNat := ((c.shifted * w.shifted) >>> shift) &&& mask
  let exactDot : Int := (rawNat : Int) - (Bc : Int) * w.sum - (Bw : Int) * c.sum -
    (K : Int) * (Bc : Int) * (Bw : Int)
  let err1 := ((c.absolute * w.radius) >>> shift) &&& mask
  let err2 := ((c.radius * w.absRad) >>> shift) &&& mask
  ⟨exactDot >>> BITS, ((err1 + err2) >>> BITS) + 2⟩

private theorem fits128_get {B : Nat} {xs : List F128} (h : fits128 B xs = true) {i : Nat}
    (hi : i < xs.length) : (xs.getD i F128.zero).c.natAbs + (xs.getD i F128.zero).r < B := by
  rw [List.getD_eq_getElem _ _ hi]
  exact of_decide_eq_true ((List.all_eq_true.mp h) _ (List.getElem_mem hi))

theorem kronDot128_encloses {S K Bc Bw : Nat} {cs ws : List F128} {f g : Nat → ℝ}
    (hK : 0 < K) (hcLen : cs.length = K) (hwLen : ws.length = K)
    (hFit : K * ((2 * Bc) * (2 * Bw)) ≤ 2 ^ S)
    (hcf : fits128 Bc cs = true) (hwf : fits128 Bw ws = true)
    (hcs : ∀ i < K, (cs.getD i F128.zero).Encloses (f i))
    (hws : ∀ i < K, (ws.getD i F128.zero).Encloses (g i)) :
    (kronDot128 S K Bc Bw (packVec128 S Bc cs) (packW128 S Bw ws)).Encloses
      (∑ i ∈ range K, f i * g i) := by
  have get_map_cs {α} [Inhabited α] (fn : F128 → α) (d : α) (i : Nat) (hi : i < K) :
      (cs.map fn).getD i d = fn (cs.getD i F128.zero) := by
    have h1 : i < cs.length := hcLen.symm ▸ hi
    have h2 : i < (cs.map fn).length := by simp [h1]
    rw [List.getD_eq_getElem _ _ h2, List.getD_eq_getElem _ _ h1, List.getElem_map]
  have get_map_ws {α} [Inhabited α] (fn : F128 → α) (d : α) (i : Nat) (hi : i < K) :
      (ws.map fn).getD i d = fn (ws.getD i F128.zero) := by
    have h1 : i < ws.length := hwLen.symm ▸ hi
    have h2 : i < (ws.map fn).length := by simp [h1]
    rw [List.getD_eq_getElem _ _ h2, List.getD_eq_getElem _ _ h1, List.getElem_map]
  have hcb (i : Nat) (hi : i < K) := fits128_get hcf (hcLen.symm ▸ hi)
  have hwb (i : Nat) (hi : i < K) := fits128_get hwf (hwLen.symm ▸ hi)
  set cShiftL := cs.map (fun x => (x.c + (Bc : Int)).toNat)
  set cAbsL := cs.map (fun x => x.c.natAbs)
  set cRadL := cs.map (fun x => x.r)
  set wShiftL := ws.map (fun w => (w.c + (Bw : Int)).toNat)
  set wAbsRadL := ws.map (fun w => w.c.natAbs + w.r)
  set wRadL := ws.map (fun w => w.r)
  have hraw : ((packNat S cShiftL * packNat S wShiftL.reverse) >>> ((K - 1) * S)) &&& ((1 <<< S) - 1) =
      ∑ i ∈ range K, ((cs.getD i F128.zero).c + (Bc : Int)).toNat *
        ((ws.getD i F128.zero).c + (Bw : Int)).toNat := by
    rw [kronNat_eq_of_bounds S K (2 * Bc) (2 * Bw) cShiftL wShiftL hK (by simp [cShiftL, hcLen])
      (by simp [wShiftL, hwLen])
      (fun i hi => by rw [get_map_cs _ _ i hi]; have := hcb i hi; omega)
      (fun i hi => by rw [get_map_ws _ _ i hi]; have := hwb i hi; omega) hFit]
    apply Finset.sum_congr rfl; intro i hi
    have hiK := mem_range.mp hi
    rw [get_map_cs _ _ i hiK, get_map_ws _ _ i hiK]
  have herr1 : ((packNat S cAbsL * packNat S wRadL.reverse) >>> ((K - 1) * S)) &&& ((1 <<< S) - 1) =
      ∑ i ∈ range K, (cs.getD i F128.zero).c.natAbs * (ws.getD i F128.zero).r := by
    rw [kronNat_eq_of_bounds S K (2 * Bc) (2 * Bw) cAbsL wRadL hK (by simp [cAbsL, hcLen])
      (by simp [wRadL, hwLen])
      (fun i hi => by rw [get_map_cs _ _ i hi]; have := hcb i hi; omega)
      (fun i hi => by rw [get_map_ws _ _ i hi]; have := hwb i hi; omega) hFit]
    apply Finset.sum_congr rfl; intro i hi
    have hiK := mem_range.mp hi
    rw [get_map_cs _ _ i hiK, get_map_ws _ _ i hiK]
  have herr2 : ((packNat S cRadL * packNat S wAbsRadL.reverse) >>> ((K - 1) * S)) &&& ((1 <<< S) - 1) =
      ∑ i ∈ range K, (cs.getD i F128.zero).r * ((ws.getD i F128.zero).c.natAbs + (ws.getD i F128.zero).r) := by
    rw [kronNat_eq_of_bounds S K (2 * Bc) (2 * Bw) cRadL wAbsRadL hK (by simp [cRadL, hcLen])
      (by simp [wAbsRadL, hwLen])
      (fun i hi => by rw [get_map_cs _ _ i hi]; have := hcb i hi; omega)
      (fun i hi => by rw [get_map_ws _ _ i hi]; have := hwb i hi; omega) hFit]
    apply Finset.sum_congr rfl; intro i hi
    have hiK := mem_range.mp hi
    rw [get_map_cs _ _ i hiK, get_map_ws _ _ i hiK]
  have hcSumEq : listSumInt128 (cs.map (·.c)) = ∑ i ∈ range K, (cs.getD i F128.zero).c := by
    rw [listSumInt128_eq_sum, List.length_map, hcLen]
    apply Finset.sum_congr rfl; intro i hi
    exact get_map_cs _ _ i (mem_range.mp hi)
  have hwSumEq : listSumInt128 (ws.map (·.c)) = ∑ i ∈ range K, (ws.getD i F128.zero).c := by
    rw [listSumInt128_eq_sum, List.length_map, hwLen]
    apply Finset.sum_congr rfl; intro i hi
    exact get_map_ws _ _ i (mem_range.mp hi)
  have hexact : ((((packNat S cShiftL * packNat S wShiftL.reverse) >>> ((K - 1) * S)) &&& ((1 <<< S) - 1) : Nat) : Int) -
      (Bc : Int) * listSumInt128 (ws.map (·.c)) - (Bw : Int) * listSumInt128 (cs.map (·.c)) -
      (K : Int) * (Bc : Int) * (Bw : Int) =
      ∑ i ∈ range K, (cs.getD i F128.zero).c * (ws.getD i F128.zero).c := by
    rw [hraw, hcSumEq, hwSumEq, Nat.cast_sum]
    have hterm : ∀ i ∈ range K,
        ((((cs.getD i F128.zero).c + (Bc : Int)).toNat *
          ((ws.getD i F128.zero).c + (Bw : Int)).toNat : Nat) : Int) =
        (cs.getD i F128.zero).c * (ws.getD i F128.zero).c + (Bc : Int) * (ws.getD i F128.zero).c +
        (Bw : Int) * (cs.getD i F128.zero).c + (Bc : Int) * (Bw : Int) := by
      intro i hi
      have hiK := mem_range.mp hi
      have h1 := hcb i hiK; have h2 := hwb i hiK
      rw [Nat.cast_mul, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    ring
  unfold kronDot128 packVec128 packW128
  dsimp only
  change F128.Encloses ⟨_, _⟩ _
  rw [hexact, herr1, herr2]
  set E := (∑ i ∈ range K, (cs.getD i F128.zero).c.natAbs * (ws.getD i F128.zero).r) +
      ∑ i ∈ range K, (cs.getD i F128.zero).r * ((ws.getD i F128.zero).c.natAbs + (ws.getD i F128.zero).r)
  set D := ∑ i ∈ range K, (cs.getD i F128.zero).c * (ws.getD i F128.zero).c
  have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
  have hdiff : |(∑ i ∈ range K, f i * g i) - (D : ℝ) / (Q : Nat) / (Q : Nat)| ≤
      (E : ℝ) / (Q : Nat) / (Q : Nat) := by
    have hD : (D : ℝ) / (Q : Nat) / (Q : Nat) =
        ∑ i ∈ range K, ((cs.getD i F128.zero).c : ℝ) / (Q : Nat) * (((ws.getD i F128.zero).c : ℝ) / (Q : Nat)) := by
      simp only [D, Int.cast_sum, Int.cast_mul, Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _; ring
    have hE : (E : ℝ) / (Q : Nat) / (Q : Nat) =
        ∑ i ∈ range K, (|((cs.getD i F128.zero).c : ℝ) / (Q : Nat)| * (((ws.getD i F128.zero).r : ℝ) / (Q : Nat)) +
          |((ws.getD i F128.zero).c : ℝ) / (Q : Nat)| * (((cs.getD i F128.zero).r : ℝ) / (Q : Nat)) +
          (((cs.getD i F128.zero).r : ℝ) / (Q : Nat)) * (((ws.getD i F128.zero).r : ℝ) / (Q : Nat))) := by
      simp only [E, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, ← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _
      simp only [Nat.cast_natAbs, Int.cast_abs, abs_div]
      ring
    rw [hD, hE, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i hi => ?_)
    exact Enclosure.abs_mul_sub (hcs i (mem_range.mp hi)) (hws i (mem_range.mp hi))
  have hround : |(D : ℝ) / (Q : Nat) / (Q : Nat) - ((D >>> BITS : Int) : ℝ) / (Q : Nat)| ≤ 1 / (Q : Nat) := by
    rw [Int.shiftRight_eq_div_pow]; exact Fx.floor_grid_err D q_pos
  have hEbound : (E : ℝ) / (Q : Nat) ≤ ((E >>> BITS : Nat) : ℝ) + 1 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Fx.natDiv_bound E q_pos
  change |(∑ i ∈ range K, f i * g i) - ((D >>> BITS : Int) : ℝ) / (Q : Nat)| ≤
    (((E >>> BITS) + 2 : Nat) : ℝ) / (Q : Nat)
  calc _ ≤ |(∑ i ∈ range K, f i * g i) - (D : ℝ) / (Q : Nat) / (Q : Nat)| +
           |(D : ℝ) / (Q : Nat) / (Q : Nat) - ((D >>> BITS : Int) : ℝ) / (Q : Nat)| := abs_sub_le _ _ _
    _ ≤ (E : ℝ) / (Q : Nat) / (Q : Nat) + 1 / (Q : Nat) := add_le_add hdiff hround
    _ ≤ (((E >>> BITS : Nat) : ℝ) + 1) / (Q : Nat) + 1 / (Q : Nat) := by gcongr
    _ = _ := by push_cast; ring

end Buthe.StageTwo.Opt
