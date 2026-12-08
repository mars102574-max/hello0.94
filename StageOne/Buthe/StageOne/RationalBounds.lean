import Buthe.StageTwo.UnitLog
import Buthe.StageOne

namespace Buthe.StageOne
open Buthe.StageTwo PsiSlice

/-- Interpret the project's unnormalised positive fractions as Lean core rationals. -/
def rat (x : PosRat) : Rat := x.num / (x.den : Rat)

theorem rat_spec (a : PosRat) : rat a * a.den = (a.num : Rat) :=
  Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr a.positive))

theorem rat_nonneg (a : PosRat) : 0 ≤ rat a := by
  apply Rat.le_of_mul_le_mul_right (c := a.den) _ (Rat.natCast_pos.mpr a.positive)
  rw [Rat.zero_mul, rat_spec]
  exact Rat.natCast_nonneg

theorem rat_le {a b : PosRat} (h : a ≤ b) : rat a ≤ rat b := by
  have ha := rat_spec a
  have hb := rat_spec b
  have hc := Rat.natCast_le_natCast.mpr h
  simp only [Rat.natCast_mul] at hc
  apply Rat.le_of_mul_le_mul_right (c := a.den) _ (Rat.natCast_pos.mpr a.positive)
  apply Rat.le_of_mul_le_mul_right (c := b.den) _ (Rat.natCast_pos.mpr b.positive)
  calc rat a * a.den * b.den = (a.num : Rat)*b.den := by rw [ha]
       _ ≤ (b.num : Rat)*a.den := hc
       _ = rat b * a.den * b.den := by rw [←hb]; grind

theorem swap_mul (a b c : Rat) : a*b*c=a*c*b := by grind

private theorem cancel_right {x y c : Rat} (hc : 0 < c) (e : x*c = y*c) : x=y :=
  Rat.le_antisymm (Rat.le_of_mul_le_mul_right (by rw [e]; exact Rat.le_refl) hc)
    (Rat.le_of_mul_le_mul_right (by rw [e]; exact Rat.le_refl) hc)

theorem rat_add (a b : PosRat) : rat (a.add b) = rat a + rat b := by
  have h := rat_spec (a.add b)
  change rat (a.add b) * (↑(a.den*b.den) : Rat) = ↑(a.num*b.den+b.num*a.den) at h
  simp only [Rat.natCast_mul,Rat.natCast_add] at h
  have ha := rat_spec a
  have hb := rat_spec b
  have hd := Rat.mul_pos (Rat.natCast_pos.mpr a.positive) (Rat.natCast_pos.mpr b.positive)
  apply cancel_right hd
  calc rat (a.add b) * (a.den*b.den : Rat) = _ := h
       _ = _ := by rw [←ha,←hb]; grind

theorem rat_mul (a b : PosRat) : rat (a.mul b) = rat a * rat b := by
  have h := rat_spec (a.mul b)
  change rat (a.mul b) * (↑(a.den*b.den) : Rat) = ↑(a.num*b.num) at h
  simp only [Rat.natCast_mul] at h
  have hd := Rat.mul_pos (Rat.natCast_pos.mpr a.positive) (Rat.natCast_pos.mpr b.positive)
  apply cancel_right hd
  calc rat (a.mul b) * (a.den*b.den : Rat) = _ := h
       _ = _ := by rw [←rat_spec a, ←rat_spec b]; grind

theorem rat_pow (z : PosRat) (n : Nat) : rat (z.pow n) = rat z ^ n := by
  induction n with
  | zero => simp [rat,PosRat.pow,Rat.pow_zero,Nat.pow_zero]; decide +kernel
  | succ n ih =>
    have e := PosRat.pow_succ z n
    rw [Rat.le_antisymm (rat_le e.1) (rat_le e.2),rat_mul,ih,Rat.pow_succ]

abbrev scaleQ : Rat := (PsiSlice.unit : Rat)
def ContainsQ (iv : Interval) (q : Rat) : Prop :=
  (iv.lo : Rat) ≤ q * scaleQ ∧ q * scaleQ ≤ (iv.hi : Rat)

theorem contains_add {a b : Interval} {x y : Rat} (hx : ContainsQ a x) (hy : ContainsQ b y) :
    ContainsQ (a.add b) (x+y) := by
  obtain ⟨al,au⟩ := hx
  obtain ⟨bl,bu⟩ := hy
  unfold ContainsQ Interval.add
  simp only [Rat.intCast_add, Rat.add_mul]
  constructor <;> grind

private theorem floor_mul (a b : Int) (hb : 0 < b) :
    ((a / b : Int) : Rat) * (b : Rat) ≤ (a : Rat) := by
  rw [← Rat.intCast_mul]
  exact Rat.intCast_le_intCast.mpr (Int.ediv_mul_le _ (by omega))

theorem contains_scale {iv : Interval} {x : Rat} (h : ContainsQ iv x)
    (a b : Int) (ha : 0 ≤ a) (hb : 0 < b) : ContainsQ (iv.scale a b) (x*(a:Rat)/(b:Rat)) := by
  have ba := Rat.intCast_pos.mpr hb
  have aa := Rat.intCast_nonneg.mpr ha
  have q := Rat.div_mul_cancel (a := x*(a:Rat)) (Rat.ne_of_gt ba)
  have l := floor_mul (iv.lo*a) b hb
  have u := floor_mul (-iv.hi*a) b hb
  simp only [Rat.intCast_mul,Rat.intCast_neg] at l u
  have lx := Rat.mul_le_mul_of_nonneg_right h.1 aa
  have ux := Rat.mul_le_mul_of_nonneg_right h.2 aa
  unfold ContainsQ Interval.scale
  simp only [Rat.intCast_neg]
  have e : (x*(a:Rat)/b)*scaleQ*b = (x*scaleQ)*a := by
    calc _ = ((x*(a:Rat)/b)*b)*scaleQ := swap_mul ..
         _ = _ := by rw [q]; exact swap_mul ..
  constructor <;> apply Rat.le_of_mul_le_mul_right (c := (b:Rat)) _ ba <;> rw [e]
  · exact Rat.le_trans l lx
  · rw [Rat.neg_mul] at u ⊢
    exact Rat.le_trans ux (by simpa using Rat.neg_le_neg u)

theorem contains_ratio (a b : Int) (hb : 0 < b) : ContainsQ (Interval.ratio a b) ((a:Rat)/b) := by
  have ba := Rat.intCast_pos.mpr hb
  have q := Rat.div_mul_cancel (a := (a:Rat)) (Rat.ne_of_gt ba)
  have l := floor_mul (a*unit) b hb
  have u := floor_mul (-a*unit) b hb
  simp only [Rat.intCast_mul,Rat.intCast_neg] at l u
  unfold ContainsQ Interval.ratio
  simp only [Rat.intCast_neg]
  have e : ((a:Rat)/b)*scaleQ*b = (a:Rat)*scaleQ := by
    rw [swap_mul, q]
  constructor <;> apply Rat.le_of_mul_le_mul_right (c := (b:Rat)) _ ba <;> rw [e]
  · exact l
  · rw [Rat.neg_mul] at u ⊢
    simpa using Rat.neg_le_neg u

end Buthe.StageOne
