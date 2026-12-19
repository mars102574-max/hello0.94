import Psi094.Final.Ball
import Psi094.Final.Phase
import Psi094.Final.Coefficients

namespace Psi094.Final.Eval
open Buthe Buthe.Opt.Stage3BandlimitedMain Psi094.Weight
set_option autoImplicit false
set_option maxHeartbeats 1400000

def value (H : ℕ) (p t g : ℚ) : Ball :=
  let a : Ball := ⟨cosine (g*t), epsilon⟩
  let b : Ball := ⟨sine (g*t), epsilon⟩
  (a.mul (reQ H p g)).add (b.mul (-imQ H g))

theorem value_sound {g t : ℚ} (H : ℕ) (p : ℚ) (ok : InRange (g*t)) :
    (value H p t g).Covers (wave t g (frozen p H g)) := by
  obtain ⟨hc,hs⟩ := phase ok
  have c : (Ball.mk (cosine (g*t)) epsilon).Covers (Real.cos (↑(g*t):ℝ)) := hc
  have s : (Ball.mk (sine (g*t)) epsilon).Covers (Real.sin (↑(g*t):ℝ)) := hs
  have h := (c.mul (reQ H p g)).add (s.mul (-imQ H g))
  rw [re_cast, Rat.cast_neg, im_cast H p, Rat.cast_mul] at h
  rw [wave, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  convert h using 1
  · rfl
  · ring

def item (H : ℕ) (p t : ℚ) (b : ZeroBox) : Ball :=
  ((value H p t (mid H b)).mul (2*b.multiplicity)).rounded

def allowed (H : ℕ) (t : ℚ) (xs : List ZeroBox) : Bool :=
  xs.all (fun b => decide (InRange (mid H b * t)))

def sample (H : ℕ) (p t : ℚ) (xs : List ZeroBox) : Ball :=
  xs.foldr (fun b z => (item H p t b).add z) ⟨0,0⟩

variable {H : ℕ} {p t : ℚ} {xs ys : List ZeroBox}

theorem item_sound {b : ZeroBox} (ok : InRange (mid H b * t)) :
    (item H p t b).Covers (2 * ((b.multiplicity:ℝ) *
      wave t (boxClampedMid H b) (frozen p H (boxClampedMid H b)))) := by
  have h := ((value_sound H p ok).mul (2*b.multiplicity)).rounded
  rw [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, mid_cast, mul_assoc] at h
  exact h

theorem sample_sound (ok : allowed H t xs = true) :
    (sample H p t xs).Covers (sweep H t xs (frozen p H)) := by
  induction xs with
  | nil => simp [sample,Ball.Covers,sweep]
  | cons b xs ih =>
    rw [allowed,List.all_cons,Bool.and_eq_true] at ok
    have hi := item_sound (p:=p) (b:=b) (H:=H) (t:=t) (of_decide_eq_true ok.1)
    rw [sweep,List.map_cons,List.sum_cons,mul_add]
    exact hi.add (ih ok.2)

theorem sample_append (H : ℕ) (p t : ℚ) (xs ys : List ZeroBox) :
    sample H p t (xs ++ ys) = (sample H p t xs).add (sample H p t ys) := by
  induction xs with
  | nil => simp [sample,Ball.add]
  | cons b xs ih =>
    simp only [List.cons_append, sample, List.foldr_cons] at ih ⊢
    rw [ih]
    simp only [Ball.add,add_assoc]

end Psi094.Final.Eval
