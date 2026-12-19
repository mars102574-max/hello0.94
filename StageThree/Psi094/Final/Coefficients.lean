import Psi094.Weight.Sweep

/-! Rational forms of the clamped ordinate and both components of the frozen weight. -/
namespace Psi094.Final.Eval
open Buthe Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedMain
open Psi094.Weight
set_option autoImplicit false
set_option maxHeartbeats 1600000

def mid (H : ℕ) (b : ZeroBox) : ℚ :=
  max 0 (min H ((b.lower + b.upper) / 2))

theorem mid_cast (H : ℕ) (b : ZeroBox) : (mid H b:ℝ) = boxClampedMid H b := by
  unfold mid boxClampedMid boxMid
  push_cast
  rfl

def polyQ (z : ℚ) : ℚ :=
  2/3 + ∑ k ∈ Finset.range 15, z^(k+1) * ((dyad k:ℚ) / unit80)

def smoothQ (y : ℚ) : ℚ :=
  2*y/(1+y) + 2*y*(1-y)*polyQ (y^2 - 1/4)

private theorem poly_cast (z : ℚ) :
    ((polyQ z:ℝ):ℂ) = fixed ((z:ℝ):ℂ) := by
  unfold polyQ fixed Weight.c
  push_cast
  rfl

private theorem smooth_cast (y : ℚ) :
    ((smoothQ y:ℝ):ℂ) = frozenJ y := by
  unfold smoothQ frozenJ
  rw [Rat.cast_add,Complex.ofReal_add,Rat.cast_mul,Complex.ofReal_mul,poly_cast]
  unfold Weight.u
  push_cast
  rfl

def reQ (H : ℕ) (p g : ℚ) : ℚ :=
  (1/2)/(1/2*(1/2) + g*g) + p*(1-g/H)/H

def imQ (H : ℕ) (g : ℚ) : ℚ :=
  -g/(1/2*(1/2) + g*g) + smoothQ (g/H)/H

theorem re_cast (H : ℕ) (p g : ℚ) :
    (reQ H p g:ℝ) = (frozen p H g).re := by
  have hj := smooth_cast (g/H)
  rw [Rat.cast_div, Rat.cast_natCast] at hj
  rw [frozen, ← hj, one_div]
  unfold reQ line
  simp [Complex.inv_re, Complex.normSq_apply]

theorem im_cast (H : ℕ) (p g : ℚ) :
    (imQ H g:ℝ) = (frozen p H g).im := by
  have hj := smooth_cast (g/H)
  rw [Rat.cast_div, Rat.cast_natCast] at hj
  rw [frozen, ← hj, one_div]
  unfold imQ line
  simp [Complex.inv_im, Complex.normSq_apply]

end Psi094.Final.Eval
