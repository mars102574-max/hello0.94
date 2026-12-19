import Psi094.RS.Scalar
import Opt.OSFFTSincBridge

/-! Feed a centered main polynomial and the rotating phase to the
first-order checker. The projection onto the real part is an exact
integer dot product at Q96, with no condition on the sample norm. -/
namespace Psi094.RS.Dot
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.Opt.OSFFTSincNarrow Buthe.Opt.OSFFTSincBridge
open Real
set_option autoImplicit false
set_option maxHeartbeats 1900000

def raw (x : ℕ) : ℤ := (x:ℤ) - B48

def size (z : CN48) := (raw z.re).natAbs + (raw z.im).natAbs

def realNum (r z : CN48) := 2*(raw r.re * raw z.re - raw r.im * raw z.im)

def cost (ef ez : ℕ) (z : CN48) := 2*(ef*size z + ez*Q48)

def check (ν m ef ez : ℕ) (r z : CN48) (neg : Bool) :=
  Horner.accepts ν m (realNum r z) (cost ef ez z) neg

theorem n48 (x : ℕ) : n48Val x = (raw x:ℝ)/Q48R := by
  rw [raw,n48Val,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
theorem size_ok (z : CN48) : ‖cn48Val z‖ ≤ (size z:ℝ)/Q48R := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [cn48Val_re,cn48Val_im,n48,n48,abs_div,abs_div,abs_of_pos Q48R_pos,← add_div,
    size,Nat.cast_add,Nat.cast_natAbs,Nat.cast_natAbs,Int.cast_abs,Int.cast_abs]

theorem dot (r z : CN48) :
    (realNum r z:ℝ)/Horner.S = 2*(cn48Val r * cn48Val z).re := by
  have he : (Horner.S:ℝ) = Q48R^2 := by norm_num [Horner.S,Q48R,Q48]
  simp only [he,realNum,Int.cast_mul,Int.cast_sub,Int.cast_ofNat,Complex.mul_re,
    cn48Val_re,cn48Val_im,n48]
  ring

theorem allowance (ef ez : ℕ) (z : CN48) :
    2 * ((ef:ℝ)/Q48R * ((size z:ℝ)/Q48R) + (ez:ℝ)/Q48R) =
      (cost ef ez z:ℝ)/Horner.S := by
  have he : (Horner.S:ℝ) = Q48R^2 := by norm_num [Horner.S,Q48R,Q48]
  simp only [he,cost,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  have hp := Q48R_pos
  change _ = 2 * ((ef:ℝ)*size z + ez*Q48R) / Q48R^2
  field_simp
  ring

variable {ν m ef ez : ℕ} {z r : CN48} {t : ℝ} {neg : Bool}

theorem project
    (hr : ‖cn48Val r - expI (sincTargetPhase ν t)‖ ≤ (ef:ℝ)/Q48R)
    (hz : ‖cn48Val z - centeredMainPoly ν t‖ ≤ (ez:ℝ)/Q48R) :
    |(realNum r z:ℝ)/Horner.S - Horner.main ν t| ≤ (cost ef ez z:ℝ)/Horner.S := by
  rw [dot,Horner.main,← two_re_rot_mul_centeredMainPoly,← mul_sub,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),← Complex.sub_re,← allowance]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (by norm_num)
  set u := expI (sincTargetPhase ν t)
  rw [show cn48Val r*cn48Val z-u*centeredMainPoly ν t =
    (cn48Val r-u)*cn48Val z + u*(cn48Val z-centeredMainPoly ν t) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,show ‖u‖=1 from norm_expI _,one_mul]
  exact add_le_add (mul_le_mul hr (size_ok z) (norm_nonneg _)
    ((norm_nonneg _).trans hr)) hz

theorem sign (ht : 16 ≤ t/(2*π)) (hf : ⌊Real.sqrt (t/(2*π))⌋₊ = ν)
    (hm : |(m:ℝ)/Q96R - (Real.sqrt (t/(2*π))-ν)| ≤ 1/Q48R)
    (hr : ‖cn48Val r - expI (sincTargetPhase ν t)‖ ≤ (ef:ℝ)/Q48R)
    (hz : ‖cn48Val z - centeredMainPoly ν t‖ ≤ (ez:ℝ)/Q48R)
    (hc : check ν m ef ez r z neg = true) :
    if neg then Zeta.hardyZ t < 0 else 0 < Zeta.hardyZ t := by
  apply Horner.sign ht hf _ (project hr hz) hc
  exact hm.trans (by norm_num [Q48R,Q48])

#print axioms project
#print axioms sign
end Psi094.RS.Dot
