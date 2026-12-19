import Psi094.Interp.Point
import Psi094.Interp.Cache
import Opt.FastEndpoint
import Opt.OSFFTSincBridge

/-! A single chirp grid can evaluate the Dirichlet head in the
Euler–Maclaurin formula. It uses ν=N-1, independently of the location
of the Riemann–Siegel saddle. Neither ν nor the sign is inferred by
rounding a floating-point approximation. -/
namespace Psi094.EM
open Complex Finset Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.Opt.OSFFTSincNarrow Buthe.Opt.OSFFTSincBridge
open Buthe.Opt.Stage2TopWindowGlue Psi094.Interp
set_option autoImplicit false
set_option maxHeartbeats 700000

def coord (x r : Nat) : F128 := (n48ToF128 x).addRad (r * 2^80)

lemma coord_ok {x r : Nat} {y : ℝ} (h : |y - n48Val x| ≤ r / Q48R) :
    (coord x r).Encloses y := by
  have hq : ((Q:Nat):ℝ) = Q48R * (2:ℝ)^80 := by
    rw [Q48R_eq_pow48,← pow_add,show Q = 2^128 from rfl,Nat.cast_pow,Nat.cast_ofNat]
  refine F128.addRad_encloses (n48ToF128_encloses x) ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,hq,mul_div_mul_right _ _ (by positivity : (2:ℝ)^80 ≠ 0)]
  exact h

def enclose (z : CN48) (r : Nat) : C128 :=
  (coord z.re r, coord z.im r)

lemma enclose_ok {z : CN48} {r : Nat} {w : ℂ} (h : ‖cn48Val z - w‖ ≤ r / Q48R) :
    (enclose z r).Encloses w := by
  rw [norm_sub_rev] at h
  exact ⟨coord_ok ((abs_re_le_norm _).trans h),coord_ok ((abs_im_le_norm _).trans h)⟩

def unrotate (lg : F128) (x : Nat) (z : CN48) (r : Nat) : Option C128 := do
  let cs ← cosSin128 (((lg.divPow2 1).mul (F128.ofQ80 x)).neg)
  return C128.mul cs (enclose z r)

theorem unrotate_ok {ν x r : Nat} {lg : F128} {z : CN48} {v : C128}
    (hl : lg.Encloses (Real.log (ν:ℝ)))
    (hz : ‖cn48Val z - centeredMainPoly ν (sfrac false x (2^80))‖ ≤ r / Q48R)
    (hok : unrotate lg x z r = some v) :
    v.Encloses (BSN.headSumC (1/2 + I * (sfrac false x (2^80):ℝ)) (ν+1)) := by
  simp only [unrotate,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hok
  obtain ⟨cs,hcs,rfl⟩ := hok
  have ht := F128.ofQ80_encloses x
  have hh : (lg.divPow2 1).Encloses (Real.log (ν:ℝ)/2) := by
    simpa using F128.divPow2_encloses 1 hl
  have hrot := cosSin128_encloses (F128.neg_encloses (F128.mul_encloses hh ht)) hcs
  have hce : C128.Encloses cs (expI (-(Real.log (ν:ℝ)/2*sfrac false x (2^80)))) := by
    exact ⟨by rw [expI_re];exact hrot.1,by rw [expI_im];exact hrot.2⟩
  have he := C128.mul_encloses hce (enclose_ok hz)
  rw [centeredMainPoly_eq_expI_mul_headSumC,← mul_assoc,← expI_add,
    neg_add_cancel,expI_zero,one_mul] at he
  exact he

#print axioms unrotate_ok
end Psi094.EM
