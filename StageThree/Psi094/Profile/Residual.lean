import Psi094.Bezier.Envelope
import Psi094.Orbit.Wave
import Psi094.Profile.Kernel

/-! In the denser sweep the leading coefficient is the pole. The seventh
moment suffices, because its amplitude cancels a power of frequency. -/
namespace Psi094.Profile
open Psi094.Bezier (poly coeff weights fact factor_bound)
open Finset Complex Buthe.StageTwo.Opt.OSBridge
open Psi094.Weight Psi094.Interp Psi094.Continuous Psi094.Orbit
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

def pitch0 : ℝ := 1/4096
def left0 (x : ℝ) := -(3+x)*pitch0
def rate0 : ℝ := pitch0*(44/5040)*pitch0^7/8

theorem difference (t γ x : ℝ) (a : ℂ) :
    poly x (fun j => wave (t + offset (left0 x) pitch0 j) γ a) - wave t γ a =
      (expI (t*γ)*a*(transfer 7 (left0 x) pitch0 (coeff x) γ-1)).re := by
  rw [mul_sub,mul_one,sub_re,wave_exp t,transfer,Finset.mul_sum,Complex.re_sum,Psi094.Bezier.poly]
  refine congrArg (fun r : ℝ => r - (expI (t*γ)*a).re) ?_
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [wave_exp,add_mul,expI_add]
  have he (v : ℝ) (z : ℂ) : v*z.re = ((v:ℂ)*z).re := by simp [mul_re]
  rw [he]
  exact congrArg Complex.re (by ring)

theorem wave_bound {x γ : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (hg : 0 ≤ γ) (t : ℝ) :
    |poly x (fun j => wave (t+offset (left0 x) pitch0 j) γ (lead γ)) -
      wave t γ (lead γ)| ≤ rate0*γ^7 := by
  rw [difference]
  refine (abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,norm_expI,one_mul]
  have h := transfer_sharp (weights x pitch0) hg
  have hp : 0 ≤ pitch0 := by norm_num [pitch0]
  rw [abs_mul,abs_of_nonneg hp] at h
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans ?_
  have hq : ‖lead γ‖ * γ ≤ 1 := pole_le hg
  calc
    _ = (‖lead γ‖*γ) * (pitch0*|fact x| *pitch0^7/8*γ^7) := by push_cast;ring
    _ ≤ 1*(pitch0*(44/5040)*pitch0^7/8*γ^7) := by gcongr;exact factor_bound hx hu
    _ = _ := by rw [one_mul,rate0]

theorem tone_bound {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (k g : ℕ) :
    |poly x (fun j => tone (mode 0) g (169757+((k+j:ℕ):ℝ))) -
      tone (mode 0) g (169760+k+x)| ≤ rate0*(freq (mode 0) g)^7 := by
  have ht (j : ℕ) : time (mode 0) (169757+((k+j:ℕ):ℝ)) =
      time (mode 0) (169760+k+x)+offset (left0 x) pitch0 j := by
    simp only [time,mode,offset,left0,pitch0]
    push_cast
    ring
  simp only [tone_wave,ht]
  exact wave_bound hx hu (by unfold freq;positivity) _

#print axioms tone_bound
end
end Psi094.Profile
