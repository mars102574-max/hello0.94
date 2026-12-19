import Psi094.Continuous.Weights
import Psi094.Continuous.Bound

/-! The interpolation error is charged per zero, including multiplicities.
The pole has already been absorbed before summing over the list. -/
namespace Psi094.Continuous
open Complex Finset Buthe.StageTwo.Opt.OSBridge
open Psi094.Interp Psi094.Weight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

def combine (x h t : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ j ∈ range 32, weight x j * f (t+offset (start x h) h j)

lemma combine_add (x h t r : ℝ) (f g : ℝ → ℝ) :
    combine x h t (fun u => r*f u + g u) = r*combine x h t f + combine x h t g := by
  simp only [combine,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => by ring)

lemma wave_exp (t γ : ℝ) (a : ℂ) :
    wave t γ a = (expI (t*γ)*a).re := by
  rw [wave,expI,mul_comm γ,mul_comm _ I]

theorem combine_wave (x h t γ : ℝ) (a : ℂ) :
    combine x h t (fun u => wave u γ a) - wave t γ a =
    (expI (t*γ)*a * (transfer 31 (start x h) h (weight x) γ - 1)).re := by
  rw [mul_sub,mul_one,sub_re,wave_exp t,transfer,Finset.mul_sum,Complex.re_sum,combine]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [wave_exp,add_mul,expI_add]
  have eqr (u : ℝ) (z : ℂ) : u*z.re = ((u:ℂ)*z).re := by simp [mul_re]
  rw [eqr]
  exact congrArg Complex.re (by ring)

def unitCost (h H : ℝ) := h/557551170 * (h*H)^31

theorem wave_error {x h H γ p : ℝ} (hx : 0 < x) (hu : x < 1)
    (hh : 0 ≤ h) (hH : 0 < H) (hp : |p| ≤ 4) (hg : 0 ≤ γ) (hl : γ ≤ H) (t : ℝ) :
    |combine x h t (fun u => wave u γ (frozen p H γ)) - wave t γ (frozen p H γ)| ≤
      4 * unitCost h H := by
  rw [combine_wave]
  refine (abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,norm_expI,one_mul]
  refine (mul_le_mul_of_nonneg_left (error hx hu hh hg hl) (norm_nonneg _)).trans ?_
  rw [mul_comm (_ * (_ * _) ^ 31) γ,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (coeff_le hp hH hg hl) (by positivity)

#print axioms wave_error
end
end Psi094.Continuous
