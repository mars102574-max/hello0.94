import Psi094.Orbit.Prec

/-! The two real coordinates determine the real part of e^(itγ)/ρ
on the critical line. The denominator is bounded away from zero. -/
namespace Psi094.Orbit
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

def amp (γ x y : ℝ) := (1/2*x+γ*y)/(1/4+γ^2)

theorem amp_bound {γ x y e : ℝ} (hg : 14 ≤ γ) (hx : |x| ≤ e) (hy : |y| ≤ e) :
    |amp γ x y| ≤ e/12 := by
  have hp : 0 < 1/4+γ^2 := by positivity
  have hg' : 0 ≤ γ := by linarith
  have he : 0 ≤ e := (abs_nonneg _).trans hx
  rw [amp,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hg',abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num))
    (mul_le_mul_of_nonneg_left hy hg')).trans ?_
  have hb : 12*(1/2+γ) ≤ 1/4+γ^2 := by nlinarith [sq_nonneg (γ-14)]
  linarith only [mul_le_mul_of_nonneg_right hb he]

theorem amp_delta {γ x y x' y' : ℝ} (hg : 14 ≤ γ)
    (hx : |x-x'| ≤ 224/Q48R) (hy : |y-y'| ≤ 224/Q48R) :
    |amp γ x y - amp γ x' y'| ≤ 20/Q48R := by
  rw [show amp γ x y - amp γ x' y' = amp γ (x-x') (y-y') by unfold amp;ring]
  exact (amp_bound hg hx hy).trans (by norm_num [Q48R,Q48])

lemma amp_eq {w : ℝ} (hw : 0 < w) (g x y : ℝ) :
    amp (g/(2*w)) x y * (w*w+g*g) = 2*w*(w*x+g*y) := by
  have hl : 0 < 1/4+(g/(2*w))^2 := by positivity
  unfold amp
  field_simp
  ring

theorem anchor_ok {w g : ℕ} {x y : ℝ} {z : CN48}
    (hw : 0 < w) (hg : 14 ≤ (g:ℝ)/(2*w)) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hc : |n48Val z.re-x| ≤ 224/Q48R) (hs : |n48Val z.im-y| ≤ 224/Q48R) :
    Near 21 (anchor w g z) (amp ((g:ℝ)/(2*w)) x y) := by
  have h := amp_bound hg hx hy
  have hd := amp_delta hg hc hs
  have hl : -1 ≤ amp ((g:ℝ)/(2*w)) (n48Val z.re) (n48Val z.im) := by
    norm_num [Q48R,Q48] at hd
    linarith [(abs_le.mp h).1,(abs_le.mp hd).1]
  rw [show (21:ℝ)=1+20 by norm_num]
  change Near (1+20) (((Q48*(w*w+g*g)+2*w*(w*z.re+g*z.im))-2*w*((w+g)*B48))/(w*w+g*g))
    (amp ((g:ℝ)/(2*w)) x y)
  refine Near.bump (b:=20) ?_ hd
  refine (floorQ (by positivity : 0 < w*w+g*g) hl ?_).2
  push_cast
  have he := amp_eq (show (0:ℝ) < w by exact_mod_cast hw) g (n48Val z.re) (n48Val z.im)
  rw [mul_right_comm (_+1) (281474976710656:ℝ),add_mul (amp _ _ _),he]
  simp only [n48Val,B48R,Q48R,Q48]
  push_cast
  ring

#print axioms anchor_ok
end
end Psi094.Orbit
