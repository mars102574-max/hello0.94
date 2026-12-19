module

public import Zeta.RiemannSiegel.InnerSharp

/-! A rational even polynomial dominates the central and outer estimates.
Integrating its two Gaussian weights gives a dimensionless constant. -/

@[expose] public section
open Complex MeasureTheory
open scoped Real
namespace Zeta.RiemannSiegel
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3600000
set_option Elab.async false

namespace Narrow

def poly (u : ℝ) := 1/10 + 5/2*u^2 + 15*u^4 + 20*u^6

def envelope (Y : ℝ) := 2/5*Y^2 + 14/5*Y^4 + 5/2*Y^6

def bell (b u : ℝ) := Real.exp (-b*u^2) * poly u

def weight (u : ℝ) := 23/10 * bell 12 u + 1/1000 * bell 6 u

theorem poly_nonneg (u : ℝ) : 0 ≤ poly u := by unfold poly; positivity

theorem weight_nonneg (u : ℝ) : 0 ≤ weight u := by unfold weight bell poly; positivity

theorem envelope_le {Y u : ℝ} (h : Y^2 ≤ 2*u^2 + 1/8) : envelope Y ≤ poly u := by
  have h2 : Y^4 ≤ (2*u^2+1/8)^2 := by
    rw [show Y^4 = (Y^2)^2 by ring]
    exact pow_le_pow_left₀ (sq_nonneg Y) h 2
  have h3 : Y^6 ≤ (2*u^2+1/8)^3 := by
    rw [show Y^6 = (Y^2)^3 by ring]
    exact pow_le_pow_left₀ (sq_nonneg Y) h 3
  unfold envelope poly
  linarith only [h,h2,h3,sq_nonneg u,show 0 ≤ u^4 by positivity]

theorem bell_int {b : ℝ} (hb : 0 < b) (d : ℝ) :
    Integrable fun w : ℝ => bell b (w+d) :=
  (integrable_exp_neg_mul_sq_mul_even_poly hb (1/10) (5/2) 15 20).comp_add_right d

theorem bell_value {b : ℝ} (hb : 0 < b) (d : ℝ) :
    (∫ w : ℝ, bell b (w+d)) =
    (1/10 + (5/2)/(2*b) + 3*15/(4*b^2) + 15*20/(8*b^3)) * Real.sqrt (π/b) :=
  integral_exp_neg_mul_sq_mul_even_poly_comp_add_right hb (1/10) (5/2) 15 20 d

theorem weight_int (d : ℝ) : Integrable fun w : ℝ => weight (w+d) :=
  ((bell_int (b:=12) (by norm_num) d).const_mul (23/10)).add
    ((bell_int (b:=6) (by norm_num) d).const_mul (1/1000))

theorem integrated (d : ℝ) : (∫ w : ℝ, weight (w+d)) ≤ 36/100 := by
  have h1 : Real.sqrt (π/12) ≤ 512/1000 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by linarith [Real.pi_lt_d4])
  have h2 : Real.sqrt (π/6) ≤ 724/1000 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by linarith [Real.pi_lt_d4])
  unfold weight
  rw [integral_add ((bell_int (b:=12) (by norm_num) d).const_mul (23/10))
      ((bell_int (b:=6) (by norm_num) d).const_mul (1/1000)),
    integral_const_mul, integral_const_mul, bell_value (by norm_num), bell_value (by norm_num)]
  linarith only [h1,h2]

#print axioms integrated
end Narrow

end
end Zeta.RiemannSiegel

