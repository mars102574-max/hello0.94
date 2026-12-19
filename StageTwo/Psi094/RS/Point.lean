module

public import Psi094.RS.Lens

/-! The near estimate applies in a fixed disk of radius 3 once √T is at least 100.
Outside the disk the broader Gaussian takes over. -/

public section
open Complex MeasureTheory
open scoped Real
namespace Zeta.RiemannSiegel
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3600000
set_option Elab.async false

namespace Narrow

theorem point {t : ℝ} (ht : 0 < t) {ν : ℕ} {p S w : ℝ}
    (hS : S = Real.sqrt (t/(2*π))) (hs : 100 ≤ S) (hp : p = S - ν)
    (hκ : |1/2-p| ≤ 1/2) (hu : ‖line (1/2) w - (p:ℂ)‖ ≤ S/2) :
    ‖modelIntegrand (p:ℂ) (1/2) w *
      (exp (saddleDiscrepancy t (line ((ν:ℝ)+1/2) w)) - 1 -
        saddleLinear (line (1/2) w - (p:ℂ)) / (S:ℂ))‖ ≤
      (1/(Real.sqrt 2 * (t/(2*π)))) * weight (w+(1/2-p)/2) := by
  have hhalf : (1/2:ℝ) = (0:ℤ)+1/2 := by norm_num
  have hT : 0 < t/(2*π) := by positivity
  have hTS : S^2 = t/(2*π) := hS ▸ Real.sq_sqrt hT.le
  have hxy := line_sub_ofReal_sub hp w
  have hx : ‖line ((ν:ℝ)+1/2) w - (Real.sqrt (t/(2*π)):ℂ)‖ ≤ Real.sqrt (t/(2*π))/2 := by
    rw [← hS,hxy]
    exact hu
  rw [← hTS]
  refine lens (Y:=‖line (1/2) w - (p:ℂ)‖) (a:=1/2-p)
    hs (norm_nonneg _) ?_ (norm_line_sub_ofReal_sq _ _ _) ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith [(abs_le.mp hκ).1,(abs_le.mp hκ).2]
  · exact (norm_modelIntegrand_le (p:ℂ) hhalf w).trans_eq
      (congrArg (fun z : ℝ => z/Real.sqrt 2) (norm_exp_two_pi_mul_I_mul_line_sub_sq' p w))
  · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (by linarith : 0 ≤ S)]
    exact div_le_div_of_nonneg_right (norm_saddleLinear_le _) (by linarith)
  · intro h
    have hx' : ‖line ((ν:ℝ)+1/2) w - (Real.sqrt (t/(2*π)):ℂ)‖ ≤ 3/100*Real.sqrt (t/(2*π)) := by
      rw [← hS,hxy]
      linarith
    have z := small_saddle_linear ht hx'
    rw [← hS,hxy,← hTS] at z
    exact z
  · have z := norm_saddleDiscrepancy_sub_linear_le ht hx
    rw [← hS,hxy,← hTS] at z
    exact z
  · have z := norm_saddleDiscrepancy_le ht hx
    rw [← hS,hxy] at z
    exact z
  · have z := norm_saddleDiscrepancy_le' ht hx
    rw [← hS,hxy] at z
    exact z

#print axioms point
end Narrow

end
end Zeta.RiemannSiegel

