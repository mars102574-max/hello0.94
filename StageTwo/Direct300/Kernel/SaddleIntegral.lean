module
public import Direct300.Kernel.SaddleTaylor
import all Zeta.RiemannSiegel.OuterSharp

@[expose] public section
open Complex MeasureTheory
open scoped Real
namespace Zeta.RiemannSiegel.HighOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

def shape (t : ℝ) (ν : ℕ) (w : ℝ) : ℂ :=
  modelIntegrand ((Real.sqrt (t/(2*π)) - ν:ℝ):ℂ) (1/2) w

def kernel (t : ℝ) (ν : ℕ) (w : ℝ) : ℂ :=
  shape t ν w * exp (saddleDiscrepancy t (line ((ν:ℝ)+1/2) w))

def approx (t : ℝ) (ν : ℕ) (w : ℝ) : ℂ :=
  shape t ν w * polynomial (exponent t (displacement t ν w))

def integralTerm (t : ℝ) (ν : ℕ) : ℂ :=
  saddleFactor t ν * ((1+I) * ∫ w in Set.Icc (-6:ℝ) 6, approx t ν w)

private theorem decay : Real.exp (-(3:ℝ)*6^2) ≤ 1/10^45 := by
  rw [show -(3:ℝ)*6^2 = -((108:ℕ)*1:ℝ) by norm_num,Real.exp_neg,Real.exp_nat_mul]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8/3)
    (show (8:ℝ)/3 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 108
  rw [inv_le_comm₀ (by positivity) (by positivity)]
  exact le_trans (by norm_num) h

theorem tail {t : ℝ} (ht : 0 < t)
    (hs : 8192 ≤ Real.sqrt (t/(2*π))) {ν : ℕ} (lo : (ν:ℝ) ≤ Real.sqrt (t/(2*π)))
    (hi : Real.sqrt (t/(2*π)) ≤ ν+1) :
    ‖(1+I) * ∫ w in (Set.Icc (-6:ℝ) 6)ᶜ, kernel t ν w‖ ≤ 1/10^45 := by
  let a : ℝ := ν+1/2
  let S := Real.sqrt (t/(2*π))
  have hS : S^2 = t/(2*π) := Real.sq_sqrt (by positivity)
  have hmin : 8192 ≤ S := hs
  have ha : 7/2 ≤ a := by unfold a;linarith
  have haS : S ≤ a + 1/2 := by unfold a S;linarith
  have hSa : a ≤ S + 1/2 := by unfold a S;linarith
  have hd := abs_sub_sq_le hS (by linarith : 0 ≤ S + a) (by linarith) hSa
  have hu : t / (2*π) ≤ 2*a^2 := by rw [← hS];nlinarith
  have hl : 2/π * a^2 ≤ t/(2*π) := by
    rw [← hS,div_mul_eq_mul_div,div_le_iff₀ Real.pi_pos]
    nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) (sq_nonneg S)]
  have hw : 2*Real.sqrt 2*6 ≤ a := by linarith [sqrt_two_le]
  have hpt (w : ℝ) (h : w ∈ (Set.Icc (-6:ℝ) 6)ᶜ) :
      Real.sqrt 2 * ‖kernel t ν w‖ ≤ 19/10*Real.exp (-(3:ℝ)*w^2) := by
    have h₁ : 6 ≤ |w| := by
      simp only [Set.mem_compl_iff,Set.mem_Icc,← abs_le,not_le] at h
      exact h.le
    refine (sqrt_two_mul_norm_modelIntegrand_mul_exp_saddleDiscrepancy_le ht hi
      (by linarith) (by linarith : 1 ≤ |w|)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    change Zeta.RiemannSiegel.phase t a w - π*|w| ≤ _
    by_cases hwa : -(a/2) ≤ w
    · have h₂ := phase_sub_pi_mul_abs_le ht.le ha hd hu (by norm_num) hw h₁ hwa
      linarith [sq_nonneg w]
    · have h₂ := phase_le_of_le_neg_half (by linarith : 0 < a) hl (le_of_not_ge hwa)
      linarith [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) (sq_nonneg w),
        mul_nonneg Real.pi_pos.le (abs_nonneg w)]
  have hG : Integrable (kernel t ν) := integrable_modelIntegrand_mul_exp_saddleDiscrepancy ht ν
  have hM : Integrable fun w : ℝ => 19/10 * Real.exp (-(3:ℝ)*w^2) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 3)).const_mul _
  rw [norm_mul,norm_one_add_I]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (Real.sqrt_nonneg _)).trans ?_
  rw [← integral_const_mul]
  refine (setIntegral_mono_on (hG.norm.const_mul _).integrableOn hM.integrableOn
    measurableSet_Icc.compl hpt).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (integral_compl_Icc_exp_neg_mul_sq_le
    (by norm_num : (0:ℝ) < 3) (by norm_num : (0:ℝ) < 6)) (by norm_num : (0:ℝ) ≤ 19/10)).trans ?_
  linarith [decay]

theorem inner {t : ℝ} (ht : 0 < t) (hmax : t ≤ 40000000000)
    (hs : 8192 ≤ Real.sqrt (t/(2*π))) {ν : ℕ} (lo : (ν:ℝ) ≤ Real.sqrt (t/(2*π)))
    (hi : Real.sqrt (t/(2*π)) ≤ ν+1) :
    ‖(1+I) * ∫ w in Set.Icc (-6:ℝ) 6, kernel t ν w - approx t ν w‖ ≤ 1/10^42 := by
  have hg (w : ℝ) (hw : w ∈ Set.Icc (-6:ℝ) 6) :
      ‖kernel t ν w - approx t ν w‖ ≤ 3*(1/10^44) := by
    have h := norm_modelIntegrand_le_exp_neg_mul_sq
      (show |1/2 - (Real.sqrt (t/(2*π)) - ν)| ≤ 1/2 by rw [abs_le];constructor <;> linarith) w
    have h₁ : Real.exp (π/4) ≤ 3 :=
      (Real.exp_le_exp.mpr (by linarith [Real.pi_lt_four] : π/4 ≤ 1)).trans
        (by linarith [Real.exp_one_lt_d9])
    have h₂ (x : ℝ) : Real.exp (-(4*π)*x^2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos])
        (sq_nonneg _))
    have h₃ : ‖shape t ν w‖ ≤ 3 := by
      refine h.trans ((div_le_iff₀ (by positivity)).mpr ?_)
      refine (mul_le_mul h₁ (h₂ _) (Real.exp_nonneg _) (by norm_num)).trans ?_
      have : (1:ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
      linarith
    rw [kernel,approx,← mul_sub,norm_mul]
    exact mul_le_mul h₃ (inner_error ht hmax hs lo hi (abs_le.mpr hw))
      (norm_nonneg _) (by norm_num)
  have h := norm_setIntegral_le_of_norm_le_const (μ:=volume) (by simp) hg
  rw [norm_mul,norm_one_add_I]
  apply (mul_le_mul sqrt_two_le h (norm_nonneg _) (by norm_num)).trans
  norm_num [Real.volume_real_Icc_of_le]

private theorem continuous_log (n : ℕ) : Continuous (Complex.logTaylor n) := by
  induction n with
  | zero => rw [Complex.logTaylor_zero];exact continuous_const
  | succ n ih =>
    rw [Complex.logTaylor_succ]
    apply Continuous.add ih
    fun_prop

theorem continuous_approx (t : ℝ) (ν : ℕ) : Continuous (approx t ν) := by
  apply Continuous.mul
  · exact continuous_modelIntegrand _ (by norm_num : (1/2:ℝ) = (0:ℤ)+1/2)
  · have hu : Continuous (displacement t ν) := by
      unfold displacement line
      fun_prop
    have he : Continuous (fun w => exponent t (displacement t ν w)) := by
      have l := (continuous_log 20).comp hu
      have j := (continuous_log 3).comp hu
      unfold exponent
      exact ((continuous_const.mul l).sub (continuous_const.mul (l.sub j)))
    unfold polynomial
    apply continuous_finsetSum
    intro k _
    exact (he.pow k).div_const _

theorem contour {t : ℝ} (ht : 0 < t) (hmax : t ≤ 40000000000)
    (hs : 8192 ≤ Real.sqrt (t/(2*π))) {ν : ℕ} (lo : (ν:ℝ) ≤ Real.sqrt (t/(2*π)))
    (hi : Real.sqrt (t/(2*π)) ≤ ν+1) :
    ‖contourIntegral (1/2+t*I) ((ν:ℝ)+1/2) - integralTerm t ν‖ ≤ 1/10^41 := by
  have hi₁ := inner ht hmax hs lo hi
  have hi₂ := tail ht hs lo hi
  have hg : Integrable (kernel t ν) := integrable_modelIntegrand_mul_exp_saddleDiscrepancy ht ν
  have hu : IntegrableOn (approx t ν) (Set.Icc (-6:ℝ) 6) :=
    (continuous_approx t ν).continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_sub hg.integrableOn hu] at hi₁
  have hT : 1 ≤ t/(2*π) := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8192) hs 2
    rw [Real.sq_sqrt (by positivity)] at h
    linarith
  have hF : ‖saddleFactor t ν‖ ≤ 1 := by
    rw [norm_saddleFactor ht]
    exact Real.rpow_le_one_of_one_le_of_nonpos hT (by norm_num)
  rw [contourIntegral_eq_modelIntegrand_mul ht ν,integralTerm,← mul_sub,norm_mul]
  refine (mul_le_mul_of_nonneg_right hF (norm_nonneg _)).trans ?_
  rw [one_mul]
  change ‖(1+I) * (∫ w, kernel t ν w) - _‖ ≤ _
  rw [← integral_add_compl (measurableSet_Icc (a:=(-6:ℝ)) (b:=6)) hg,mul_add,
    add_sub_right_comm,← mul_sub]
  exact (norm_add_le _ _).trans ((add_le_add hi₁ hi₂).trans (by norm_num))

#print axioms contour
end
end Zeta.RiemannSiegel.HighOrder
