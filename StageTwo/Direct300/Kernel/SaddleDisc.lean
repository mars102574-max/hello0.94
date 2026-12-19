module
public import Direct300.Kernel.Rule

@[expose] public section
open Complex MeasureTheory
open scoped Real
namespace Zeta.RiemannSiegel.HighOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def slant (z : ℂ) := (1/2:ℂ) + z*(1+I)
def shift (t : ℝ) (ν : ℕ) (z : ℂ) := slant z - ((Real.sqrt (t/(2*π))-ν:ℝ):ℂ)
def extension (t : ℝ) (ν : ℕ) (z : ℂ) :=
  modelFun ((Real.sqrt (t/(2*π))-ν:ℝ):ℂ) (slant z) *
    polynomial (exponent t (shift t ν z/(Real.sqrt (t/(2*π)):ℂ)))

theorem at_real (t : ℝ) (ν : ℕ) (x : ℝ) : extension t ν x = approx t ν x := by
  have h : slant x = line (1/2) x := by unfold slant line;push_cast;ring
  have h' : shift t ν x = line (ν+1/2) x - (Real.sqrt (t/(2*π)):ℂ) := by
    unfold shift slant line
    push_cast
    ring
  rw [extension,h,h']
  rfl

private theorem re_im (z : ℂ) : (slant z).re - (slant z).im = 1/2 - 2*z.im := by
  simp [slant,Complex.mul_re,Complex.mul_im]
  ring

theorem away {z : ℂ} (hz : |z.im| ≤ 1/32) : 1/4 ≤ ‖sin (π * slant z)‖ := by
  rcases le_or_gt (1/8:ℝ) |(slant z).im| with h|h
  · have s := Complex.sinh_abs_im_le_norm_sin ((π:ℂ)*slant z)
    rw [Complex.im_ofReal_mul,abs_mul,abs_of_pos Real.pi_pos] at s
    have e := (Real.self_le_sinh_iff.mpr (by positivity : 0 ≤ π * |(slant z).im|)).trans s
    exact (show 1/4 ≤ π * |(slant z).im| by nlinarith [Real.pi_gt_three]).trans e
  · have hx : |(slant z).re - 1/2| ≤ 1/4 := by
      rw [abs_le];obtain ⟨h₁,h₂⟩ := abs_le.mp hz;obtain ⟨h₃,h₄⟩ := abs_lt.mp h
      constructor <;> linarith [re_im z]
    have hx' : |π*(slant z).re - π/2| ≤ 1 := by
      rw [show π*(slant z).re - π/2 = π*((slant z).re-1/2) by ring,abs_mul,abs_of_pos Real.pi_pos]
      exact (mul_le_mul_of_nonneg_left hx Real.pi_pos.le).trans (by linarith [Real.pi_lt_four])
    have hs : Real.sin (π*(slant z).re) ≥ 1/2 := by
      rw [← Real.cos_sub_pi_div_two]
      have hq := sq_le_sq' (abs_le.mp hx').1 (abs_le.mp hx').2
      linarith [Real.one_sub_sq_div_two_le_cos (x:=π*(slant z).re - π/2)]
    have he := Complex.norm_sin_sq ((π:ℂ)*slant z)
    rw [Complex.re_ofReal_mul] at he
    nlinarith [sq_nonneg (Real.sinh ((π:ℂ)*slant z).im),norm_nonneg (sin (π*slant z))]

private theorem shape_bound {p : ℝ} (hp : |1/2-p| ≤ 1/2) {z : ℂ} (hz : |z.im| ≤ 1/32) :
    ‖modelFun p (slant z)‖ ≤ 162 := by
  apply (norm_modelFun_le _ (by norm_num) (away hz)).trans
  set y := slant z - (p:ℂ)
  have hy : |y.re-y.im| ≤ 1 := by
    rw [abs_le]
    obtain ⟨a,b⟩ := abs_le.mp hp
    obtain ⟨c,d⟩ := abs_le.mp hz
    simp only [y,sub_re,ofReal_re,sub_im,ofReal_im]
    constructor <;> linarith [re_im z]
  have hq : -4*y.re*y.im ≤ 1 := by
    nlinarith [sq_le_sq' (abs_le.mp hy).1 (abs_le.mp hy).2,sq_nonneg (y.re+y.im)]
  have e : (2*π*I*y^2).re ≤ 4 := by
    have h := mul_le_mul_of_nonneg_left hq Real.pi_pos.le
    simp [sq,Complex.mul_re,Complex.mul_im]
    linarith [Real.pi_lt_four]
  rw [norm_exp]
  have he : Real.exp 4 ≤ 81 := by
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le
      (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9]) 4
    rw [Real.exp_one_pow] at h
    norm_num at h
    exact h
  rw [div_le_iff₀ (by norm_num)]
  exact ((Real.exp_le_exp.mpr e).trans he).trans (by norm_num)

private theorem smooth_log (n : ℕ) : Differentiable ℂ (Complex.logTaylor n) := by
  induction n with
  | zero => rw [Complex.logTaylor_zero];exact differentiable_const _
  | succ n ih =>
    rw [Complex.logTaylor_succ]
    apply Differentiable.add ih
    fun_prop

theorem smooth (t : ℝ) (ν : ℕ) {c : ℝ} :
    DifferentiableOn ℂ (extension t ν) (Metric.closedBall (c:ℂ) (1/32)) := by
  intro z hz
  have hy : |z.im| ≤ 1/32 := by
    rw [Metric.mem_closedBall,dist_eq_norm] at hz
    simpa using (Complex.abs_im_le_norm _).trans hz
  have hne : sin ((π:ℂ)*slant z) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (away hy))
  apply DifferentiableAt.differentiableWithinAt
  unfold extension
  apply DifferentiableAt.mul
  · simp only [modelFun_eq_div_two_mul_I_mul_sin]
    apply DifferentiableAt.div
    · unfold slant;fun_prop
    · unfold slant;fun_prop
    · exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hne
  · have hu : Differentiable ℂ (fun y => shift t ν y/(Real.sqrt (t/(2*π)):ℂ)) := by
      unfold shift slant
      fun_prop
    have he : Differentiable ℂ (fun y => exponent t (shift t ν y/(Real.sqrt (t/(2*π)):ℂ))) := by
      have l := (smooth_log 20).comp hu
      have j := (smooth_log 3).comp hu
      unfold exponent
      exact (((differentiable_const _).mul l).sub ((differentiable_const _).mul (l.sub j)))
    unfold polynomial
    apply DifferentiableAt.fun_sum
    intro k _
    exact ((he z).pow k).div_const _

theorem bounded {t : ℝ} (ht : 0 < t) (hmax : t ≤ 40000000000)
    (hs : 8192 ≤ Real.sqrt (t/(2*π))) {ν : ℕ} (lo : (ν:ℝ) ≤ Real.sqrt (t/(2*π)))
    (hi : Real.sqrt (t/(2*π)) ≤ ν+1)
    {c : ℝ} (hc : |c| ≤ 6) {z : ℂ} (hz : z ∈ Metric.closedBall (c:ℂ) (1/32)) :
    ‖extension t ν z‖ ≤ 1000 := by
  rw [Metric.mem_closedBall,dist_eq_norm] at hz
  have hy : |z.im| ≤ 1/32 := by simpa using (Complex.abs_im_le_norm _).trans hz
  let S := Real.sqrt (t/(2*π))
  let u := shift t ν z/(S:ℂ)
  let x := (S:ℂ)*(1+u)
  have sp : 0 < S := by unfold S; linarith
  have hκ : |1/2-(S-ν)| ≤ 1/2 := by unfold S; rw [abs_le];constructor <;> linarith
  have h₁ : ‖shift t ν z‖ ≤ 10 := by
    rw [show shift t ν z = (((1/2-(S-ν)):ℝ):ℂ) + z*(1+I) by unfold shift slant S;push_cast;ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_one_add_I,norm_real,Real.norm_eq_abs]
    have hz' : ‖z‖ ≤ 6+1/32 := by
      have k := norm_sub_norm_le z (c:ℂ)
      rw [norm_real,Real.norm_eq_abs] at k
      linarith
    have hs' : Real.sqrt 2 ≤ 3/2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    exact (add_le_add hκ (mul_le_mul hz' hs' (Real.sqrt_nonneg _) (by norm_num))).trans (by norm_num)
  have hn : (S:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr sp.ne'
  have hS : 8192 ≤ S := hs
  have hx : ‖x - (S:ℂ)‖ ≤ 10 := by
    rw [show x - (S:ℂ) = shift t ν z by unfold x u;field_simp;ring]
    exact h₁
  have hu : ‖u‖ ≤ 1/800 := by
    rw [show u = shift t ν z/(S:ℂ) from rfl,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos sp,
      div_le_iff₀ sp]
    linarith
  have hd : ‖saddleDiscrepancy t x‖ ≤ 2/3 := by
    refine (norm_saddleDiscrepancy_le ht (hx.trans (by linarith))).trans ?_
    rw [div_le_iff₀ sp]
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hx 3
    have hmul := mul_le_mul (show 4*π/3 ≤ 16/3 by linarith [Real.pi_lt_four])
      hpow (by positivity) (by norm_num)
    linarith
  have err : ‖saddleDiscrepancy t x - exponent t u‖ ≤ 1/10^46 := exponent_error ht hmax hu
  have hE : ‖exp (saddleDiscrepancy t x)‖ ≤ 3 := by
    refine (Complex.norm_exp_le_exp_norm _).trans ((Real.exp_le_exp.mpr (hd.trans
      (by norm_num : (2:ℝ)/3 ≤ 1))).trans ?_)
    linarith [Real.exp_one_lt_d9]
  have hP : ‖polynomial (exponent t u)‖ ≤ 4 := by
    have h := norm_sub_norm_le (polynomial (exponent t u)) (exp (saddleDiscrepancy t x))
    rw [norm_sub_rev] at h
    linarith [polynomial_error hd err]
  rw [extension,norm_mul]
  exact (mul_le_mul (shape_bound hκ hy) hP (norm_nonneg _) (by norm_num)).trans (by norm_num)

#print axioms bounded
end
end Zeta.RiemannSiegel.HighOrder
