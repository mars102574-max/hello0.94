module
public import Zeta.RiemannSiegel.FirstOrder
import all Zeta.RiemannSiegel.Saddle

@[expose] public section
open Complex MeasureTheory
open scoped Real
namespace Zeta.RiemannSiegel.HighOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 32768

def displacement (t : ℝ) (ν : ℕ) (w : ℝ) :=
  (line ((ν:ℝ)+1/2) w - (Real.sqrt (t/(2*π)):ℂ)) / (Real.sqrt (t/(2*π)):ℂ)

def exponent (t : ℝ) (u : ℂ) : ℂ :=
  let L := Complex.logTaylor 20 u;
  -(1/2)*L - 2*π*I*((t/(2*π):ℝ):ℂ)*(L-Complex.logTaylor 3 u)

def polynomial (z : ℂ) := ∑ k ∈ Finset.range 40, z^k/(k.factorial:ℂ)

theorem close_line {t : ℝ} {ν : ℕ} {w : ℝ}
    (lo : (ν:ℝ) ≤ Real.sqrt (t/(2*π))) (hi : Real.sqrt (t/(2*π)) ≤ ν+1)
    (hw : |w| ≤ 6) :
    ‖line ((ν:ℝ)+1/2) w - (Real.sqrt (t/(2*π)):ℂ)‖ ≤ 10 := by
  set S := Real.sqrt (t/(2*π))
  rw [show line ((ν:ℝ)+1/2) w - (S:ℂ) =
    (((ν:ℝ)+1/2-S:ℝ):ℂ) + w*(1+I) by unfold line;push_cast;ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_one_add_I,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  have h₀ : |(ν:ℝ)+1/2-S| ≤ 1/2 := by rw [abs_le];constructor <;> linarith
  have h₁ : Real.sqrt 2 ≤ 3/2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  exact (add_le_add h₀ (mul_le_mul hw h₁ (Real.sqrt_nonneg _) (by norm_num))).trans (by norm_num)

theorem exponent_error {t : ℝ} (ht : 0 < t) (hmax : t ≤ 40000000000)
    {u : ℂ} (hu : ‖u‖ ≤ 1/800) :
    ‖saddleDiscrepancy t ((Real.sqrt (t/(2*π)):ℂ)*(1+u))-exponent t u‖ ≤ 1/10^46 := by
  have hu' : ‖u‖ ≤ 1/2 := hu.trans (by norm_num)
  have hl : ‖Complex.log (1+u)-Complex.logTaylor 20 u‖ ≤ 1/10^57 := by
    refine (norm_log_sub_logTaylor_le_of_norm_le_half hu' 19).trans ?_
    have h := pow_le_pow_left₀ (norm_nonneg _) hu 20
    norm_num at h ⊢
    linarith
  have ht' : 2*(π:ℂ)*I*((t/(2*π):ℝ):ℂ) = I*t := by push_cast;field_simp
  rw [saddleDiscrepancy_eq_log_sub_logTaylor ht hu',exponent]
  rw [ht',show -(1/2)*Complex.log (1+u)-I*(t:ℂ)*(Complex.log (1+u)-Complex.logTaylor 3 u)
      - (-(1/2)*Complex.logTaylor 20 u-I*(t:ℂ)*(Complex.logTaylor 20 u-Complex.logTaylor 3 u))
      = (-(1/2)-I*(t:ℂ))*(Complex.log (1+u)-Complex.logTaylor 20 u) by ring,norm_mul]
  have ha : ‖-(1/2:ℂ)-I*(t:ℂ)‖ ≤ 1/2+t := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg,norm_div,norm_one,Complex.norm_ofNat,norm_mul,norm_I,norm_real,
      Real.norm_eq_abs,abs_of_pos ht,one_mul]
  refine (mul_le_mul ha hl (norm_nonneg _) (by positivity)).trans ?_
  linarith

theorem polynomial_error {z v : ℂ} (hz : ‖z‖ ≤ 2/3) (he : ‖z-v‖ ≤ 1/10^46) :
    ‖Complex.exp z - polynomial v‖ ≤ 1/10^44 := by
  have hv : ‖v‖ ≤ 1 := by
    have k := norm_sub_norm_le v z
    rw [norm_sub_rev] at k
    linarith
  have h₁ : ‖Complex.exp z - Complex.exp v‖ ≤ 6*(1/10^46) := by
    rw [show Complex.exp z - Complex.exp v = Complex.exp v*(Complex.exp (z-v)-1) by
      rw [mul_sub,← Complex.exp_add,mul_one,add_sub_cancel],norm_mul]
    have h := (Complex.norm_exp_le_exp_norm v).trans (Real.exp_le_exp.mpr hv)
    have w := Complex.norm_exp_sub_one_le (he.trans (by norm_num))
    refine (mul_le_mul (h.trans (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3))
      (w.trans (mul_le_mul_of_nonneg_left he (by norm_num))) (norm_nonneg _) (by norm_num)).trans ?_
    norm_num
  have h₂ : ‖Complex.exp v - polynomial v‖ ≤ 1/10^46 := by
    apply (Complex.exp_bound hv (by decide : 0 < 40)).trans
    apply (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hv : ‖v‖^40 ≤ 1) (by positivity)).trans
    norm_num [Nat.factorial]
  have hh := norm_add_le (Complex.exp z - Complex.exp v) (Complex.exp v - polynomial v)
  rw [sub_add_sub_cancel] at hh
  linarith

theorem inner_error {t : ℝ} (ht : 0 < t) (hmax : t ≤ 40000000000)
    (hs : 8192 ≤ Real.sqrt (t/(2*π))) {ν : ℕ} (lo : (ν:ℝ) ≤ Real.sqrt (t/(2*π)))
    (hi : Real.sqrt (t/(2*π)) ≤ ν+1) {w : ℝ} (hw : |w| ≤ 6) :
    ‖Complex.exp (saddleDiscrepancy t (line ((ν:ℝ)+1/2) w)) -
      polynomial (exponent t (displacement t ν w))‖ ≤ 1/10^44 := by
  have h := close_line lo hi hw
  have sp : 0 < Real.sqrt (t/(2*π)) := by linarith
  have hu : ‖displacement t ν w‖ ≤ 1/800 := by
    rw [displacement,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos sp,div_le_iff₀ sp]
    linarith
  apply polynomial_error
  · refine (norm_saddleDiscrepancy_le ht (h.trans (by linarith))).trans ?_
    rw [div_le_iff₀ sp]
    have hpow := pow_le_pow_left₀ (norm_nonneg _) h 3
    have hmul := mul_le_mul (show 4*π/3 ≤ 16/3 by linarith [Real.pi_lt_four])
      hpow (by positivity) (by norm_num)
    linarith
  · have e := exponent_error ht hmax hu
    have hn : (Real.sqrt (t/(2*π)):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr sp.ne'
    rw [show (Real.sqrt (t/(2*π)):ℂ)*(1+displacement t ν w) = line ((ν:ℝ)+1/2) w by
      unfold displacement;field_simp;ring] at e
    exact e

#print axioms inner_error
end
end Zeta.RiemannSiegel.HighOrder
