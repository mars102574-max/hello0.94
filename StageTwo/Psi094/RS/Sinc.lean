import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! The regularized quotient used below is built out of derivatives of
sinc. Their integral formula avoids all division at a removable zero. -/
namespace Psi094.RS
open Real MeasureTheory Set Filter
open scoped Interval Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def kernel (n : ℕ) (x t : ℝ) := t^n * cos (t*x + n*(π/2))
def S (n : ℕ) (x : ℝ) := ∫ t in (0:ℝ)..1, kernel n x t

theorem ker_le (n : ℕ) (x : ℝ) {t : ℝ} (ht : t ∈ Ι (0:ℝ) 1) :
    ‖kernel n x t‖ ≤ 1 := by
  rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
  rw [Real.norm_eq_abs,kernel,abs_mul,abs_pow,abs_of_pos ht.1]
  exact (mul_le_mul_of_nonneg_right (pow_le_one₀ ht.1.le ht.2) (abs_nonneg _)).trans
    ((one_mul _).le.trans (abs_cos_le_one _))

theorem ker_diff (n : ℕ) (t x : ℝ) :
    HasDerivAt (fun y => kernel n y t) (kernel (n+1) x t) x := by
  have h := ((((hasDerivAt_id' x).const_mul t).add_const ((n:ℝ)*(π/2))).cos).const_mul (t^n)
  unfold kernel
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc,Real.cos_add_pi_div_two,pow_succ]
  convert h using 1
  ring

theorem S_diff (n : ℕ) (x : ℝ) : HasDerivAt (S n) (S (n+1) x) x := by
  have hc (j : ℕ) (y : ℝ) : Continuous (kernel j y) := by unfold kernel;fun_prop
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=kernel n) (F':=kernel (n+1)) (bound:=fun _ => (1:ℝ))
    (a:=0) (b:=1) (μ:=volume) (univ_mem : Set.univ ∈ 𝓝 x)
    (Eventually.of_forall fun y => (hc n y).aestronglyMeasurable)
    ((hc n x).intervalIntegrable _ _) (hc (n+1) x).aestronglyMeasurable
    (Eventually.of_forall fun _ ht y _ => ker_le _ y ht) intervalIntegrable_const
    (Eventually.of_forall fun t _ y _ => ker_diff n t y)).2

theorem S_abs (n : ℕ) (x : ℝ) : |S n x| ≤ 1 := by
  simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one,S] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=kernel n x) (a:=(0:ℝ)) (b:=1) (C:=1) fun _ ht => ker_le n x ht)

theorem S_zero (n : ℕ) : S n 0 = cos (n*(π/2)) / (n+1) := by
  simp only [S,kernel,mul_zero,zero_add,intervalIntegral.integral_mul_const,integral_pow,
    one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]
  ring

theorem S_mul (x : ℝ) : x*S 0 x = sin x := by
  have h := intervalIntegral.smul_integral_comp_mul_right (a:=(0:ℝ)) (b:=1) (f:=cos) x
  rw [smul_eq_mul,zero_mul,one_mul,integral_cos,sin_zero,sub_zero] at h
  simpa only [S,kernel,pow_zero,one_mul,Nat.cast_zero,zero_mul,add_zero] using h

theorem S_pos {x : ℝ} (hl : 0 < x) (hu : x ≤ π/2) : 3/5 ≤ S 0 x := by
  have h : (3:ℝ)/5 ≤ 2/π := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_d20])
  apply le_of_mul_le_mul_left _ hl
  rw [S_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_right h hl.le).trans (Real.mul_le_sin hl.le hu)

theorem S_low {x : ℝ} (h : |x| ≤ π/2) : 3/5 ≤ S 0 x := by
  rcases lt_trichotomy x 0 with hl|rfl|hl
  · have e : S 0 (-x) = S 0 x := by
      apply mul_left_cancel₀ (neg_ne_zero.mpr hl.ne)
      rw [S_mul,neg_mul,S_mul,Real.sin_neg]
    rw [← e]
    exact S_pos (neg_pos.mpr hl) (by simpa only [abs_of_neg hl] using h)
  · norm_num [S_zero]
  · exact S_pos hl ((le_abs_self x).trans h)

#print axioms S_diff
#print axioms S_low
end
end Psi094.RS
