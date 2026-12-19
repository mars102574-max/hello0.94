import Psi094.Rotate.Kernel
import Opt.OSFFTBridgeTrig
import Opt.OSFFTBridgeCore

/-! A comparison using only unsigned integers covers the raw-to-rotated
error. There is no division for either coordinate inside the evaluator. -/
namespace Psi094.Rotate
open Complex Buthe.StageTwo.Opt.OSBridge Buthe.StageTwo.Opt.OSKernel
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 910000
set_option maxRecDepth 12288

lemma gap_real (a b : ℕ) : (gap a b:ℝ) = |(a:ℝ) - b| := by
  rw [gap,nat_add_eq,nat_sub_eq,nat_sub_eq]
  rcases le_total a b with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,
      abs_of_nonpos (by exact sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,
      abs_of_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast h))]

lemma size (r : CN48) : ‖cn48Val r‖ ≤ (magnitude r:ℝ)/Q48R := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
  rw [magnitude,nat_add_eq,Nat.cast_add,gap_real,gap_real,cn48Val_re,cn48Val_im,
    n48Val,n48Val,abs_div,abs_div,abs_of_pos Q48R_pos,add_div]

lemma re_err (c r s : CN48) :
    |(cn48Val s - cn48Val c * cn48Val r).re| = (reErr c r s:ℝ)/Q48R^2 := by
  simp only [Complex.sub_re,Complex.mul_re,cn48Val_re,cn48Val_im,reErr,gap_real,
    plus,minus,nat_add_eq,nat_mul_eq,Nat.cast_add,Nat.cast_mul,n48Val]
  rw [← abs_of_nonneg (sq_nonneg Q48R),← abs_div]
  congr 1
  unfold B48R
  ring

lemma im_err (c r s : CN48) :
    |(cn48Val s - cn48Val c * cn48Val r).im| = (imErr c r s:ℝ)/Q48R^2 := by
  simp only [Complex.sub_im,Complex.mul_im,cn48Val_re,cn48Val_im,imErr,gap_real,
    plus,minus,nat_add_eq,nat_mul_eq,Nat.cast_add,Nat.cast_mul,n48Val]
  rw [← abs_of_nonneg (sq_nonneg Q48R),← abs_div]
  congr 1
  unfold B48R
  ring

theorem covered {c r s : CN48} {cost cap : ℕ} {φ : ℝ} (h : fits c r s cost cap = true)
    (hc : ‖cn48Val c - expI φ‖ ≤ 450 / Q48R) :
    ‖cn48Val s - expI φ * cn48Val r‖ + (cost:ℝ)/Q48R ≤ (cap:ℝ)/Q48R := by
  have hh := Nat.le_of_ble_eq_true h
  simp only [nat_mul_eq,nat_add_eq] at hh
  have hh' : (reErr c r s:ℝ) + imErr c r s +
      (450*(magnitude r:ℝ) + (cost:ℝ)*Q48R) ≤ (cap:ℝ)*Q48R := by exact_mod_cast hh
  have h0 := Complex.norm_le_abs_re_add_abs_im (cn48Val s - cn48Val c * cn48Val r)
  rw [re_err,im_err] at h0
  have h1 := norm_sub_le_norm_sub_add_norm_sub (cn48Val s) (cn48Val c * cn48Val r)
    (expI φ * cn48Val r)
  rw [← sub_mul,norm_mul] at h1
  have h2 := mul_le_mul hc (size r) (norm_nonneg _) (div_nonneg (by norm_num) Q48R_pos.le)
  have h3 := div_le_div_of_nonneg_right hh' (sq_nonneg Q48R)
  have hq (a : ℝ) : a*Q48R/Q48R^2 = a/Q48R := by
    rw [sq,mul_div_mul_right _ _ Q48R_pos.ne']
  rw [add_div,add_div,add_div,hq,hq] at h3
  linarith only [h0,h1,h2,h3,show 450/Q48R*((magnitude r:ℝ)/Q48R) =
    450*(magnitude r:ℝ)/Q48R^2 by ring]

theorem rotation {φ : ℝ} {w : ℕ} (hw : w ≤ 2^140)
    (he : |(w:ℝ)/Q96R - φ| ≤ 2/Q48R) :
    ‖cn48Val (cosSinPos48 w) - expI φ‖ ≤ 450/Q48R := by
  have ht := cosSinPos48_spec hw
  have ha := Complex.norm_le_abs_re_add_abs_im (cn48Val (cosSinPos48 w) - expI ((w:ℝ)/Q96R))
  rw [Complex.sub_re,Complex.sub_im,cn48Val_re,cn48Val_im,expI_re,expI_im] at ha
  refine (norm_sub_le_norm_sub_add_norm_sub _ (expI ((w:ℝ)/Q96R)) _).trans ?_
  have hb := (norm_expI_sub_expI_le _ _).trans he
  linarith only [ha,ht.1,ht.2,hb]

#print axioms covered
#print axioms rotation
end
end Psi094.Rotate
