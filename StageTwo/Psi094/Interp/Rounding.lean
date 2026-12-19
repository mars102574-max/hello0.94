import Psi094.Interp.Coeff

/-! Integer dot products with a common bias. Normalized weights guarantee
that subtracting the bias before or after interpolation gives the same value. -/
namespace Psi094.Interp
open Finset Buthe.StageTwo.Opt.OSBridge Buthe.StageTwo.Opt.OSKernel
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

theorem dot_sum (v : ℕ → ℤ) (f : ℕ → ℕ) :
    ∑ j ∈ range 16, coeff v j * (f j : ℝ) = (dot v f:ℝ) / D := by
  rw [dot,intSum_cast, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff,Int.cast_mul]
  change (v j:ℝ) / D * (f j:ℝ) = (v j:ℝ) * (((f j:ℤ)):ℝ) / D
  rw [Int.cast_natCast]
  ring

theorem checkRounding_sound {v : ℕ → ℤ} {f : ℕ → ℕ} {q : ℕ}
    (hs : ∑ j ∈ range 16, coeff v j = 1)
    (h : checkRounding (dot v f) q = true) :
    |n48Val q - ∑ j ∈ range 16, coeff v j * n48Val (f j)| ≤ 1 / Q48R := by
  have hd := D_pos
  have hQ := Q48R_pos
  rw [checkRounding,Nat.ble_eq] at h
  have hr : |(q:ℝ)*D - (dot v f:ℝ)| ≤ D := by
    have ha : ((Int.ofNat q * Int.ofNat D - dot v f).natAbs:ℝ) ≤ D := by exact_mod_cast h
    simpa using ha
  have h1 : |(q:ℝ) - (dot v f:ℝ) / D| ≤ 1 := by
    rw [← mul_div_cancel_right₀ (q:ℝ) hd.ne', ← sub_div, abs_div,abs_of_pos hd]
    exact (div_le_iff₀ hd).mpr (by rwa [one_mul])
  simp only [n48Val,← mul_div_assoc,mul_sub,← Finset.sum_div,Finset.sum_sub_distrib,
    dot_sum,← Finset.sum_mul,hs,one_mul,← sub_div,sub_sub_sub_cancel_right,abs_div,
    abs_of_pos hQ]
  exact div_le_div_of_nonneg_right h1 hQ.le

def samples (s : List CN48) (j : ℕ) := cn48Val (sample s j)

theorem accepts_sound {o : ℕ} {p : ℤ} {v : ℕ → ℤ} {s : List CN48} {z : CN48}
    (h : accepts o p v s z = true) :
    s.length = 16 ∧ Verified o p v ∧
    ‖cn48Val z - weighted 15 (coeff v) (samples s)‖ ≤ 2 / Q48R := by
  simp only [accepts,Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨⟨⟨hlen,hv⟩,hr⟩,hi⟩ := h
  have hw := verifyWeights_sound hv
  have hs := hw.weights.normalized
  refine ⟨hlen,hw,?_⟩
  have hr' := checkRounding_sound hs hr
  have hi' := checkRounding_sound hs hi
  have h0 : (0:ℝ) ≤ 1 / Q48R := div_nonneg zero_le_one Q48R_pos.le
  refine le_trans (complex_norm_le_sqrt2_of_coords h0 ?_ ?_) ?_
  · simp only [Complex.sub_re,cn48Val_re,weighted,Complex.re_sum,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,samples]
    exact hr'
  · simp only [Complex.sub_im,cn48Val_im,weighted,Complex.im_sum,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,samples]
    exact hi'
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le

#print axioms accepts_sound
end
end Psi094.Interp
