import Psi094.Weight.Remainder
import Psi094.Weight.Lipschitz
import Psi094.Weight.Quant

/-! Move the smooth factor off the critical line to the real interval
[0,1], with an explicit uniform bound including both endpoints. -/
namespace Psi094.Weight
open Complex
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

def frozenJ (y : ℝ) : ℂ :=
  2*(y:ℂ)/(1+y) + 2*y*(1-(y:ℂ))*fixed (u y)

lemma y_norm {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    ‖(y:ℂ)‖ ≤ 1 ∧ ‖1-(y:ℂ)‖ ≤ 1 ∧ ‖u y‖ ≤ 3/4 := by
  have he : u y = ((y^2 - 1/4:ℝ):ℂ) := by simp [u]
  rw [he,← ofReal_one,← ofReal_sub]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy,
    abs_of_nonneg (sub_nonneg.mpr hy1)]
  exact ⟨hy1,by linarith,abs_le.mpr ⟨by nlinarith,by nlinarith⟩⟩

lemma coord_props {H : ℝ} (hH : 0 < H) (γ : ℝ) :
    (coord H γ).re = γ/H ∧ ‖coord H γ - ((γ/H:ℝ):ℂ)‖ = 1/(2*H) := by
  rw [coord,← ofReal_div,← ofReal_ofNat (n:=2),← ofReal_mul]
  constructor
  · rw [show I / ((2*H:ℝ):ℂ) = (((2*H)⁻¹:ℝ):ℂ)*I by simp [div_eq_mul_inv,mul_comm]]
    simp
  · rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_div,norm_I,
      norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]

lemma disk {w : ℂ} {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hd : ‖w-(y:ℂ)‖ ≤ 1/400) :
    ‖w‖ ≤ 2 ∧ ‖u w - u y‖ ≤ 3*‖w-(y:ℂ)‖ ∧ ‖u w‖ ≤ 4/5 := by
  obtain ⟨hy0,_,hy2⟩ := y_norm hy hy1
  have hw : ‖w‖ ≤ 2 := by linarith [norm_sub_norm_le w (y:ℂ)]
  have hz : ‖u w - u y‖ ≤ 3*‖w-(y:ℂ)‖ := by
    rw [u,u,sub_sub_sub_cancel_right,sq_sub_sq,norm_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [norm_add_le w (y:ℂ)]) (norm_nonneg _)
  exact ⟨hw,hz,by linarith [norm_sub_norm_le (u w) (u y)]⟩

lemma denom_one {w : ℂ} (hw : 0 ≤ w.re) : 1 ≤ ‖1+w‖ :=
  le_trans (by simp [hw]) (Complex.re_le_norm (1+w))

lemma rational_dist {w t : ℂ} (hw : 0 ≤ w.re) (ht : 0 ≤ t.re) :
    ‖2*w/(1+w) - 2*t/(1+t)‖ ≤ 2*‖w-t‖ := by
  have a := denom_one hw
  have b := denom_one ht
  have ha : 1+w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one a)
  have hb : 1+t ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one b)
  rw [div_sub_div _ _ ha hb,show 2*w*(1+t)-(1+w)*(2*t) = 2*(w-t) by ring,
    norm_div,norm_mul,norm_mul,Complex.norm_ofNat]
  exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le a b)

lemma product_dist {w t : ℂ} (hw : ‖w‖ ≤ 2) (ht : ‖1-t‖ ≤ 1) :
    ‖2*w*(1-w) - 2*t*(1-t)‖ ≤ 6*‖w-t‖ := by
  rw [show 2*w*(1-w)-2*t*(1-t) = 2*(1-t-w)*(w-t) by ring,
    norm_mul,norm_mul,Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_right (by linarith [norm_sub_le (1-t) w]) (norm_nonneg _)

theorem smooth_dist {w : ℂ} {y : ℝ} (hw : w ∈ integerComplement)
    (hw0 : 0 ≤ w.re) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hd : ‖w-(y:ℂ)‖ ≤ 1/400) :
    ‖J w - frozenJ y‖ ≤ 22*‖w-(y:ℂ)‖ + 6/1000000000 := by
  obtain ⟨hy0,hyc,hy2⟩ := y_norm hy hy1
  obtain ⟨hw2,hz,hz1⟩ := disk hy hy1 hd
  have hyt : ‖u y‖ ≤ 4/5 := hy2.trans (by norm_num)
  have h1 := rational_dist hw0 (show 0 ≤ (y:ℂ).re from hy)
  have h2 := mul_le_mul (product_dist hw2 hyc) (series_le hz1) (norm_nonneg _) (by positivity)
  have h3 : ‖2*(y:ℂ)*(1-y)‖ ≤ 2 := by
    rw [norm_mul,norm_mul,Complex.norm_ofNat]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hy0 (by norm_num : (0:ℝ) ≤ 2))
      hyc (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have h4 := (norm_add_le _ _).trans (add_le_add (series_dist hz1 hyt) (fixed_error hyt))
  rw [sub_add_sub_cancel] at h4
  have h5 := mul_le_mul h3 h4 (norm_nonneg _) (by norm_num)
  rw [J_eq hw hz1,smooth,frozenJ]
  rw [show ∀ a b c d e f : ℂ, (a+b*c)-(d+e*f) = (a-d)+((b-e)*c+e*(c-f)) by
    intros;ring]
  refine (norm_add_le _ _).trans (le_trans (add_le_add h1 (norm_add_le _ _)) ?_)
  rw [norm_mul,norm_mul]
  linarith only [h2,h5,hz]

#print axioms smooth_dist
end
end Psi094.Weight
