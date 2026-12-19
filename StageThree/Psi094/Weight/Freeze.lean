import Psi094.Weight.Smooth
import Mathlib.Analysis.Real.Pi.Bounds

/-! Rational weights for a full logarithmic sweep. Only the oscillating
exponential changes with x. The error includes moving to the real axis,
the tail of the cotangent expansion, and the line-dependent shift. -/
namespace Psi094.Weight
open Complex Buthe.Opt.Stage3Bandlimited Buthe.Opt.Stage3BandlimitedFormula
open scoped Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

def piC : ℝ := 3141592654 / 1000000000

def frozen (p H γ : ℝ) : ℂ :=
  1 / line γ + ((p:ℂ)*(1-((γ/H:ℝ):ℂ))+I*frozenJ (γ/H)) / H

def rate (H : ℝ) : ℝ := (30/H + 7/1000000000)/H

lemma piC_dist : |π-piC| ≤ 1/1000000000 := by
  unfold piC
  exact abs_le.mpr ⟨by linarith [Real.pi_gt_d20],by linarith [Real.pi_lt_d20]⟩

lemma shift {H σ : ℝ} (hH : 200 ≤ H) (hs : 0 < σ) (hs2 : σ ≤ 2) :
    |1-bernPos (2*π*σ/H)| ≤ 16/H ∧ |1-bernNeg (2*π*σ/H)| ≤ 16/H := by
  have hh : 0 < H := by linarith
  set a := 2*π*σ/H
  have ha : 0 < a := by unfold a;positivity
  have ha16 : a ≤ 16/H :=
    div_le_div_of_nonneg_right (by nlinarith [Real.pi_lt_four]) hh.le
  have ha1 : a ≤ 1 := ha16.trans ((div_le_iff₀ hh).mpr (by linarith))
  rw [abs_of_neg (sub_neg.mpr (one_lt_bernPos ha)),
      abs_of_pos (sub_pos.mpr (bernNeg_lt_one ha))]
  exact ⟨(le_trans (b:=a) (by nlinarith [bernPos_sub_one_le ha ha1]) ha16),
         (le_trans (b:=a) (by linarith [one_sub_bernNeg_le ha]) ha16)⟩

private lemma horizontal {p p' : ℝ} {w : ℂ} {y : ℝ} (hp : |p| ≤ 4)
    (hp' : |p-p'| ≤ 1/1000000000) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    ‖(p:ℂ)*(1-w)-(p':ℂ)*(1-y)‖ ≤ 4*‖w-(y:ℂ)‖+1/1000000000 := by
  rw [show (p:ℂ)*(1-w)-(p':ℂ)*(1-y) =
      -(p:ℂ)*(w-y)+((p:ℂ)-p')*(1-y) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_neg,← ofReal_sub,norm_real,norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
    ((mul_le_mul hp' (y_norm hy hy1).2.1 (norm_nonneg _) (by norm_num)).trans (by norm_num))

theorem freeze {H γ p p' B : ℝ} (hH : 200 ≤ H) (hg : 0 ≤ γ) (hg1 : γ ≤ H)
    (hp : |p| ≤ 4) (hp' : |p-p'| ≤ 1/1000000000) (hB : |1-B| ≤ 16/H) :
    ‖1/line γ + ((p:ℂ)*(1-coord H γ) + I*(J (coord H γ)+1-B)) / H -
      frozen p' H γ‖ ≤ rate H := by
  have hh : 0 < H := by linarith
  have hy : 0 ≤ γ/H := div_nonneg hg hh.le
  have hy1 : γ/H ≤ 1 := (div_le_iff₀ hh).mpr (by simpa using hg1)
  obtain ⟨h1,h2⟩ := coord_props hh γ
  have hd : ‖coord H γ-((γ/H:ℝ):ℂ)‖ ≤ 1/400 :=
    h2.le.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
  have hj := smooth_dist (coord_nonint hh γ) (h1.symm ▸ hy) hy hy1 hd
  have hp2 := horizontal (w:=coord H γ) hp hp' hy hy1
  have hb : ‖1-(B:ℂ)‖ ≤ 16/H := by
    rw [← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs];exact hB
  have hi := (norm_add_le _ _).trans (add_le_add hj hb)
  rw [frozen,rate,add_sub_add_left_eq_sub,← sub_div,norm_div,
    norm_real,Real.norm_eq_abs,abs_of_pos hh]
  apply div_le_div_of_nonneg_right _ hh.le
  rw [add_sub_add_comm,← mul_sub,
    show J (coord H γ)+1-B-frozenJ (γ/H) =
      J (coord H γ)-frozenJ (γ/H) + (1-(B:ℂ)) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_I,one_mul]
  refine (add_le_add hp2 hi).trans ?_
  rw [h2]
  field_simp
  linarith

theorem freezeM {H σ γ : ℝ} (hH : 200 ≤ H) (hs : 0 < σ) (hs2 : σ ≤ 2)
    (hg : 0 ≤ γ) (hg1 : γ ≤ H) :
    ‖gvKM_pos σ H (line γ) - frozen piC H γ‖ ≤ rate H := by
  have hh : 0 < H := by linarith
  have h := splitM hh (coord_nonint hh γ) σ
  rw [← line_eq hh] at h
  rw [h]
  exact freeze hH hg hg1 (by rw [abs_of_pos Real.pi_pos];exact Real.pi_lt_four.le)
    piC_dist (shift hH hs hs2).1

theorem freezem {H σ γ : ℝ} (hH : 200 ≤ H) (hs : 0 < σ) (hs2 : σ ≤ 2)
    (hg : 0 ≤ γ) (hg1 : γ ≤ H) :
    ‖gvKm_pos σ H (line γ) - frozen (-piC) H γ‖ ≤ rate H := by
  have hh : 0 < H := by linarith
  have h := splitm hh (coord_nonint hh γ) σ
  rw [← line_eq hh] at h
  rw [h,← ofReal_neg]
  exact freeze hH hg hg1 (by rw [abs_neg,abs_of_pos Real.pi_pos];exact Real.pi_lt_four.le)
    (by rw [show -π - -piC = -(π-piC) by ring,abs_neg];exact piC_dist) (shift hH hs hs2).2

#print axioms freezeM
#print axioms freezem
end
end Psi094.Weight
