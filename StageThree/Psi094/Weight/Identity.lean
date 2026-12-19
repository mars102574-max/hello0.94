import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Opt.Stage3BandlimitedWeighted

/-! A common coefficient for the two Graham–Vaaler channels. Split off the
pole at s=0 before approximating the smooth part. All displayed identities
are exact, including the dependence on the Bromwich line σ. -/
namespace Psi094.Weight
open Complex Buthe.Opt.Stage3Bandlimited Buthe.Opt.Stage3BandlimitedFormula
open scoped Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

def J (w : ℂ) : ℂ := (1-w) * (1/w - (Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*w))
def coord (H γ : ℝ) : ℂ := (γ:ℂ) / (H:ℂ) - I / (2*(H:ℂ))
def line (γ : ℝ) : ℂ := (1/2:ℂ) + (γ:ℂ) * I

theorem coord_nonint {H : ℝ} (hH : 0 < H) (γ : ℝ) :
    coord H γ ∈ Complex.integerComplement := by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨n,he⟩
  have hi := congrArg Complex.im he
  rw [coord,← Complex.ofReal_div,← Complex.ofReal_ofNat (n:=2),← Complex.ofReal_mul] at hi
  rw [show I / ((2*H:ℝ):ℂ) = (((2*H)⁻¹:ℝ):ℂ)*I by simp [div_eq_mul_inv,mul_comm]] at hi
  simp [hH.ne'] at hi

theorem line_eq {H : ℝ} (hH : 0 < H) (γ : ℝ) :
    line γ = (H:ℂ)*I*coord H γ := by
  have hh : (H:ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  rw [line,coord]
  field_simp
  ring_nf
  simp [Complex.I_sq]
  ring

private theorem phase_ne {w : ℂ} (hw : w ∈ Complex.integerComplement) :
    Complex.exp (2*I*((π:ℂ)*w)) ≠ 1 := by
  intro h
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp h
  apply hw
  refine ⟨n,?_⟩
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  apply mul_left_cancel₀ (show (2:ℂ)*I*π ≠ 0 from mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hp)
  linear_combination -hn

private theorem pole {H : ℝ} (hH : 0 < H) {w : ℂ}
    (hw : w ∈ Complex.integerComplement) :
    gvAM H ((H:ℂ)*I*w) = (π:ℂ)/(H:ℂ) * (1-I*Complex.cot ((π:ℂ)*w)) := by
  have hh : (H:ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  rw [gvAM,Complex.cot_eq_exp_ratio]
  rw [show -2*(π:ℂ)*(H*I*w)/H = -(2*I*((π:ℂ)*w)) by field_simp,
    Complex.exp_neg]
  set E := Complex.exp (2*I*((π:ℂ)*w))
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  have hE1 : E ≠ 1 := phase_ne hw
  have he : 1-E ≠ 0 := sub_ne_zero.mpr hE1.symm
  rw [show (1:ℂ)-E⁻¹ = (E-1)/E by field_simp]
  have he' : E-1 ≠ 0 := sub_ne_zero.mpr hE1
  field_simp [Complex.I_ne_zero]
  ring

theorem splitM {H : ℝ} (hH : 0 < H) {w : ℂ} (hw : w ∈ Complex.integerComplement)
    (σ : ℝ) :
    gvKM_pos σ H ((H:ℂ)*I*w) =
      1 / ((H:ℂ)*I*w) + ((π:ℂ)*(1-w)+I*(J w+1-bernPos (2*π*σ/H))) / H := by
  have hh : (H:ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  have hw0 := Complex.integerComplement.ne_zero hw
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hB : cBernPos (2*(π:ℂ)*((H:ℂ)*I*w)/H) =
      ((H:ℂ)*I*w) * gvAM H ((H:ℂ)*I*w) := by
    rw [cBernPos_eq_of_ne (div_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) hp)
        (mul_ne_zero (mul_ne_zero hh Complex.I_ne_zero) hw0)) hh), gvAM,
      show -(2*(π:ℂ)*(H*I*w)/H) = -2*(π:ℂ)*(H*I*w)/H by ring]
    ring
  have hi : 1 / ((H:ℂ)*I*w) = -I / ((H:ℂ)*w) := by
    field_simp [Complex.I_ne_zero]
    simp [Complex.I_sq]
  rw [gvKM_pos,gvBM,hB,hi]
  have hk : (I / (H:ℂ))*((H:ℂ)*I*w) = -w := by
    field_simp
    simp [Complex.I_sq]
  rw [mul_sub (I / (H:ℂ)),← mul_assoc (I / (H:ℂ)),hk,pole hH hw,J]
  field_simp
  ring

theorem splitm {H : ℝ} (hH : 0 < H) {w : ℂ} (hw : w ∈ Complex.integerComplement)
    (σ : ℝ) :
    gvKm_pos σ H ((H:ℂ)*I*w) =
      1 / ((H:ℂ)*I*w) + (-(π:ℂ)*(1-w)+I*(J w+1-bernNeg (2*π*σ/H))) / H := by
  have hh : (H:ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  have he := splitM hH hw σ
  rw [gvKM_pos,bernPos_eq_add_bernNeg] at he
  push_cast at he
  rw [gvKm_pos,gvAm,gvBm]
  have hi : (2*(π:ℂ)*I/(H:ℂ)^2)*((H:ℂ)*I*w) = -2*(π:ℂ)*w/H := by
    field_simp
    simp [Complex.I_sq]
  rw [mul_sub (2*(π:ℂ)*I/(H:ℂ)^2), hi]
  linear_combination he

#print axioms splitM
#print axioms splitm
end
end Psi094.Weight
