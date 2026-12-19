import Psi094.Bezier.Low

/-! Real zeros, including their conjugates. No input about higher zeros
is needed for the bounds in this file. -/
namespace Psi094.Bezier
open Buthe Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedWeighted
open Buthe.Opt.Stage3Bandlimited Buthe.Opt.Stage3BandlimitedFormula
open Buthe.Opt.Stage3BandlimitedMain Buthe.Opt.Stage3BandlimitedCert
open Buthe.Opt.Stage3BandlimitedEndToEnd
open Psi094.Weight Psi094.EM Psi094.Tail
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

abbrev height : ℕ := 37500000000

def firstSum (A : ℕ) (σ x : ℝ) := total (gvZeroTermM σ height x) A / Real.sqrt x
def secondSum (A : ℕ) (σ x : ℝ) := total (gvZeroTermm σ height x) A / Real.sqrt x

lemma divide_bound {a s x e : ℝ} (hp : 0 < s) (h : |a - s*x| ≤ s*e) :
    |a/s - x| ≤ e := by
  rw [show a/s-x = (a-s*x)/s by field_simp,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact h.trans_eq (mul_comm _ _)

theorem true_prefix {x : ℝ} (hl : ((10^18:ℕ):ℝ) < x) (hu : x ≤ ((10^19:ℕ):ℝ)) :
    let σ := 1+1/Real.log x
    Real.sqrt x * (bernPos (2*Real.pi/height)-1) - firstSum 2000 σ x ≤ 812569/1000000 ∧
    Real.sqrt x * (1-bernNeg (2*Real.pi/height)) + secondSum 2000 σ x ≤ 812569/1000000 := by
  have hx : 3 ≤ x := le_trans (by norm_num) hl.le
  have hx1 : 1 ≤ x := by linarith
  have hpos : 0 < x := by linarith
  have hp := Real.sqrt_pos.mpr hpos
  obtain ⟨hs1,hs2⟩ := sigma hx
  have hb := of_list (by decide : 2000 ≤ height) (by norm_num [height]) narrow2000.1
    (Real.log ((10^19:ℕ):ℝ))
  obtain ⟨h1,h2⟩ := hb _ _ hs1 hs2 hx1 (Real.log_le_log hpos hu)
  have ht := (abs_le.mp (divide_bound hp h1)).1
  have hw := (abs_le.mp (divide_bound hp h2)).2
  obtain ⟨hc,hd⟩ := calibrated hl hu
  dsimp only [firstSum,secondSum,height] at ht hw ⊢
  push_cast at ht hw ⊢
  constructor <;> linarith only [ht,hw,hc,hd]

#print axioms true_prefix
end
end Psi094.Bezier
