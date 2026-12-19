import Psi094.Midpoint.Lip
import Psi094.Continuous.Bound

/-! A price for each omitted occurrence and a separate price proportional
to the sum of individual interval widths. Both signs use the same budget. -/
namespace Psi094.Omit
open Complex Buthe Buthe.Opt.Stage3BandlimitedMain Buthe.Opt.Stage3BandlimitedFormula
open Buthe.Opt.Stage3BandlimitedWeighted Buthe.Opt.Stage3ExplicitFormula
open Psi094.Weight
open Psi094.Midpoint (width)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 960000

def amplitude (H l : ℝ) := min (4/l) (1/l+6/H)
def slopeCost (H l : ℝ) := 44 * (2/l+2/H) + (4/l^2+200/H^2)
def wav (p H x γ : ℝ) := wave (Real.log x) γ (frozen p H γ)
def picked (p H x : ℝ) (b : ZeroBox) :=
  (b.multiplicity:ℝ) * wav p H x (boxClampedMid H b)
def penalty (H l : ℝ) (b : ZeroBox) := slopeCost H l * (width b / 2) + rate H

variable {σ H l p γ x : ℝ}

lemma amplitude_bound (hp : |p| ≤ 4) (hH : 0 < H) (hl : 0 < l)
    (hg : l ≤ γ) (hu : γ ≤ H) : |wav p H x γ| ≤ amplitude H l := by
  have hg' := hl.trans_le hg
  have hv : ‖frozen p H γ‖ ≤ 4/l :=
    (le_div_iff₀ hl).mpr ((mul_le_mul_of_nonneg_left hg (norm_nonneg _)).trans
      (Continuous.coeff_le hp hH hg'.le hu))
  have h0 : 0 ≤ γ/H := div_nonneg hg'.le hH.le
  have h1 := (div_le_one hH).mpr hu
  have hA : ‖1 / line γ‖ ≤ 1/l :=
    (le_div_iff₀ hl).mpr ((mul_le_mul_of_nonneg_left hg (norm_nonneg _)).trans
      (Continuous.pole_le hg'.le))
  have hB : ‖(p:ℂ)*(1-((γ/H:ℝ):ℂ))+I*frozenJ (γ/H)‖ ≤ 6 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,← ofReal_one,
      ← ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h1)]
    have h2 := mul_le_mul hp (sub_le_self 1 h0) (sub_nonneg.mpr h1) (by norm_num)
    linarith only [h2,Continuous.ctrl h0 h1]
  unfold wav wave
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_exp_ofReal_mul_I,one_mul]
  refine le_min hv ?_
  unfold frozen
  refine (norm_add_le _ _).trans (add_le_add hA ?_)
  rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hH]
  exact div_le_div_of_nonneg_right hB hH.le

lemma replace (hs : 0 < σ) (hs' : σ ≤ 2) (hH : 200 ≤ H)
    (hg : 0 ≤ γ) (hu : γ ≤ H) (x : ℝ) :
    |gvBoxTermM σ H x γ - wav piC H x γ| ≤ rate H ∧
    |gvBoxTermm σ H x γ - wav (-piC) H x γ| ≤ rate H :=
  ⟨(wave_dist (Real.log x) γ (gvKM_pos σ H (line γ)) _).trans
      (freezeM hH hs hs' hg hu),
   (wave_dist (Real.log x) γ (gvKm_pos σ H (line γ)) _).trans
      (freezem hH hs hs' hg hu)⟩

theorem missing (hs : 0 < σ) (hs' : σ ≤ 2) (hH : 200 ≤ H)
    (hl : 0 < l) (hg : l ≤ γ) (hu : γ ≤ H) (x : ℝ) :
    |gvBoxTermM σ H x γ| ≤ amplitude H l + rate H ∧
    |gvBoxTermm σ H x γ| ≤ amplitude H l + rate H := by
  obtain ⟨hr,hr'⟩ := replace hs hs' hH (hl.le.trans hg) hu x
  have hp : 0 < H := hl.trans_le (hg.trans hu)
  have h1 := amplitude_bound (x:=x) (by norm_num [piC] : |piC| ≤ 4) hp hl hg hu
  have h2 := amplitude_bound (x:=x) (by norm_num [piC] : |-piC| ≤ 4) hp hl hg hu
  exact ⟨(abs_le.mpr ⟨by linarith only [(abs_le.mp hr).1,(abs_le.mp h1).1],
      by linarith only [(abs_le.mp hr).2,(abs_le.mp h1).2]⟩),
    (abs_le.mpr ⟨by linarith only [(abs_le.mp hr').1,(abs_le.mp h2).1],
      by linarith only [(abs_le.mp hr').2,(abs_le.mp h2).2]⟩)⟩

theorem located {b : ZeroBox} (hs : 0 < σ) (hs' : σ ≤ 2) (hH : 200 ≤ H)
    (hx : 1 ≤ x) (ht : Real.log x ≤ 44) (hl : 1 ≤ l) (hm : b.multiplicity = 1)
    (hlb : l ≤ (b.lower:ℝ)) (hub : (b.upper:ℝ) ≤ H)
    (hg : (b.lower:ℝ) ≤ γ) (hu : γ ≤ (b.upper:ℝ)) :
    |gvBoxTermM σ H x γ - picked piC H x b| ≤ penalty H l b ∧
    |gvBoxTermm σ H x γ - picked (-piC) H x b| ≤ penalty H l b := by
  have hl' : 0 < l := by linarith
  have hH' : 0 < H := by linarith
  let z := boxClampedMid H b
  have he : z = ((b.lower:ℝ) + (b.upper:ℝ))/2 := by
    rw [show z = boxMid b from boxClampedMid_eq_boxMid (hl'.le.trans hlb) (hg.trans hu) hub]
    unfold boxMid
    push_cast
    ring
  have ha : l ≤ z := by linarith
  have hb : z ≤ H := by linarith
  have hw : |γ - z| ≤ width b / 2 := by
    unfold width
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨hm1,hm2⟩ := norm_gvTerm_sub_le_weighted hs hs' hH hx hl
    (hlb.trans hg) (hu.trans hub) ha hb
  have ht' : Real.log x * (2/l+2/H) + (4/l^2+200/H^2) ≤ slopeCost H l :=
    add_le_add (mul_le_mul_of_nonneg_right ht (by positivity)) le_rfl
  have hu' := mul_le_mul ht' hw (abs_nonneg _) (by unfold slopeCost;positivity)
  obtain ⟨hr,hr'⟩ := replace hs hs' hH (hl'.le.trans ha) hb x
  simp only [picked,hm,Nat.cast_one,one_mul,penalty]
  constructor
  · refine (abs_sub_le _ (gvBoxTermM σ H x z) _).trans (add_le_add ?_ hr)
    rw [gvBoxTermM,gvBoxTermM,← sub_re]
    exact (abs_re_le_norm _).trans (hm1.trans hu')
  · refine (abs_sub_le _ (gvBoxTermm σ H x z) _).trans (add_le_add ?_ hr')
    rw [gvBoxTermm,gvBoxTermm,← sub_re]
    exact (abs_re_le_norm _).trans (hm2.trans hu')

#print axioms missing
#print axioms located
end
end Psi094.Omit
