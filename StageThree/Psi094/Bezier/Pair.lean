import Psi094.Bezier.Cover
import Psi094.Midpoint.EndToEnd

/-! Both signed frozen sums, with the moving Graham–Vaaler term,
on all log x in the top decade. This only covers ordinates up to 2000. -/
namespace Psi094.Bezier
open Complex Buthe Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedMain
open Buthe.Opt.Stage3BandlimitedEndToEnd
open Psi094.Weight Psi094.EM Psi094.Orbit Psi094.Continuous Psi094.Tail
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

theorem lead_dist {p H γ : ℝ} (hp : |p| ≤ 4) (hh : 0 < H) (hg : 0 ≤ γ) (ht : γ ≤ H) :
    ‖frozen p H γ - lead γ‖ ≤ 6/H := by
  have hy : 0 ≤ γ/H := div_nonneg hg hh.le
  have hu : γ/H ≤ 1 := (div_le_one hh).mpr ht
  have he : ‖1-((γ/H:ℝ):ℂ)‖ = 1-γ/H := by
    rw [← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu)]
  rw [lead,frozen,add_sub_cancel_left,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hh]
  apply div_le_div_of_nonneg_right _ hh.le
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_real,Real.norm_eq_abs,he,norm_mul,norm_I,one_mul]
  exact (add_le_add (mul_le_mul hp (by linarith : 1-γ/H ≤ 1)
    (by linarith) (by norm_num)) (ctrl hy hu)).trans (by norm_num)

theorem lead_sweep {p : ℝ} (hp : |p| ≤ 4) (t : ℝ) :
    |side 37500000000 p list2000 t - sweep 37500000000 t list2000 lead| ≤ 1/2000000 := by
  have hc : ((positive 2000).card:ℝ) = (list2000.map fun v => (v.multiplicity:ℝ)).sum := by
    rw [positive,card_pos_zerosUpTo_of_validWideZeroList narrow2000.1]
    simp [Function.comp_def]
  refine (sweep_dist (a:=frozen p 37500000000) (b:=lead) (t:=t)
    (by norm_num : (0:ℝ) ≤ 37500000000)
    (fun _ hg ht => lead_dist hp (by norm_num) hg ht) list2000).trans ?_
  rw [← hc]
  have hu : ((positive 2000).card:ℝ) ≤ 1540 := by exact_mod_cast Numbers.count2000.2
  linarith

theorem signed {p x : ℝ} (hp : |p| ≤ 4)
    (hl : ((10^18:ℕ):ℝ) < x) (hu : x ≤ ((10^19:ℕ):ℝ)) :
    Real.sqrt x*(piC/37500000000) + |side 37500000000 p list2000 (Real.log x)| ≤
      812458/1000000 := by
  have hx : 0 < x := lt_trans (by norm_num) hl
  have hm := pole (gv_tLo_le_log_1e18.trans (Real.log_le_log (by norm_num) hl.le))
    ((Real.log_le_log hx hu).trans log_1e19_le_gv_tHi)
  have ha := lead_sweep hp (Real.log x)
  have ht := abs_sub_le (side 37500000000 p list2000 (Real.log x))
    (sweep 37500000000 (Real.log x) list2000 lead) 0
  rw [sub_zero,sub_zero] at ht
  have hs := static_le (by norm_num : (0:ℝ) < 37500000000) hx le_rfl
  linarith only [hs,ht,ha,hm]

theorem prefix_decade : Psi094.Midpoint.OnDecade 37500000000 list2000 (812458/1000000) := by
  intro x hl hu
  have h1 := signed (by norm_num [piC] : |piC| ≤ 4) hl hu
  have h2 := signed (by norm_num [piC] : |-piC| ≤ 4) hl hu
  push_cast
  apply demand_of_sides
  · linarith only [h1,neg_le_abs (side 37500000000 piC list2000 (Real.log x))]
  · linarith only [h2,le_abs_self (side 37500000000 (-piC) list2000 (Real.log x))]

#print axioms signed
#print axioms prefix_decade
end
end Psi094.Bezier
