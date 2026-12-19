import Psi094.Bezier.Pair

/-! Both frozen signs now give a bound with the original σ-dependent
coefficients, including the actual midpoint allowance of the prefix. -/
namespace Psi094.Bezier
open Buthe Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedWeighted
open Buthe.Opt.Stage3Bandlimited Buthe.Opt.Stage3BandlimitedMain
open Buthe.Opt.Stage3BandlimitedEndToEnd Buthe.Opt.Stage3BandlimitedCert
open Psi094.Weight Psi094.EM Psi094.Tail Psi094.Midpoint
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 65536

theorem n1146 : (positive 1146).card = 768 := by
  rw [positive,card_pos_zerosUpTo_of_validWideZeroList (ValidWideZeroList.of_validZeroList initial)]
  decide +kernel

theorem n2000 : (positive 2000).card = 1517 := by
  rw [positive,card_pos_zerosUpTo_of_validWideZeroList narrow2000.1]
  decide +kernel

theorem prefix_mid {T : ℝ} (ht : T ≤ 44) :
    gvMidErrConstWeighted 37500000000 list2000 T ≤ 110/1000000 := by
  have hm := mass_step (by decide : 0 < 1146) (by decide : 1146 ≤ 2000)
  rw [mass_base,n1146,n2000] at hm
  have he := envelope (by norm_num : (2000:ℝ) ≤ 37500000000) ht
    (by norm_num) (by norm_num) narrow2000.1 narrow2000.2
  rw [n2000] at he
  norm_num at hm he
  linarith

theorem calibrated {x : ℝ} (hl : ((10^18:ℕ):ℝ) < x) (hu : x ≤ ((10^19:ℕ):ℝ)) :
    let σ := 1+1/Real.log x
    let D := gvMidErrConstWeighted 37500000000 list2000 (Real.log ((10^19:ℕ):ℝ))
    Real.sqrt x * (bernPos (2*Real.pi/37500000000)-1) -
      gvBoxSumM σ 37500000000 x list2000 + D ≤ 812569/1000000 ∧
    Real.sqrt x * (1-bernNeg (2*Real.pi/37500000000)) +
      gvBoxSumm σ 37500000000 x list2000 + D ≤ 812569/1000000 := by
  have ht : Real.log ((10^19:ℕ):ℝ) ≤ 44 :=
    log_1e19_le_gv_tHi.trans (by norm_num)
  have ha := prefix_mid ht
  have hb := prefix_decade x hl hu
  push_cast at hb
  have hc : 3 ≤ x := le_trans (by norm_num) hl.le
  obtain ⟨h1,h2⟩ := pair_bound (by norm_num : (20000000000:ℝ) ≤ 37500000000) hc narrow2000.1
  have hr := bound375 (by decide : 2000 ≤ 37500000000)
  dsimp only
  constructor <;> linarith only [h1,h2,ha,hb,hr]

#print axioms prefix_mid
#print axioms calibrated
end
end Psi094.Bezier
