import Psi094.Direct.Point
import Psi094.Direct.Glue

/-! Closed-window interface. The same Turing and geometry checks used for
the coarser brackets now consume the 16-point interpolation endpoints. -/
namespace Psi094.Direct.Poly
open Psi094.Interp
open Buthe Buthe.StageTwo Buthe.StageTwo.FastStage2 Buthe.StageTwo.Opt
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.Opt.OSFFTSincNarrow Buthe.Opt.Stage2TopWindowGlue
open Psi094.Direct Psi094.Direct.Glue
set_option maxHeartbeats 500000
set_option autoImplicit false

def checkBracket (wa : SincWindowAnchor) (b : SincTabBracket) : Bool :=
  Nat.ble b.pLo b.pHi && Nat.ble wa.pLoWin b.pLo &&
    endpoint wa b.pLo b.mStartLo b.sGridLo b.errBound48 b.initNeg &&
    endpoint wa b.pHi b.mStartHi b.sGridHi b.errBound48 (!b.initNeg)

theorem checkBracket_zero {wa : SincWindowAnchor} {b : SincTabBracket}
    (hwa : wa.Valid) (hGridLo : Grid wa b.mStartLo b.sGridLo)
    (hGridHi : Grid wa b.mStartHi b.sGridHi)
    (hok : checkBracket wa b = true) :
    ∃ t ∈ Set.Ioo ((b.pLo : ℝ) / (wa.den : ℝ)) ((b.pHi : ℝ) / (wa.den : ℝ)),
      riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
  simp only [checkBracket,Bool.and_eq_true,Nat.ble_eq] at hok
  obtain ⟨⟨⟨hleN,hpLoWin⟩,hl⟩,hr⟩ := hok
  have hSignLo := endpoint_sound hwa hGridLo hl
  have hSignHi := endpoint_sound hwa hGridHi hr
  have hdenR : (0 : ℝ) < (wa.den : ℝ) := Nat.cast_pos.mpr hwa.hdenPos
  have hle : (b.pLo : ℝ) / (wa.den : ℝ) ≤ (b.pHi : ℝ) / (wa.den : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hleN) hdenR.le
  have hloPos : 0 < (b.pLo : ℝ) / (wa.den : ℝ) := by
    have h16 := hwa.hT16 ((wa.pLoWin : ℝ) / (wa.den : ℝ)) le_rfl
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hwa.hWinOrd) hdenR.le)
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hposW : 0 < (wa.pLoWin : ℝ) / (wa.den : ℝ) := by linarith [(le_div_iff₀ h2pi).mp h16]
    exact lt_of_lt_of_le hposW (div_le_div_of_nonneg_right (Nat.cast_le.mpr hpLoWin) hdenR.le)
  have hprod : Zeta.hardyZ ((b.pLo : ℝ) / (wa.den : ℝ)) * Zeta.hardyZ ((b.pHi : ℝ) / (wa.den : ℝ)) < 0 := by
    cases h : b.initNeg <;> simp [h] at hSignLo hSignHi
    · exact mul_neg_of_pos_of_neg hSignLo hSignHi
    · exact mul_neg_of_neg_of_pos hSignLo hSignHi
  have hcont : ContinuousOn Zeta.hardyZ (Set.Icc ((b.pLo : ℝ) / (wa.den : ℝ)) ((b.pHi : ℝ) / (wa.den : ℝ))) :=
    continuousOn_hardyZ.mono fun x hx => hloPos.le.trans hx.1
  obtain ⟨t, ht, hzero⟩ : ∃ t ∈ Set.Icc ((b.pLo : ℝ) / (wa.den : ℝ)) ((b.pHi : ℝ) / (wa.den : ℝ)),
      Zeta.hardyZ t = 0 := by
    rcases mul_neg_iff.mp hprod with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · exact intermediate_value_Icc' hle hcont ⟨hn.le, hp.le⟩
    · exact intermediate_value_Icc hle hcont ⟨hn.le, hp.le⟩
  have hne := ne_of_lt hprod
  have htIoo : t ∈ Set.Ioo ((b.pLo : ℝ) / (wa.den : ℝ)) ((b.pHi : ℝ) / (wa.den : ℝ)) :=
    ⟨lt_of_le_of_ne ht.1 (fun heq => left_ne_zero_of_mul hne (heq ▸ hzero)),
     lt_of_le_of_ne ht.2 (fun heq => right_ne_zero_of_mul hne (heq ▸ hzero))⟩
  exact ⟨t, htIoo, (hardyZ_eq_zero_iff_riemannZeta (hloPos.le.trans htIoo.1.le)).mp hzero⟩

theorem fallback_sound {wa : SincWindowAnchor}
    {ts : List SincTabBracket} {ns : List TouchNudgeBracket}
    (hw : wa.Valid)
    (ht : ts.all (checkBracket wa) = true)
    (hn : ns.all (checkTouchNudgeBracket wa) = true)
    (hg : ∀ st ∈ grids ts ns, ∀ j : Nat, ∀ hj : j < st.2.length,
      ‖cn48Val (st.2[j]'hj) - centeredMainPoly wa.ν
        (((wa.t0Num : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)) +
          ((st.1 + j : Nat) : ℝ) * ((wa.hNum : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)))‖ ≤
        (wa.epsGrid48 : ℝ) / Q48R) :
    ∀ p ∈ fallback ts ns, ∃ t ∈ Set.Ioo ((p.1 : ℝ) / (wa.den : ℝ)) ((p.2 : ℝ) / (wa.den : ℝ)),
      riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
  intro p hp
  rcases (mergeBracketLists_mem _ _ p).mp hp with h | h
  · rcases List.mem_map.mp h with ⟨b, hb, rfl⟩
    have lo : (b.mStartLo, b.sGridLo) ∈ grids ts ns :=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨b, hb, List.mem_cons_self ..⟩)
    have hi : (b.mStartHi, b.sGridHi) ∈ grids ts ns :=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨b, hb, .tail _ (List.mem_cons_self ..)⟩)
    exact checkBracket_zero hw (hg _ lo) (hg _ hi) (List.all_eq_true.mp ht b hb)
  · rcases List.mem_map.mp h with ⟨b, hb, rfl⟩
    have lo : (b.mLo, [b.sLo]) ∈ grids ts ns :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hb, List.mem_cons_self ..⟩)
    have hi : (b.mHi, [b.sHi]) ∈ grids ts ns :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hb, .tail _ (List.mem_cons_self ..)⟩)
    exact checkTouchNudgeBracket_zero hw (hg _ lo 0 (Nat.zero_lt_succ 0)) (hg _ hi 0 (Nat.zero_lt_succ 0))
      (List.all_eq_true.mp hn b hb)

#print axioms fallback_sound
end Psi094.Direct.Poly
