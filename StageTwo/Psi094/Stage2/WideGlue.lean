import Psi094.Stage2.Wide

/-! Use one proof for arbitrary numbers and positions of ordinary and
    touching intervals, including those only needed for Turing bounds. -/
namespace Psi094.Stage2.WideGlue
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.Opt.OSFFTSincNarrow Psi094.Stage2.Wide
open Buthe.Opt.Stage2TopWindowGlue

def grids (ts : List SincTabBracket) (ns : List TouchNudgeBracket) :
    List (Nat × List CN48) :=
  (ts.flatMap fun b => [(b.mStartLo, b.sGridLo), (b.mStartHi, b.sGridHi)]) ++
  (ns.flatMap fun b => [(b.mLo, [b.sLo]), (b.mHi, [b.sHi])])

def fallback (ts : List SincTabBracket) (ns : List TouchNudgeBracket) :
    List (Nat × Nat) :=
  mergeBracketLists (ts.map fun b => (b.pLo, b.pHi)) (ns.map fun b => (b.pLo, b.pHi))

theorem fallback_sound {wa : SincWindowAnchor}
    {ts : List SincTabBracket} {ns : List TouchNudgeBracket}
    (hw : wa.Valid)
    (ht : ts.all (checkSincTabQ48Bracket wa) = true)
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
    exact checkSincTabQ48Bracket_zero hw (hg _ lo) (hg _ hi) (List.all_eq_true.mp ht b hb)
  · rcases List.mem_map.mp h with ⟨b, hb, rfl⟩
    have lo : (b.mLo, [b.sLo]) ∈ grids ts ns :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hb, List.mem_cons_self ..⟩)
    have hi : (b.mHi, [b.sHi]) ∈ grids ts ns :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hb, .tail _ (List.mem_cons_self ..)⟩)
    exact checkTouchNudgeBracket_zero hw (hg _ lo 0 (Nat.zero_lt_succ 0)) (hg _ hi 0 (Nat.zero_lt_succ 0))
      (List.all_eq_true.mp hn b hb)

#print axioms fallback_sound
end Psi094.Stage2.WideGlue
