import Opt.OSFFTV53Bridge
import Opt.OSFFTSincBridge
import Opt.Stage2ClosedWindowDemo
import Opt.FastRS

/-!
# Top-Height Stage-2 Production Closed-Window Glue (`Opt/Stage2TopWindowGlue.lean`)

Provides clean, reusable, zero-`sorry` production Stage-2 glue theorems scaling all the way to
`t ≤ 4 × 10¹⁰` (including `T = 3.0 × 10¹⁰ .. 3.15 × 10¹⁰`):

1. **Coarse + Close-Pair Fallback Box Merging (`osGridPairAt`, `checkSubseqPairs`,
   `mergeBracketLists`, `mergeCoarseAndFallback_validWideZeroList`)**:
   Lifts coarse OS-FFT `v5.3` sign-change intervals and fallback sinc-narrowed brackets to a common
   integer denominator `den`, merges them into a single strictly ordered `List (Nat × Nat)`
   certified by `checkOneShotGeomAux`, and yields `ValidWideZeroList lo hi` with strict separation,
   disjointness, and zero existence in every box.
2. **Oracle-Agnostic Top-Height Turing Zero Counting (`checkTuringUpperGains`,
   `checkTuringLowerGains`, `windowCount_le_of_turingGains`)**:
   Decouples `FastRS`'s `F128` Turing area integrator from direct `FreqTree` RS evaluation so ANY
   certified zero source (OS-FFT `v5.3`, sinc narrowing, `RSBand`, or `FastRS`) supplies Turing
   gains up to `t ≤ 4 × 10¹⁰` (`WindowTuring.log_budget`) in `O(1)` Lean kernel time (`< 0.2s`).
3. **Certified `F128` `expNeg128` / `gaussSinc128` & Reflected `SincEndpointCert` Builder**:
   Discharges ALL 5 error sources of `OSFFTSincBridge.SincEndpointCert` by `decide +kernel`,
   connecting directly to `checkSincBracket48_zero` and `sinc_budget_3e10_{26,32,36}pt_lt` for all
   `1 ≤ ν ≤ 70,805`.
4. **Certified OS-FFT Grid Stencil Extractor (`checkGridStencilsOSFFT`)**:
   Certifies `sGrid : List CN48` against `centeredMainPoly cert.ν (gridPoint cert m)` directly from
   a verified OS-FFT `(cert, core, pb)` via `finalizeOrder_spec` + `extractCombineOrders_spec`.
5. **Top-Height Production Closed-Window & Multi-Window Glue Theorems**:
   `closedTopWindow_of_v53_and_fallback`, `closedTopWindow_of_v53Packed_and_fallback`,
   `closedTopWindow_of_sincNarrow`, and `closedTopWindow_append` yielding:
   `ValidWideZeroList lo hi boxes ∧ ZetaWindow.count lo hi = boxes.length ∧ band.Good den ∧
    gvMidErrConstWeighted ... ∧ CriticalLineOn hi tailHeight` plus lossless Q20 → Q80 `scaleBand`.

ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`, ZERO warnings.
-/

namespace Buthe.Opt.Stage2TopWindowGlue

open Complex Real Finset Buthe Buthe.StageTwo Buthe.StageTwo.ZetaWindow Buthe.StageTwo.WindowTuring
open Buthe.StageTwo.Opt Native Enclosure Zeta.RiemannSiegel
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSChunked Buthe.StageTwo.Opt.OSV4
open Buthe.StageTwo.Opt.OSBridge Buthe.StageTwo.Opt.OSChunkedBridge Buthe.StageTwo.Opt.OSV53P3
open Buthe.StageTwo.Opt.OSV53Bridge
open Buthe.Opt.OSFFTSincNarrow Buthe.Opt.OSFFTSincBridge
open Buthe.Opt.OneShotZeroBracket Buthe.Opt.OAIRHBridge
open Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedWeighted
open Buthe.Opt.Stage3BandlimitedKernel Buthe.Opt.Stage3BandlimitedEndToEnd
open Buthe.Opt.Stage2ClosedWindowDemo

set_option maxRecDepth 262144

/-! ### 1. OS-FFT Coarse-to-Rational Lifting & Explicit Close-Pair Fallback Merging -/

/-- Lift an OS-FFT grid-index pair `(m1, m2)` to rational numerator pair at denominator
    `2 ^ (cert.tShift + sh)`. -/
@[inline] def osGridPairAt (cert : OSWindowCert) (sh : Nat) (p : Nat × Nat) : Nat × Nat :=
  (Nat.shiftLeft (Nat.add cert.t0Num (Nat.mul p.1 cert.hNum)) sh,
   Nat.shiftLeft (Nat.add cert.t0Num (Nat.mul p.2 cert.hNum)) sh)

theorem osGridPairAt_val (cert : OSWindowCert) (sh : Nat) (p : Nat × Nat) :
    ((osGridPairAt cert sh p).1 : ℝ) / ((2 ^ (cert.tShift + sh) : Nat) : ℝ) = gridPoint cert p.1 ∧
    ((osGridPairAt cert sh p).2 : ℝ) / ((2 ^ (cert.tShift + sh) : Nat) : ℝ) = gridPoint cert p.2 := by
  have h1 : ∀ m : Nat,
      ((Nat.shiftLeft (Nat.add cert.t0Num (Nat.mul m cert.hNum)) sh : Nat) : ℝ) /
        ((2 ^ (cert.tShift + sh) : Nat) : ℝ) = gridPoint cert m := by
    intro m
    unfold gridPoint
    rw [nat_shiftLeft_mul, nat_add_eq, nat_mul_eq, Nat.pow_add, Nat.cast_mul, Nat.cast_mul]
    have hpos : ((2 ^ sh : Nat) : ℝ) ≠ 0 := by positivity
    rw [mul_div_mul_right _ _ hpos]
  exact ⟨h1 p.1, h1 p.2⟩

/-- Pure-`Nat` linear-time subsequence checker for sorted `List (Nat × Nat)` bracket lists:
    `checkSubseqPairs sub sup = true` implies every pair in `sub` occurs in `sup`. -/
def checkSubseqPairs : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if (x.1 == y.1) && (x.2 == y.2) then checkSubseqPairs xs ys
    else checkSubseqPairs (x :: xs) ys

theorem checkSubseqPairs_mem :
    ∀ {sub sup : List (Nat × Nat)}, checkSubseqPairs sub sup = true → ∀ p ∈ sub, p ∈ sup
  | [], _, _, _, hp => by simp at hp
  | _ :: _, [], h, _, _ => by simp [checkSubseqPairs] at h
  | x :: xs, y :: ys, h, p, hp => by
    unfold checkSubseqPairs at h
    split at h
    · rename_i heq
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      have hxy : x = y := Prod.ext heq.1 heq.2
      rcases List.mem_cons.mp hp with rfl | hmem
      · rw [hxy]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem y (checkSubseqPairs_mem h p hmem)
    · exact List.mem_cons_of_mem y (checkSubseqPairs_mem h p hp)

/-- Structural fuel-based sorted merge of two bracket lists (kernel-reducible for `decide +kernel`!). -/
def mergeBracketListsAux : Nat → List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if Nat.ble x.1 y.1 then x :: mergeBracketListsAux fuel xs (y :: ys)
    else y :: mergeBracketListsAux fuel (x :: xs) ys

/-- Pure-`Nat` sorted merge of two bracket lists (ordered by left endpoint `.1`). -/
def mergeBracketLists (xs ys : List (Nat × Nat)) : List (Nat × Nat) :=
  mergeBracketListsAux (xs.length + ys.length) xs ys

private theorem mergeBracketListsAux_mem :
    ∀ (fuel : Nat) (xs ys : List (Nat × Nat)) (p : Nat × Nat),
      p ∈ mergeBracketListsAux fuel xs ys ↔ p ∈ xs ∨ p ∈ ys
  | 0, xs, ys, p => by simp [mergeBracketListsAux]
  | _ + 1, [], ys, p => by simp [mergeBracketListsAux]
  | _ + 1, x :: xs, [], p => by simp [mergeBracketListsAux]
  | fuel + 1, x :: xs, y :: ys, p => by
    unfold mergeBracketListsAux
    split
    · simp only [List.mem_cons, mergeBracketListsAux_mem fuel xs (y :: ys) p]
      tauto
    · simp only [List.mem_cons, mergeBracketListsAux_mem fuel (x :: xs) ys p]
      tauto

theorem mergeBracketLists_mem (xs ys : List (Nat × Nat)) (p : Nat × Nat) :
    p ∈ mergeBracketLists xs ys ↔ p ∈ xs ∨ p ∈ ys :=
  mergeBracketListsAux_mem (xs.length + ys.length) xs ys p

private theorem mergeBracketListsAux_length :
    ∀ (fuel : Nat) (xs ys : List (Nat × Nat)),
      (mergeBracketListsAux fuel xs ys).length = xs.length + ys.length
  | 0, xs, ys => by simp [mergeBracketListsAux]
  | _ + 1, [], ys => by simp [mergeBracketListsAux]
  | _ + 1, x :: xs, [] => by simp [mergeBracketListsAux]
  | fuel + 1, x :: xs, y :: ys => by
    unfold mergeBracketListsAux
    split
    · simp only [List.length_cons, mergeBracketListsAux_length fuel xs (y :: ys)]; omega
    · simp only [List.length_cons, mergeBracketListsAux_length fuel (x :: xs) ys]; omega

theorem mergeBracketLists_length (xs ys : List (Nat × Nat)) :
    (mergeBracketLists xs ys).length = xs.length + ys.length :=
  mergeBracketListsAux_length (xs.length + ys.length) xs ys

/-- Merge a kept subsequence of coarse brackets with certified close-pair fallback brackets
    into a strictly ordered `ValidWideZeroList` with exact zero count equality. -/
theorem mergeCoarseAndFallback_validWideZeroList
    {lo hi den : ℕ} {coarseAll coarseKept fallback : List (Nat × Nat)}
    (hden : 0 < den)
    (hSub : checkSubseqPairs coarseKept coarseAll = true)
    (hCoarse : ∀ p ∈ coarseAll,
      ∃ t ∈ Set.Ioo ((p.1 : ℝ) / (den : ℝ)) ((p.2 : ℝ) / (den : ℝ)),
        riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0)
    (hFallback : ∀ p ∈ fallback,
      ∃ t ∈ Set.Ioo ((p.1 : ℝ) / (den : ℝ)) ((p.2 : ℝ) / (den : ℝ)),
        riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0)
    (hGeom : checkOneShotGeomAux (lo * den) (hi * den) (mergeBracketLists coarseKept fallback) = true)
    (hCount : ZetaWindow.count (lo : ℝ) (hi : ℝ) ≤ (mergeBracketLists coarseKept fallback).length) :
    ValidWideZeroList lo hi ((mergeBracketLists coarseKept fallback).map (wideBoxOfRat den)) ∧
    ZetaWindow.count (lo : ℝ) (hi : ℝ) = (mergeBracketLists coarseKept fallback).length := by
  have hHasZero : ∀ p ∈ mergeBracketLists coarseKept fallback,
      ∃ t ∈ Set.Ioo ((p.1 : ℝ) / (den : ℝ)) ((p.2 : ℝ) / (den : ℝ)),
        riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
    intro p hp
    rcases (mergeBracketLists_mem coarseKept fallback p).mp hp with h1 | h2
    · exact hCoarse p (checkSubseqPairs_mem hSub p h1)
    · exact hFallback p h2
  have hVW := validWideZeroList_of_oneShot hden hGeom hHasZero hCount
  have hEq := count_eq_length_of_validWideZeroList_simple hVW (by
    intro b hb; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hb; rfl)
  exact ⟨hVW, by simpa [List.length_map] using hEq⟩

/-! ### 2. Oracle-Agnostic Top-Height Turing Zero Counting (`t ≤ 4 × 10¹⁰`) -/

private theorem int_shiftLeft_BITS_glue (k : Int) : k <<< BITS = k * (Q : Nat) := by
  simp [Int.shiftLeft_eq, Q, BITS]

/-- Pure-`Nat` chain ordering verifier for Turing gain intervals inside `[prev, hiBound]`. -/
def checkGainsOrder : Nat → Nat → List (Nat × Nat) → Bool
  | prev, hiBound, [] => Nat.ble prev hiBound
  | prev, hiBound, (gL, gR) :: rest =>
    Nat.ble prev gL && Nat.blt gL gR && checkGainsOrder gR hiBound rest

theorem checkGainsOrder_sound {den : Nat} (hden : 0 < den) :
    ∀ (prev hiBound : Nat) (gs : List (Nat × Nat)),
      checkGainsOrder prev hiBound gs = true →
      (∀ g ∈ gs, ∃ t ∈ Set.Ioo ((g.1 : ℝ) / den) ((g.2 : ℝ) / den),
        riemannZeta (1 / 2 + Complex.I * t) = 0) →
      riemannZeta.N ((prev : ℝ) / den) + (gs.length : ℝ) ≤ riemannZeta.N ((hiBound : ℝ) / den)
  | prev, hiBound, [], h, _ => by
    simp only [checkGainsOrder, List.length_nil, Nat.cast_zero, add_zero] at h ⊢
    have hle : prev ≤ hiBound := Nat.le_of_ble_eq_true h
    exact riemannZeta.N_mono (div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity))
  | prev, hiBound, (gL, gR) :: rest, h, hW => by
    simp only [checkGainsOrder, Bool.and_eq_true] at h
    have hpg : prev ≤ gL := Nat.le_of_ble_eq_true h.1.1
    have hgain := hW (gL, gR) List.mem_cons_self
    have hrest := checkGainsOrder_sound hden gR hiBound rest h.2
      (fun g hg => hW g (List.mem_cons_of_mem _ hg))
    have hmono : riemannZeta.N ((prev : ℝ) / den) ≤ riemannZeta.N ((gL : ℝ) / den) :=
      riemannZeta.N_mono (div_le_div_of_nonneg_right (by exact_mod_cast hpg) (by positivity))
    have hstep : riemannZeta.N ((gL : ℝ) / den) + 1 ≤ riemannZeta.N ((gR : ℝ) / den) :=
      ZetaWindow.prefix_gain (by positivity) hgain
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Oracle-agnostic Turing upper-bound area accumulator (zero `ν`-term work!). -/
def checkUpperStepsGains (a : ThetaAnchor) (den K : Nat) :
    Nat → Nat → F128 → List TuringStep → Option (Nat × F128)
  | xCur, _, acc, [] => some (xCur, acc)
  | xCur, gCur, acc, st :: rest =>
    if Nat.blt xCur st.xNext then do
      let θHi ← thetaExact128 a (F128.ofRat false st.xNext den)
      let uF := θHi.mul invPiF
      let uUpper : Int := uF.c + (uF.r : Int)
      let vMinus1 : Int := ((K + gCur : Nat) : Int)
      let diffF : F128 := ⟨(vMinus1 <<< BITS) - uUpper, 0⟩
      let widthF : F128 := F128.ofRat false (st.xNext - xCur) den
      let cellF := widthF.mul diffF
      if checkGainsOrder xCur st.xNext st.newGains then
        checkUpperStepsGains a den K st.xNext (gCur + st.newGains.length) (acc.add cellF) rest
      else none
    else none

private theorem checkUpperStepsGains_sound {a : ThetaAnchor} {den K aN : Nat}
    (ha : a.Valid) (hden : 0 < den) (h7 : 7 * den ≤ aN)
    (hbad : (K : ℝ) + 1 ≤ riemannZeta.N ((aN : ℝ) / den)) :
    ∀ (xCur gCur : Nat) (acc : F128) (steps : List TuringStep) (xEnd : Nat) (accEnd : F128) (loAcc : ℝ),
      aN ≤ xCur →
      riemannZeta.N ((aN : ℝ) / den) + (gCur : ℝ) ≤ riemannZeta.N ((xCur : ℝ) / den) →
      acc.Encloses loAcc →
      loAcc ≤ area ((aN : ℝ) / den) ((xCur : ℝ) / den) →
      (∀ st ∈ steps, ∀ g ∈ st.newGains,
        ∃ t ∈ Set.Ioo ((g.1 : ℝ) / den) ((g.2 : ℝ) / den),
          riemannZeta (1 / 2 + Complex.I * t) = 0) →
      checkUpperStepsGains a den K xCur gCur acc steps = some (xEnd, accEnd) →
      aN ≤ xEnd ∧ ∃ loEnd : ℝ, accEnd.Encloses loEnd ∧ loEnd ≤ area ((aN : ℝ) / den) ((xEnd : ℝ) / den)
  | xCur, _, acc, [], xEnd, accEnd, loAcc, hax, _, haccE, haccLe, _, h => by
    simp only [checkUpperStepsGains, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hax, loAcc, haccE, haccLe⟩
  | xCur, gCur, acc, st :: rest, xEnd, accEnd, loAcc, hax, hgain, haccE, haccLe, hW, h => by
    unfold checkUpperStepsGains at h; dsimp only at h
    split at h
    · rename_i hltb
      have hlt : xCur < st.xNext := Nat.blt_eq.mp hltb
      simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨θHi, hθHi, hrest⟩ := h
      split at hrest
      · rename_i hchain
        have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
        have h7a : (7 : ℝ) ≤ (aN : ℝ) / den := by rw [le_div_iff₀ hdenR]; exact_mod_cast h7
        have haxR : (aN : ℝ) / den ≤ (xCur : ℝ) / den :=
          div_le_div_of_nonneg_right (by exact_mod_cast hax) hdenR.le
        have h7x : (7 : ℝ) ≤ (xCur : ℝ) / den := h7a.trans haxR
        have hxnR : (xCur : ℝ) / den ≤ (st.xNext : ℝ) / den :=
          div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) hdenR.le
        have hxNextPos : 0 < (st.xNext : ℝ) / den := by linarith
        have hxNextE : (F128.ofRat false st.xNext den).Encloses ((st.xNext : ℝ) / den) := by
          simpa [sfrac_false_div] using F128.ofRat_encloses hden false (a := st.xNext)
        have huFE := F128.mul_encloses (thetaExact128_encloses ha hxNextPos hxNextE hθHi) invPiF_encloses
        set uF := θHi.mul invPiF
        set uUpper : Int := uF.c + (uF.r : Int)
        have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
        have hthetaBound : riemannSiegelTheta ((st.xNext : ℝ) / den) ≤ ((uUpper : ℝ) / (Q : Nat)) * Real.pi := by
          have hhi := (abs_le.mp huFE).2
          have h1 : riemannSiegelTheta ((st.xNext : ℝ) / den) / Real.pi ≤ (uUpper : ℝ) / (Q : Nat) := by
            rw [div_eq_mul_inv]
            have : (uUpper : ℝ) / (Q : Nat) = (uF.c : ℝ) / (Q : Nat) + (uF.r : ℝ) / (Q : Nat) := by
              simp [uUpper, add_div]
            linarith
          exact (div_le_iff₀ Real.pi_pos).mp h1
        have hNcur : ((K + 1 + gCur : ℤ) : ℝ) ≤ riemannZeta.N ((xCur : ℝ) / den) := by push_cast; linarith
        have hcell := WindowTuring.cell_lower q_pos h7x hxnR hNcur hthetaBound
        have hwidthE : (F128.ofRat false (st.xNext - xCur) den).Encloses
            ((st.xNext : ℝ) / den - (xCur : ℝ) / den) := by
          have hsub : sfrac false (st.xNext - xCur) den = (st.xNext : ℝ) / den - (xCur : ℝ) / den := by
            rw [sfrac_false_div, Nat.cast_sub hlt.le, sub_div]
          rw [← hsub]; exact F128.ofRat_encloses hden false (a := st.xNext - xCur)
        set vMinus1 : Int := ((K + gCur : Nat) : Int)
        have hdiffE : (⟨(vMinus1 <<< BITS) - uUpper, 0⟩ : F128).Encloses
            (((K + 1 + gCur : ℤ) : ℝ) - 1 - (uUpper : ℝ) / (Q : Nat)) := by
          unfold F128.Encloses; simp only [Nat.cast_zero]
          have heq : ((((vMinus1 <<< BITS) - uUpper : Int) : ℝ) / (Q : Nat)) =
              ((K + 1 + gCur : ℤ) : ℝ) - 1 - (uUpper : ℝ) / (Q : Nat) := by
            rw [int_shiftLeft_BITS_glue]
            simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_div]
            rw [mul_div_cancel_right₀ _ hQR.ne']
            simp only [vMinus1, Int.cast_add, Int.cast_natCast, Int.cast_one]; push_cast; ring
          rw [heq, sub_self, abs_zero, zero_div]
        set cellVal : ℝ := ((st.xNext : ℝ) / den - (xCur : ℝ) / den) *
            (((K + 1 + gCur : ℤ) : ℝ) - 1 - (uUpper : ℝ) / (Q : Nat))
        have hcellFE := F128.mul_encloses hwidthE hdiffE
        have haccNextLe : loAcc + cellVal ≤ area ((aN : ℝ) / den) ((st.xNext : ℝ) / den) := by
          rw [← WindowTuring.area_add (by linarith) haxR hxnR]; exact add_le_add haccLe hcell
        have hgainNext : riemannZeta.N ((aN : ℝ) / den) + ((gCur + st.newGains.length : Nat) : ℝ) ≤
            riemannZeta.N ((st.xNext : ℝ) / den) := by
          have hc := checkGainsOrder_sound hden xCur st.xNext st.newGains hchain (hW st List.mem_cons_self)
          push_cast; linarith
        exact checkUpperStepsGains_sound ha hden h7 hbad st.xNext (gCur + st.newGains.length)
          _ rest xEnd accEnd (loAcc + cellVal) (hax.trans hlt.le) hgainNext
          (F128.add_encloses haccE hcellFE) haccNextLe (fun s hs => hW s (List.mem_cons_of_mem _ hs)) hrest
      · cases hrest
    · cases h

/-- Oracle-agnostic reflected Turing upper bound: proves `riemannZeta.N (aN / den) ≤ K` up to
    `4 × 10¹⁰` using ANY certified zero source for `steps`. -/
def checkTuringUpperGains (a : ThetaAnchor) (den aN K : Nat) (steps : List TuringStep) : Bool :=
  if Nat.ble 1 den && Nat.blt (528 * den) aN then
    match checkUpperStepsGains a den K aN 0 F128.zero steps with
    | some (bN, acc) =>
      Nat.blt aN bN &&
      Nat.ble bN (40000000000 * den) &&
      decide (((10 : Int) <<< BITS) < acc.c - (acc.r : Int))
    | none => false
  else false

theorem checkTuringUpperGains_sound {a : ThetaAnchor} {den aN K : Nat} {steps : List TuringStep}
    (ha : a.Valid)
    (hW : ∀ st ∈ steps, ∀ g ∈ st.newGains,
      ∃ t ∈ Set.Ioo ((g.1 : ℝ) / den) ((g.2 : ℝ) / den),
        riemannZeta (1 / 2 + Complex.I * t) = 0)
    (hok : checkTuringUpperGains a den aN K steps = true) :
    riemannZeta.N ((aN : ℝ) / den) ≤ (K : ℝ) := by
  unfold checkTuringUpperGains at hok
  split at hok
  · rename_i hinit
    simp only [Bool.and_eq_true] at hinit
    have hden : 0 < den := Nat.le_of_ble_eq_true hinit.1
    have h528 : 528 * den < aN := Nat.blt_eq.mp hinit.2
    have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
    cases hst : checkUpperStepsGains a den K aN 0 F128.zero steps with
    | none => simp [hst] at hok
    | some res =>
      rcases res with ⟨bN, acc⟩
      simp only [hst, Bool.and_eq_true, decide_eq_true_eq] at hok
      have hab : aN < bN := Nat.blt_eq.mp hok.1.1
      have hb40 : bN ≤ 40000000000 * den := Nat.le_of_ble_eq_true hok.1.2
      have hgt10 : ((10 : Int) <<< BITS) < acc.c - (acc.r : Int) := hok.2
      have ha168 : 168 * Real.pi < (aN : ℝ) / den := by
        rw [lt_div_iff₀ hdenR]
        have hpi : 168 * Real.pi < 528 := by linarith [Real.pi_lt_d4]
        have h528R : (528 : ℝ) * den < aN := by exact_mod_cast h528
        nlinarith
      have habR : (aN : ℝ) / den < (bN : ℝ) / den :=
        div_lt_div_of_pos_right (by exact_mod_cast hab) hdenR
      have hbPos : 0 < (bN : ℝ) / den := by linarith [Real.pi_pos]
      have hbLe : (bN : ℝ) / den ≤ 40000000000 := by
        rw [div_le_iff₀ hdenR]; exact_mod_cast hb40
      apply WindowTuring.upper_prefix ha168 habR (WindowTuring.log_budget hbPos hbLe)
      intro hbad
      have h0 : area ((aN : ℝ) / den) ((aN : ℝ) / den) = 0 := by simp [WindowTuring.area]
      have ⟨_, loEnd, hloE, hloLe⟩ := checkUpperStepsGains_sound ha hden (by omega) hbad
        aN 0 F128.zero steps bN acc 0 le_rfl (by simp) F128.zero_encloses (by linarith) hW hst
      have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
      have h10Lt : (10 : ℝ) < loEnd := by
        have hlo := (abs_le.mp hloE).1
        have h10I : (10 : Int) * (Q : Nat) < acc.c - (acc.r : Int) := by
          rwa [← int_shiftLeft_BITS_glue 10]
        have h10R : (((10 : Int) * (Q : Nat) : Int) : ℝ) < ((acc.c - (acc.r : Int) : Int) : ℝ) := by
          exact_mod_cast h10I
        simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_sub, Int.cast_natCast] at h10R
        have hdiv : (10 : ℝ) < ((acc.c : ℝ) - (acc.r : ℝ)) / (Q : Nat) := (lt_div_iff₀ hQR).mpr h10R
        linarith [show ((acc.c : ℝ) - (acc.r : ℝ)) / (Q : Nat) =
          (acc.c : ℝ) / (Q : Nat) - (acc.r : ℝ) / (Q : Nat) by ring]
      linarith
  · cases hok

/-- Oracle-agnostic Turing lower-bound area accumulator (zero `ν`-term work!). -/
def checkLowerStepsGains (a : ThetaAnchor) (den K : Nat) :
    Nat → List TuringStep → Option (Nat × Nat × F128)
  | xCur, [] => some (xCur, 0, F128.zero)
  | xCur, st :: rest =>
    if Nat.blt xCur st.xNext then do
      let (xEnd, gAfter, accRest) ← checkLowerStepsGains a den K st.xNext rest
      if checkGainsOrder xCur st.xNext st.newGains then do
        let θLo ← thetaExact128 a (F128.ofRat false xCur den)
        let uF := θLo.mul invPiF
        let uLower : Int := uF.c - (uF.r : Int)
        let vMinus1 : Int := (K : Int) - 2 - (gAfter : Int)
        let diffF : F128 := ⟨(vMinus1 <<< BITS) - uLower, 0⟩
        let widthF : F128 := F128.ofRat false (st.xNext - xCur) den
        let cellF := widthF.mul diffF
        return (xEnd, gAfter + st.newGains.length, cellF.add accRest)
      else none
    else none

private theorem checkLowerStepsGains_sound {a : ThetaAnchor} {den K : Nat}
    (ha : a.Valid) (hden : 0 < den) :
    ∀ (xCur : Nat) (steps : List TuringStep) (xEnd gTot : Nat) (acc : F128),
      7 * den ≤ xCur →
      (∀ st ∈ steps, ∀ g ∈ st.newGains,
        ∃ t ∈ Set.Ioo ((g.1 : ℝ) / den) ((g.2 : ℝ) / den),
          riemannZeta (1 / 2 + Complex.I * t) = 0) →
      checkLowerStepsGains a den K xCur steps = some (xEnd, gTot, acc) →
      xCur ≤ xEnd ∧
      riemannZeta.N ((xCur : ℝ) / den) + (gTot : ℝ) ≤ riemannZeta.N ((xEnd : ℝ) / den) ∧
      (riemannZeta.N ((xEnd : ℝ) / den) ≤ (K : ℝ) - 1 →
        ∃ hiEnd : ℝ, acc.Encloses hiEnd ∧ area ((xCur : ℝ) / den) ((xEnd : ℝ) / den) ≤ hiEnd)
  | xCur, [], xEnd, gTot, acc, _, _, h => by
    simp only [checkLowerStepsGains, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    refine ⟨le_rfl, by simp, fun _ => ⟨0, F128.zero_encloses, by simp [WindowTuring.area]⟩⟩
  | xCur, st :: rest, xEnd, gTot, acc, h7x, hW, h => by
    unfold checkLowerStepsGains at h; dsimp only at h
    split at h
    · rename_i hltb
      have hlt : xCur < st.xNext := Nat.blt_eq.mp hltb
      simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨xEnd', gAfter, accRest⟩, hrec, hbranch⟩ := h
      split at hbranch
      · rename_i hchain
        simp only [Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hbranch
        obtain ⟨θLo, hθLo, rfl, rfl, rfl⟩ := hbranch
        obtain ⟨hNextEnd, hGainAfter, hAreaAfter⟩ :=
          checkLowerStepsGains_sound ha hden st.xNext rest xEnd' gAfter accRest (by omega)
            (fun s hs => hW s (List.mem_cons_of_mem _ hs)) hrec
        have hGainStep := checkGainsOrder_sound hden xCur st.xNext st.newGains hchain
          (hW st List.mem_cons_self)
        have hGainTot : riemannZeta.N ((xCur : ℝ) / den) + ((gAfter + st.newGains.length : Nat) : ℝ) ≤
            riemannZeta.N ((xEnd' : ℝ) / den) := by push_cast; linarith
        refine ⟨hlt.le.trans hNextEnd, hGainTot, fun hbad => ?_⟩
        obtain ⟨hiRest, hRestE, hRestLe⟩ := hAreaAfter hbad
        have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
        have h7xR : (7 : ℝ) ≤ (xCur : ℝ) / den := by rw [le_div_iff₀ hdenR]; exact_mod_cast h7x
        have hxnR : (xCur : ℝ) / den ≤ (st.xNext : ℝ) / den :=
          div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) hdenR.le
        have hxeR : (st.xNext : ℝ) / den ≤ (xEnd' : ℝ) / den :=
          div_le_div_of_nonneg_right (by exact_mod_cast hNextEnd) hdenR.le
        have hxCurPos : 0 < (xCur : ℝ) / den := by linarith
        have hxCurE : (F128.ofRat false xCur den).Encloses ((xCur : ℝ) / den) := by
          simpa [sfrac_false_div] using F128.ofRat_encloses hden false (a := xCur)
        have huFE := F128.mul_encloses (thetaExact128_encloses ha hxCurPos hxCurE hθLo) invPiF_encloses
        set uF := θLo.mul invPiF
        set uLower : Int := uF.c - (uF.r : Int)
        have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
        have hthetaBound : ((uLower : ℝ) / (Q : Nat)) * Real.pi ≤ riemannSiegelTheta ((xCur : ℝ) / den) := by
          have hlo := (abs_le.mp huFE).1
          have h1 : (uLower : ℝ) / (Q : Nat) ≤ riemannSiegelTheta ((xCur : ℝ) / den) / Real.pi := by
            have hdivP : riemannSiegelTheta ((xCur : ℝ) / den) / Real.pi =
                riemannSiegelTheta ((xCur : ℝ) / den) * Real.pi⁻¹ := div_eq_mul_inv _ _
            have hsubU : (uLower : ℝ) / (Q : Nat) = (uF.c : ℝ) / (Q : Nat) - (uF.r : ℝ) / (Q : Nat) := by
              simp only [uLower, Int.cast_sub, Int.cast_natCast, sub_div]
            linarith
          exact (le_div_iff₀ Real.pi_pos).mp h1
        have hNnext : riemannZeta.N ((st.xNext : ℝ) / den) ≤ (((K : ℤ) - 1 - (gAfter : ℤ) : ℤ) : ℝ) := by
          push_cast; linarith
        have hcell := WindowTuring.cell_upper q_pos h7xR hxnR hNnext hthetaBound
        have hwidthE : (F128.ofRat false (st.xNext - xCur) den).Encloses
            ((st.xNext : ℝ) / den - (xCur : ℝ) / den) := by
          have hsub : sfrac false (st.xNext - xCur) den = (st.xNext : ℝ) / den - (xCur : ℝ) / den := by
            rw [sfrac_false_div, Nat.cast_sub hlt.le, sub_div]
          rw [← hsub]; exact F128.ofRat_encloses hden false (a := st.xNext - xCur)
        set vMinus1 : Int := (K : Int) - 2 - (gAfter : Int)
        have hdiffE : (⟨(vMinus1 <<< BITS) - uLower, 0⟩ : F128).Encloses
            ((((K : ℤ) - 1 - (gAfter : ℤ) : ℤ) : ℝ) - 1 - (uLower : ℝ) / (Q : Nat)) := by
          unfold F128.Encloses; simp only [Nat.cast_zero]
          have heq : ((((vMinus1 <<< BITS) - uLower : Int) : ℝ) / (Q : Nat)) =
              (((K : ℤ) - 1 - (gAfter : ℤ) : ℤ) : ℝ) - 1 - (uLower : ℝ) / (Q : Nat) := by
            rw [int_shiftLeft_BITS_glue, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_div,
              mul_div_cancel_right₀ _ hQR.ne']
            simp only [vMinus1, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat, Int.cast_one]; ring
          rw [heq, sub_self, abs_zero, zero_div]
        set cellVal : ℝ := ((st.xNext : ℝ) / den - (xCur : ℝ) / den) *
            ((((K : ℤ) - 1 - (gAfter : ℤ) : ℤ) : ℝ) - 1 - (uLower : ℝ) / (Q : Nat))
        have hcellFE := F128.mul_encloses hwidthE hdiffE
        refine ⟨cellVal + hiRest, F128.add_encloses hcellFE hRestE, ?_⟩
        rw [← WindowTuring.area_add hxCurPos hxnR hxeR]
        exact add_le_add hcell hRestLe
      · cases hbranch
    · cases h

/-- Oracle-agnostic reflected Turing lower bound: proves `(K : ℝ) ≤ riemannZeta.N (bN / den)` up to
    `4 × 10¹⁰` using ANY certified zero source for `steps`. -/
def checkTuringLowerGains (a : ThetaAnchor) (den aN bN K : Nat) (steps : List TuringStep) : Bool :=
  if Nat.ble 1 den && Nat.blt (528 * den) aN then
    match checkLowerStepsGains a den K aN steps with
    | some (xEnd, _, acc) =>
      xEnd == bN &&
      Nat.blt aN bN &&
      Nat.ble bN (40000000000 * den) &&
      decide (acc.c + (acc.r : Int) < -((10 : Int) <<< BITS))
    | none => false
  else false

theorem checkTuringLowerGains_sound {a : ThetaAnchor} {den aN bN K : Nat} {steps : List TuringStep}
    (ha : a.Valid)
    (hW : ∀ st ∈ steps, ∀ g ∈ st.newGains,
      ∃ t ∈ Set.Ioo ((g.1 : ℝ) / den) ((g.2 : ℝ) / den),
        riemannZeta (1 / 2 + Complex.I * t) = 0)
    (hok : checkTuringLowerGains a den aN bN K steps = true) :
    (K : ℝ) ≤ riemannZeta.N ((bN : ℝ) / den) := by
  unfold checkTuringLowerGains at hok
  split at hok
  · rename_i hinit
    simp only [Bool.and_eq_true] at hinit
    have hden : 0 < den := Nat.le_of_ble_eq_true hinit.1
    have h528 : 528 * den < aN := Nat.blt_eq.mp hinit.2
    have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
    cases hst : checkLowerStepsGains a den K aN steps with
    | none => simp [hst] at hok
    | some res =>
      rcases res with ⟨xEnd, gTot, acc⟩
      simp only [hst, Bool.and_eq_true, decide_eq_true_eq] at hok
      have hxb : xEnd = bN := eq_of_beq hok.1.1.1
      subst hxb
      have hab : aN < xEnd := Nat.blt_eq.mp hok.1.1.2
      have hb40 : xEnd ≤ 40000000000 * den := Nat.le_of_ble_eq_true hok.1.2
      have hltNeg10 : acc.c + (acc.r : Int) < -((10 : Int) <<< BITS) := hok.2
      have ha168 : 168 * Real.pi < (aN : ℝ) / den := by
        rw [lt_div_iff₀ hdenR]
        have hpi : 168 * Real.pi < 528 := by linarith [Real.pi_lt_d4]
        have h528R : (528 : ℝ) * den < aN := by exact_mod_cast h528
        nlinarith
      have habR : (aN : ℝ) / den < (xEnd : ℝ) / den :=
        div_lt_div_of_pos_right (by exact_mod_cast hab) hdenR
      have hbPos : 0 < (xEnd : ℝ) / den := by linarith [Real.pi_pos]
      have hbLe : (xEnd : ℝ) / den ≤ 40000000000 := by
        rw [div_le_iff₀ hdenR]; exact_mod_cast hb40
      apply WindowTuring.lower_prefix ha168 habR (WindowTuring.log_budget hbPos hbLe)
      intro hbad
      obtain ⟨_, _, hArea⟩ := checkLowerStepsGains_sound ha hden aN steps xEnd gTot acc (by omega) hW hst
      obtain ⟨hiEnd, hhiE, hhiLe⟩ := hArea hbad
      have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
      have hLtNeg10 : hiEnd < -(10 : ℝ) := by
        have hhi := (abs_le.mp hhiE).2
        have h10I : acc.c + (acc.r : Int) < -((10 : Int) * (Q : Nat)) := by
          rwa [← int_shiftLeft_BITS_glue 10]
        have h10R : ((acc.c + (acc.r : Int) : Int) : ℝ) < ((-((10 : Int) * (Q : Nat)) : Int) : ℝ) := by
          exact_mod_cast h10I
        simp only [Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at h10R
        have hdiv : ((acc.c : ℝ) + (acc.r : ℝ)) / (Q : Nat) < -(10 : ℝ) :=
          (div_lt_iff₀ hQR).mpr (by linarith)
        linarith [show ((acc.c : ℝ) + (acc.r : ℝ)) / (Q : Nat) =
          (acc.c : ℝ) / (Q : Nat) + (acc.r : ℝ) / (Q : Nat) by ring]
      linarith
  · cases hok

/-- Check that every gain interval inside `steps` occurs in a certified sorted list `allGains`. -/
def checkStepsGainsSubseq (steps : List TuringStep) (allGains : List (Nat × Nat)) : Bool :=
  checkSubseqPairs (steps.flatMap TuringStep.newGains) allGains

theorem checkStepsGainsSubseq_sound {steps : List TuringStep} {allGains : List (Nat × Nat)}
    (hok : checkStepsGainsSubseq steps allGains = true) :
    ∀ st ∈ steps, ∀ g ∈ st.newGains, g ∈ allGains := by
  intro st hst g hg
  exact checkSubseqPairs_mem hok g (List.mem_flatMap.mpr ⟨st, hst, hg⟩)

/-- **Top-Height Turing Window Count Upper Bound**: combines oracle-agnostic Turing lower bound
    at `lo` and upper bound just above `hi` (`hi * den < hiUpN`) into `ZetaWindow.count lo hi ≤ m`! -/
theorem windowCount_le_of_turingGains
    {lo hi den loStartN hiUpN nLo m : Nat}
    {aLo aHi : ThetaAnchor} {stepsLo stepsHi : List TuringStep}
    (hden : 0 < den) (hLoHi : lo ≤ hi) (hHiLt : hi * den < hiUpN)
    (haLo : aLo.Valid) (haHi : aHi.Valid)
    (hWLo : ∀ st ∈ stepsLo, ∀ g ∈ st.newGains,
      ∃ t ∈ Set.Ioo ((g.1 : ℝ) / den) ((g.2 : ℝ) / den),
        riemannZeta (1 / 2 + Complex.I * t) = 0)
    (hWHi : ∀ st ∈ stepsHi, ∀ g ∈ st.newGains,
      ∃ t ∈ Set.Ioo ((g.1 : ℝ) / den) ((g.2 : ℝ) / den),
        riemannZeta (1 / 2 + Complex.I * t) = 0)
    (hLoOk : checkTuringLowerGains aLo den loStartN (lo * den) nLo stepsLo = true)
    (hHiOk : checkTuringUpperGains aHi den hiUpN (nLo + m) stepsHi = true) :
    ZetaWindow.count (lo : ℝ) (hi : ℝ) ≤ m := by
  have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
  have hLoEq : ((lo * den : Nat) : ℝ) / den = (lo : ℝ) := by
    rw [Nat.cast_mul, mul_div_cancel_right₀ _ hdenR.ne']
  have hLeft : (nLo : ℝ) ≤ riemannZeta.N (lo : ℝ) := by
    have h := checkTuringLowerGains_sound haLo hWLo hLoOk
    rwa [hLoEq] at h
  have hHiLtR : (hi : ℝ) < (hiUpN : ℝ) / den := by
    rw [lt_div_iff₀ hdenR]; exact_mod_cast hHiLt
  have hRight : ZetaWindow.count 0 (hi : ℝ) ≤ nLo + m := by
    exact_mod_cast (ZetaWindow.count_prefix_le_N hHiLtR).trans
      (checkTuringUpperGains_sound haHi hWHi hHiOk)
  exact ZetaWindow.window_bound (Nat.cast_nonneg lo) (by exact_mod_cast hLoHi) hLeft hRight

/-- Helper certifying any `ThetaAnchor` at arbitrary height `t ≤ 4 × 10¹⁰` from a smooth
    representation `u0 = 2^a * 3^b * (1 ± num / den)` via `log1p128`. -/
theorem thetaAnchor_valid_of_log1p
    {u0 a2 a3 D N num den : Nat} {neg : Bool} {d : F128}
    (hu0Pos : 0 < u0) (hdenPos : 0 < den)
    (h1pPos : 0 < 1 + sfrac neg num den)
    (hu0Eq : (u0 : ℝ) = ((2 : ℝ) ^ a2 * (3 : ℝ) ^ a3) * (1 + sfrac neg num den))
    (hd : log1p128 D N (F128.ofRat neg num den) = some d) :
    ({ u0 := F128.ofInt u0
       invU0 := F128.ofRat false 1 u0
       logU0 := ((log2F.smul a2).add (log3F.smul a3)).add d } : ThetaAnchor).Valid := by
  refine ⟨⟨(u0 : ℝ), by exact_mod_cast hu0Pos, by simpa using F128.ofInt_encloses u0, ?_, ?_⟩⟩
  · simpa [sfrac_false_div] using F128.ofRat_encloses hu0Pos false (a := 1)
  · have hdE := log1p128_encloses (F128.ofRat_encloses hdenPos neg (a := num)) hd
    have hbaseE := F128.add_encloses
      (by simpa using F128.smul_encloses a2 log2F_encloses)
      (by simpa using F128.smul_encloses a3 log3F_encloses)
    have hsumE := F128.add_encloses hbaseE hdE
    have hlogEq : ((a2 : ℝ) * Real.log 2 + (a3 : ℝ) * Real.log 3) +
        Real.log (1 + sfrac neg num den) = Real.log (u0 : ℝ) := by
      rw [hu0Eq, Real.log_mul (by positivity) h1pPos.ne',
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    rwa [hlogEq] at hsumE

/-! ### 3. Certified `F128` `expNeg128`, `gaussSinc128` & Reflected `SincEndpointCert` Verifier -/

/-- Compute `∑_{m=0}^{rem-1} x^m / m!` iteratively in `F128`. -/
def expTaylorAux128 (x : F128) : Nat → Nat → F128 → F128 → F128
  | 0, _, _, acc => acc
  | rem + 1, k, term, acc =>
    let nextTerm := (term.mul x).divNat (k + 1)
    expTaylorAux128 x rem (k + 1) nextTerm (acc.add nextTerm)

private theorem expTaylorAux128_encloses {x : F128} {xR : ℝ} (hx : x.Encloses xR) :
    ∀ (rem k : Nat) (term acc : F128) (accR : ℝ),
      term.Encloses (xR ^ k / (k.factorial : ℝ)) →
      acc.Encloses accR →
      (expTaylorAux128 x rem k term acc).Encloses
        (accR + ∑ j ∈ range rem, xR ^ (k + 1 + j) / ((k + 1 + j).factorial : ℝ))
  | 0, _, _, acc, accR, _, hacc => by
    change acc.Encloses (accR + 0); rwa [add_zero]
  | rem + 1, k, term, acc, accR, hterm, hacc => by
    unfold expTaylorAux128
    have hnextT : ((term.mul x).divNat (k + 1)).Encloses
        (xR ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
      have h1 := F128.divNat_encloses (Nat.succ_pos k) (F128.mul_encloses hterm hx)
      convert h1 using 1
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]; ring
    have hih := expTaylorAux128_encloses hx rem (k + 1) _ _
      (accR + xR ^ (k + 1) / ((k + 1).factorial : ℝ)) hnextT (F128.add_encloses hacc hnextT)
    convert hih using 1
    rw [Finset.sum_range_succ']
    have hsum : ∑ j ∈ range rem, xR ^ (k + 1 + (j + 1)) / ((k + 1 + (j + 1)).factorial : ℝ) =
        ∑ j ∈ range rem, xR ^ (k + 1 + 1 + j) / ((k + 1 + 1 + j).factorial : ℝ) :=
      Finset.sum_congr rfl fun j _ => by
        have hidx : k + 1 + (j + 1) = k + 1 + 1 + j := by omega
        rw [hidx]
    rw [hsum, Nat.add_zero]
    ring

/-- Repeated squaring `x ↦ x^(2^k)` in `F128`. -/
def pow2Square128 : Nat → F128 → F128
  | 0, x => x
  | k + 1, x => pow2Square128 k (x.mul x)

private theorem pow2Square128_encloses :
    ∀ (k : Nat) {x : F128} {xR : ℝ}, x.Encloses xR →
      (pow2Square128 k x).Encloses (xR ^ (2 ^ k))
  | 0, _, _, hx => by simpa [pow2Square128] using hx
  | k + 1, x, xR, hx => by
    unfold pow2Square128
    have hsq : (x.mul x).Encloses (xR ^ 2) := by rw [sq]; exact F128.mul_encloses hx hx
    have hih := pow2Square128_encloses k hsq
    convert hih using 1
    rw [← pow_mul, pow_succ']

/-- Certified `Real.exp (-y)` on `F128` for `|y| ≤ 64` via argument reduction `y / 128`,
    30-term Taylor series (`err < 2⁻¹³⁷ < 1/Q`), and 7 squarings! -/
def expNeg128 (y : F128) : Option F128 :=
  let x := (y.divPow2 7).neg
  if Nat.ble x.absBound (Q >>> 1) then
    let s := expTaylorAux128 x 29 0 (F128.ofInt 1) (F128.ofInt 1)
    some (pow2Square128 7 (s.addRad 1))
  else none

theorem expNeg128_encloses {y : F128} {yR : ℝ} (hy : y.Encloses yR) {out : F128}
    (h : expNeg128 y = some out) :
    out.Encloses (Real.exp (-yR)) := by
  unfold expNeg128 at h; dsimp only at h
  split at h
  · rename_i hle
    simp only [Option.some.injEq] at h; subst out
    set x := (y.divPow2 7).neg
    set xR : ℝ := -(yR / ((2 ^ 7 : Nat) : ℝ))
    have hxE : x.Encloses xR := F128.neg_encloses (F128.divPow2_encloses 7 hy)
    have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
    have hxHalf : |xR| ≤ 1 / 2 := by
      have h1 := F128.abs_le_absBound hxE
      have h2 : (x.absBound : ℝ) ≤ ((Q >>> 1 : Nat) : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hle
      have h3 : ((Q >>> 1 : Nat) : ℝ) / (Q : Nat) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hQR (by norm_num : (0 : ℝ) < 2)]
        have : (Q >>> 1) * 2 ≤ Q := by unfold Q BITS; decide
        exact_mod_cast this
      exact h1.trans ((div_le_div_of_nonneg_right h2 hQR.le).trans h3)
    have hsumE : (expTaylorAux128 x 29 0 (F128.ofInt 1) (F128.ofInt 1)).Encloses
        (∑ m ∈ range 30, xR ^ m / (m.factorial : ℝ)) := by
      have h1 := expTaylorAux128_encloses hxE 29 0 (F128.ofInt 1) (F128.ofInt 1) 1
        (by simpa using F128.ofInt_encloses 1) (by simpa using F128.ofInt_encloses 1)
      convert h1 using 1
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, zero_add]
      rw [add_comm]
      exact congrArg (1 + ·) (Finset.sum_congr rfl fun j _ => by rw [Nat.add_comm j 1])
    have hrem : |Real.exp xR - ∑ m ∈ range 30, xR ^ m / (m.factorial : ℝ)| ≤ ((1 : Nat) : ℝ) / (Q : Nat) := by
      have hb := Real.exp_bound (x := xR) (hxHalf.trans (by norm_num)) (n := 30) (by decide)
      have hpow : |xR| ^ 30 ≤ (1 / 2 : ℝ) ^ 30 := pow_le_pow_left₀ (abs_nonneg _) hxHalf 30
      have hnum : (1 / 2 : ℝ) ^ 30 * ((31 : ℝ) / ((Nat.factorial 30 : ℝ) * 30)) ≤ (1 : ℝ) / (Q : Nat) := by
        unfold Q BITS; norm_num [Nat.factorial]
      refine hb.trans ((mul_le_mul_of_nonneg_right hpow (by positivity)).trans ?_)
      simpa using hnum
    have hexpSmall : ((expTaylorAux128 x 29 0 (F128.ofInt 1) (F128.ofInt 1)).addRad 1).Encloses
        (Real.exp xR) :=
      F128.encloses_of_abs_le hsumE (by rw [abs_sub_comm]) hrem
    have hpowE := pow2Square128_encloses 7 hexpSmall
    convert hpowE using 1
    rw [← Real.exp_nat_mul]
    congr 1; dsimp only [xR]; push_cast; ring
  · cases h

/-- Certified `sincPi x = Real.sinc (π x)` on `F128`. -/
def sincPi128 (x : F128) : Option F128 :=
  if x.c == 0 && x.r == 0 then some (F128.ofInt 1)
  else do
    let z := piF.mul x
    let invZ ← z.inv
    let cs ← cosSin128 z
    return cs.2.mul invZ

theorem sincPi128_encloses {x : F128} {xR : ℝ} (hx : x.Encloses xR) {out : F128}
    (h : sincPi128 x = some out) :
    out.Encloses (sincPi xR) := by
  unfold sincPi128 at h
  split at h
  · rename_i h0
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    simp only [Option.some.injEq] at h; subst out
    unfold F128.Encloses at hx
    rw [h0.1, h0.2] at hx
    simp only [Int.cast_zero, Nat.cast_zero, zero_div, sub_zero, abs_nonpos_iff] at hx
    subst hx
    simpa [sincPi] using F128.ofInt_encloses 1
  · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨invZ, hinvZ, cs, hcs, rfl⟩ := h
    have hzE : (piF.mul x).Encloses (Real.pi * xR) := F128.mul_encloses piF_encloses hx
    have hne : Real.pi * xR ≠ 0 := F128.inv_ne_zero hzE hinvZ
    have hinvE := F128.inv_encloses hzE hinvZ
    have hcsE := cosSin128_encloses hzE hcs
    have hEq : sincPi xR = Real.sin (Real.pi * xR) * (Real.pi * xR)⁻¹ := by
      unfold sincPi Real.sinc; simp [hne, div_eq_mul_inv]
    rw [hEq]
    exact F128.mul_encloses hcsE.2 hinvE

/-- Certified `gaussSinc σ x = sinc(π x) · exp(-x² / (2 σ²))` on `F128`. -/
def gaussSinc128 (σ x : F128) : Option F128 := do
  let sp ← sincPi128 x
  let inv2Sig2 ← ((σ.mul σ).smul 2).invPos
  let e ← expNeg128 ((x.mul x).mul inv2Sig2)
  return sp.mul e

theorem gaussSinc128_encloses {σ x : F128} {σR xR : ℝ}
    (hσ : σ.Encloses σR) (hx : x.Encloses xR) {out : F128}
    (h : gaussSinc128 σ x = some out) :
    out.Encloses (gaussSinc σR xR) := by
  simp only [gaussSinc128, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨sp, hsp, inv2, hinv2, e, he, rfl⟩ := h
  have hspE := sincPi128_encloses hx hsp
  have hdenE : ((σ.mul σ).smul 2).Encloses (2 * σR ^ 2) := by
    have h1 := F128.smul_encloses 2 (F128.mul_encloses hσ hσ)
    convert h1 using 1; ring
  have hinvE := F128.invPos_encloses hdenE hinv2
  have hargE : ((x.mul x).mul inv2).Encloses (xR ^ 2 / (2 * σR ^ 2)) := by
    have h1 := F128.mul_encloses (F128.mul_encloses hx hx) hinvE
    convert h1 using 1; ring
  have heE := expNeg128_encloses hargE he
  have hneg : -(xR ^ 2) / (2 * σR ^ 2) = -(xR ^ 2 / (2 * σR ^ 2)) := by ring
  unfold gaussSinc; rw [hneg]
  exact F128.mul_encloses hspE heE

/-- Tuned Gaussian-windowed sinc narrowing tiers (`T ≤ 3.15 × 10¹⁰`, `ν ≤ 70,805`). -/
inductive SincTier where
  | t26
  | t32
  | t36
  deriving DecidableEq, Repr

def SincTier.Rs : SincTier → Nat
  | .t26 => 13
  | .t32 => 16
  | .t36 => 18

def SincTier.sigNum : SincTier → Nat
  | .t26 => 212
  | .t32 => 236
  | .t36 => 250

def SincTier.truncCapNum : SincTier → Nat
  | .t26 => 111
  | .t32 => 1
  | .t36 => 1

def SincTier.truncCapDen : SincTier → Nat
  | .t26 => 10000000
  | .t32 => 10000000
  | .t36 => 100000000

theorem SincTier.trunc_lt (tier : SincTier) {ν : Nat} (hν : ν ≤ 70805) :
    2 * Real.sqrt (ν : ℝ) *
      (sincAliasErr ((tier.sigNum : ℝ) / 100) (45 / 100) +
       sincTruncErr tier.Rs ((tier.sigNum : ℝ) / 100)) <
      (tier.truncCapNum : ℝ) / (tier.truncCapDen : ℝ) := by
  have hsq : Real.sqrt (ν : ℝ) ≤ Real.sqrt (70805 : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hν)
  have hnn : 0 ≤ sincAliasErr ((tier.sigNum : ℝ) / 100) (45 / 100) +
      sincTruncErr tier.Rs ((tier.sigNum : ℝ) / 100) := by
    unfold sincAliasErr sincTruncErr
    have hRs2 : (2 : ℝ) ≤ (tier.Rs : ℝ) := by cases tier <;> norm_num [SincTier.Rs]
    have hR1 : (0 : ℝ) < (tier.Rs : ℝ) - 1 := by linarith
    have hsig : (0 : ℝ) < (tier.sigNum : ℝ) / 100 := by cases tier <;> norm_num [SincTier.sigNum]
    have hden : 0 < 1 - Real.exp (-((tier.Rs : ℝ) - 1) / ((tier.sigNum : ℝ) / 100) ^ 2) := by
      have : Real.exp (-((tier.Rs : ℝ) - 1) / ((tier.sigNum : ℝ) / 100) ^ 2) < 1 :=
        Real.exp_lt_one_iff.mpr (by rw [neg_div]; exact neg_lt_zero.mpr (div_pos hR1 (by positivity)))
      linarith
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hle : 2 * Real.sqrt (ν : ℝ) *
      (sincAliasErr ((tier.sigNum : ℝ) / 100) (45 / 100) +
       sincTruncErr tier.Rs ((tier.sigNum : ℝ) / 100)) ≤
    2 * Real.sqrt (70805 : ℝ) *
      (sincAliasErr ((tier.sigNum : ℝ) / 100) (45 / 100) +
       sincTruncErr tier.Rs ((tier.sigNum : ℝ) / 100)) :=
    mul_le_mul_of_nonneg_right (by linarith) hnn
  cases tier with
  | t26 => exact hle.trans_lt (by simpa [SincTier.Rs, SincTier.sigNum, SincTier.truncCapNum, SincTier.truncCapDen] using sinc_budget_3e10_26pt_lt)
  | t32 => exact hle.trans_lt (by simpa [SincTier.Rs, SincTier.sigNum, SincTier.truncCapNum, SincTier.truncCapDen] using sinc_budget_3e10_32pt_lt)
  | t36 => exact hle.trans_lt (by simpa [SincTier.Rs, SincTier.sigNum, SincTier.truncCapNum, SincTier.truncCapDen] using sinc_budget_3e10_36pt_lt)

/-- Exact zero-radius `F128` embedding of a `B48`-biased Q48 value (`2^128 = 2^48 * 2^80`). -/
@[inline] def n48ToF128 (x : Nat) : F128 :=
  ⟨((x : Int) - (B48 : Int)) <<< (80 : Nat), 0⟩

private theorem Q_eq_pow128R : ((Q : Nat) : ℝ) = (2 : ℝ) ^ BITS := by
  rw [show Q = 2 ^ BITS from rfl, Nat.cast_pow, Nat.cast_ofNat]

private theorem Q_eq_Q48_mul_pow80 : ((Q : Nat) : ℝ) = Q48R * ((2 ^ 80 : Nat) : ℝ) := by
  rw [Q_eq_pow128R, Q48R_eq_pow48, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]

theorem n48ToF128_encloses (x : Nat) : (n48ToF128 x).Encloses (n48Val x) := by
  unfold F128.Encloses n48ToF128 n48Val B48R
  have hsh : ((x : Int) - (B48 : Int)) <<< (80 : Nat) = ((x : Int) - (B48 : Int)) * (2 : Int) ^ (80 : Nat) :=
    Int.shiftLeft_eq _ 80
  rw [hsh]
  simp only [Nat.cast_zero, zero_div, Int.cast_mul, Int.cast_sub, Int.cast_natCast,
    Int.cast_pow, Int.cast_ofNat]
  have hpow : ((Q : Nat) : ℝ) = Q48R * (2 : ℝ) ^ (80 : Nat) := by
    rw [Q_eq_Q48_mul_pow80, Nat.cast_pow, Nat.cast_ofNat]
  have h2_80 : (2 : ℝ) ^ (80 : Nat) ≠ 0 := pow_ne_zero 80 (by norm_num)
  rw [hpow, mul_div_mul_right _ _ h2_80, sub_self, abs_zero]

/-- Exact `F128` upper bound on `‖cn48Val z‖` via `|re| + |im|`. -/
@[inline] def cn48AbsBound128 (z : CN48) : Nat :=
  (n48ToF128 z.re).absBound + (n48ToF128 z.im).absBound

private theorem norm_cn48Val_le_absBound128 (z : CN48) :
    ‖cn48Val z‖ ≤ (cn48AbsBound128 z : ℝ) / (Q : Nat) := by
  have hre := F128.abs_le_absBound (n48ToF128_encloses z.re)
  have him := F128.abs_le_absBound (n48ToF128_encloses z.im)
  have h1 := Complex.norm_le_abs_re_add_abs_im (cn48Val z)
  rw [cn48Val_re, cn48Val_im] at h1
  unfold cn48AbsBound128; rw [Nat.cast_add, add_div]; linarith

/-- One-pass `F128` stencil checker returning `(maxEpsW128, sumAbsPhi128, sumNormS128, prodNorm128)`. -/
def checkSincStencil128Aux (σF uF : F128) :
    Nat → List CN48 → List Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat × Nat)
  | _, [], [], maxW, sumPhi, sumS, prodN => some (maxW, sumPhi, sumS, prodN)
  | kCur, s :: ss, w :: ws, maxW, sumPhi, sumS, prodN => do
    let gF ← gaussSinc128 σF (uF.sub (F128.ofInt kCur))
    let diffW := ((n48ToF128 w).sub gF).absBound
    let sB := cn48AbsBound128 s
    let wB := (n48ToF128 w).absBound
    let termProd := ((sB * wB) >>> BITS) + 1
    checkSincStencil128Aux σF uF (kCur + 1) ss ws
      (max maxW diffW) (sumPhi + gF.absBound) (sumS + sB) (prodN + termProd)
  | _, _, _, _, _, _, _ => none

private theorem checkSincStencil128Aux_spec {σF uF : F128} {σR uR : ℝ}
    (hσ : σF.Encloses σR) (hu : uF.Encloses uR) :
    ∀ (kCur : Nat) (ss : List CN48) (ws : List Nat) (maxW0 sumPhi0 sumS0 prodN0 : Nat)
      (maxW sumPhi sumS prodN : Nat),
      checkSincStencil128Aux σF uF kCur ss ws maxW0 sumPhi0 sumS0 prodN0 =
        some (maxW, sumPhi, sumS, prodN) →
      ss.length = ws.length ∧
      maxW0 ≤ maxW ∧
      (∀ (j : Nat) (hj : j < ws.length),
        |n48Val (ws[j]'hj) - gaussSinc σR (uR - ((kCur + j : Nat) : ℝ))| ≤ (maxW : ℝ) / (Q : Nat)) ∧
      (sumPhi0 : ℝ) / (Q : Nat) + (∑ j : Fin ss.length, |gaussSinc σR (uR - ((kCur + j.1 : Nat) : ℝ))|) ≤
        (sumPhi : ℝ) / (Q : Nat) ∧
      (sumS0 : ℝ) / (Q : Nat) + (∑ j : Fin ss.length, ‖cn48Val (ss[j.1]'j.2)‖) ≤
        (sumS : ℝ) / (Q : Nat) ∧
      (prodN0 : ℝ) / (Q : Nat) + listProdNorm ss ws ≤ (prodN : ℝ) / (Q : Nat)
  | _, [], [], maxW0, sumPhi0, sumS0, prodN0, maxW, sumPhi, sumS, prodN, h => by
    simp only [checkSincStencil128Aux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨rfl, le_rfl, fun j hj => by simp at hj, by simp, by simp, by simp [listProdNorm]⟩
  | _, [], _ :: _, _, _, _, _, _, _, _, _, h => by simp [checkSincStencil128Aux] at h
  | _, _ :: _, [], _, _, _, _, _, _, _, _, h => by simp [checkSincStencil128Aux] at h
  | kCur, s :: ss, w :: ws, maxW0, sumPhi0, sumS0, prodN0, maxW, sumPhi, sumS, prodN, h => by
    simp only [checkSincStencil128Aux, bind, Option.bind_eq_some_iff] at h
    obtain ⟨gF, hgF, hrec⟩ := h
    have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
    have hgE : gF.Encloses (gaussSinc σR (uR - (kCur : ℝ))) :=
      gaussSinc128_encloses hσ (by simpa using F128.sub_encloses hu (F128.ofInt_encloses kCur)) hgF
    have hdiffE := F128.sub_encloses (n48ToF128_encloses w) hgE
    have hdiffLe : |n48Val w - gaussSinc σR (uR - (kCur : ℝ))| ≤
        (((n48ToF128 w).sub gF).absBound : ℝ) / (Q : Nat) := F128.abs_le_absBound hdiffE
    have hphiLe : |gaussSinc σR (uR - (kCur : ℝ))| ≤ (gF.absBound : ℝ) / (Q : Nat) :=
      F128.abs_le_absBound hgE
    have hsLe : ‖cn48Val s‖ ≤ (cn48AbsBound128 s : ℝ) / (Q : Nat) := norm_cn48Val_le_absBound128 s
    have hwLe : |n48Val w| ≤ ((n48ToF128 w).absBound : ℝ) / (Q : Nat) :=
      F128.abs_le_absBound (n48ToF128_encloses w)
    have hprodTerm : ‖cn48Val s‖ * |n48Val w| ≤
        ((((cn48AbsBound128 s * (n48ToF128 w).absBound) >>> BITS) + 1 : Nat) : ℝ) / (Q : Nat) := by
      have hmul : ‖cn48Val s‖ * |n48Val w| ≤
          ((cn48AbsBound128 s : ℝ) * ((n48ToF128 w).absBound : ℝ)) / ((Q : Nat) : ℝ) ^ 2 := by
        rw [sq, ← div_mul_div_comm]
        exact mul_le_mul hsLe hwLe (abs_nonneg _) (by positivity)
      have hdiv : (cn48AbsBound128 s * (n48ToF128 w).absBound : Nat) <
          (((cn48AbsBound128 s * (n48ToF128 w).absBound) >>> BITS) + 1) * Q := by
        rw [Nat.shiftRight_eq_div_pow]; unfold Q BITS
        have := Nat.lt_div_mul_add (a := cn48AbsBound128 s * (n48ToF128 w).absBound) (b := 2 ^ 128) (by positivity)
        linarith
      have hdivR : ((cn48AbsBound128 s : ℝ) * ((n48ToF128 w).absBound : ℝ)) ≤
          ((((cn48AbsBound128 s * (n48ToF128 w).absBound) >>> BITS) + 1 : Nat) : ℝ) * (Q : Nat) := by
        exact_mod_cast hdiv.le
      refine hmul.trans ?_
      rw [div_le_div_iff₀ (by positivity) hQR]
      nlinarith
    obtain ⟨hlen, hmaxGe, hW, hPhi, hS, hP⟩ := checkSincStencil128Aux_spec hσ hu
      (kCur + 1) ss ws _ _ _ _ maxW sumPhi sumS prodN hrec
    refine ⟨by simp [hlen], le_trans (le_max_left _ _) hmaxGe, ?_, ?_, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.add_zero]
        have h1 : (((n48ToF128 w).sub gF).absBound : ℝ) ≤ (maxW : ℝ) := by
          exact_mod_cast le_trans (le_max_right _ _) hmaxGe
        exact hdiffLe.trans (div_le_div_of_nonneg_right h1 hQR.le)
      | succ j' =>
        simp only [List.getElem_cons_succ, show kCur + (j' + 1) = kCur + 1 + j' by omega]
        exact hW j' (by simp at hj; omega)
    · simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, show ∀ j : Fin ss.length, kCur + (j.1 + 1) = kCur + 1 + j.1 by intro j; omega]
      rw [Nat.cast_add, add_div] at hPhi; linarith
    · simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      rw [Nat.cast_add, add_div] at hS; linarith
    · simp only [listProdNorm]
      rw [Nat.cast_add, add_div] at hP; linarith

/-- Pure-`Nat` budget & guard check for one sinc endpoint (keeps `F128` terms out of budget `isDefEq`). -/
def checkSincBudget128 (Rs truncCapNum truncCapDen epsGrid48 maxW sumPhi sumS prodN
    epsRot128 epsCorr128 errRS128 sHatB rotB corrB errBound48 : Nat) : Bool :=
  if !(Nat.ble (prodN + ((2 * Rs) <<< 80)) (2000 * Q) &&
       Nat.ble sHatB (1000 * Q) &&
       Nat.ble (rotB * 20) (21 * Q) &&
       Nat.ble corrB (10 * Q)) then false
  else
    let tGrid := ((2 * epsGrid48 * sumPhi) >>> 48) + 2
    let tW := ((2 * maxW * sumS) >>> BITS) + 2
    let tArith := (8 * Rs + 4) <<< 80
    let tTrunc := (2 * truncCapNum * Q) / truncCapDen + 1
    let tRot := ((2 * epsRot128 * sHatB) >>> BITS) + 2
    let tRS := epsCorr128 + errRS128
    Nat.ble (tGrid + tW + tArith + tTrunc + tRot + tRS) (errBound48 <<< 80)

/-- Pure-`Nat` structural & index guards for `checkSincEndpointCert128`. -/
def checkSincEndpointGuards128 (Rs ν hNum den uFloor mStart t0Num tShift pNum sLen wLen : Nat) : Bool :=
  if !(Nat.ble 1 ν) then false
  else if !(Nat.ble ν 70805) then false
  else if !(Nat.ble 1 hNum) then false
  else if !(Nat.ble 1 den) then false
  else if !(Nat.ble (Rs - 1) uFloor) then false
  else if !(mStart == uFloor + 1 - Rs) then false
  else if !(sLen == 2 * Rs) then false
  else if !(wLen == 2 * Rs) then false
  else if !(Nat.ble (t0Num * den) (pNum <<< tShift)) then false
  else if !(Nat.ble (uFloor * (hNum * den)) ((pNum <<< tShift) - t0Num * den)) then false
  else Nat.blt ((pNum <<< tShift) - t0Num * den) ((uFloor + 1) * (hNum * den))

/-- Pure-`Int`/`Nat` Nyquist margin check `(log ν / 2) * h / (2π) ≤ 1/20` (no `decide` / `Q / 20`). -/
def checkNyq128 (logNu : F128) (hNum tShift : Nat) : Bool :=
  let hF := F128.ofRat false hNum (1 <<< tShift)
  let nyqF := ((logNu.divPow2 1).mul hF).mul invTwoPiF
  match nyqF.c + (nyqF.r : Int) with
  | Int.ofNat n => Nat.ble (n * 20) Q
  | Int.negSucc _ => true

/-- Final rotation/correction/budget/sign step of `checkSincEndpointCert128`. -/
def checkSincFinal128 (Rs truncCapNum truncCapDen ν epsGrid48 maxW sumPhi sumS prodN errRS128 : Nat)
    (tNegQuarter corrPsi : F128) (cs : C128)
    (sGrid : List CN48) (wGrid : List Nat) (rot : CN48) (corrTerm errBound48 : Nat) (wantNeg : Bool) : Bool :=
  let termCorr := tNegQuarter.mul corrPsi
  let corrF := if ν % 2 == 0 then termCorr.neg else termCorr
  let epsRot128 := ((n48ToF128 rot.re).sub cs.1).absBound +
                   ((n48ToF128 rot.im).sub cs.2).absBound
  let epsCorr128 := ((n48ToF128 corrTerm).sub corrF).absBound
  let sHatB := cn48AbsBound128 (evalSincSum48 sGrid wGrid)
  let rotB := Q + epsRot128
  let corrB := (n48ToF128 corrTerm).absBound
  if !checkSincBudget128 Rs truncCapNum truncCapDen epsGrid48 maxW sumPhi sumS prodN
      epsRot128 epsCorr128 errRS128 sHatB rotB corrB errBound48 then false
  else checkSincEndpoint48 sGrid wGrid rot corrTerm errBound48 wantNeg

private theorem checkSincFinal128_split
    {Rs truncCapNum truncCapDen ν epsGrid48 maxW sumPhi sumS prodN errRS128 : Nat}
    {tNegQuarter corrPsi : F128} {cs : C128}
    {sGrid : List CN48} {wGrid : List Nat} {rot : CN48} {corrTerm errBound48 : Nat} {wantNeg : Bool}
    (hok : checkSincFinal128 Rs truncCapNum truncCapDen ν epsGrid48 maxW sumPhi sumS prodN errRS128
      tNegQuarter corrPsi cs sGrid wGrid rot corrTerm errBound48 wantNeg = true) :
    let corrF := if ν % 2 == 0 then (tNegQuarter.mul corrPsi).neg else tNegQuarter.mul corrPsi
    let epsRot := ((n48ToF128 rot.re).sub cs.1).absBound + ((n48ToF128 rot.im).sub cs.2).absBound
    checkSincBudget128 Rs truncCapNum truncCapDen epsGrid48 maxW sumPhi sumS prodN
      epsRot
      ((n48ToF128 corrTerm).sub corrF).absBound errRS128
      (cn48AbsBound128 (evalSincSum48 sGrid wGrid)) (Q + epsRot) (n48ToF128 corrTerm).absBound
      errBound48 = true ∧
    checkSincEndpoint48 sGrid wGrid rot corrTerm errBound48 wantNeg = true := by
  intro corrF epsRot
  unfold checkSincFinal128 at hok
  dsimp only at hok
  cases hBud : checkSincBudget128 Rs truncCapNum truncCapDen epsGrid48 maxW sumPhi sumS prodN
      epsRot
      ((n48ToF128 corrTerm).sub corrF).absBound errRS128
      (cn48AbsBound128 (evalSincSum48 sGrid wGrid)) (Q + epsRot) (n48ToF128 corrTerm).absBound
      errBound48 with
  | false => rw [hBud] at hok; cases hok
  | true => rw [hBud] at hok; exact ⟨rfl, hok⟩

/-- Single-`decide` reflected `SincEndpointCert` verifier on `F128`, certifying all 5 error sources
    and calling `OSFFTSincNarrow.checkSincEndpoint48`. -/
def checkSincEndpointCert128 (a : ThetaAnchor) (logNu : F128) (ν : Nat) (tier : SincTier)
    (t0Num hNum tShift den pNum uFloor mStart epsGrid48 : Nat)
    (sGrid : List CN48) (wGrid : List Nat) (rot : CN48) (corrTerm errBound48 : Nat)
    (wantNeg : Bool) : Bool :=
  if !checkSincEndpointGuards128 tier.Rs ν hNum den uFloor mStart t0Num tShift pNum sGrid.length wGrid.length then false
  else if !checkNyq128 logNu hNum tShift then false
  else
    let t0Den := t0Num * den
    let pSh := pNum <<< tShift
    let hDen := hNum * den
    let tF := F128.ofRat false pNum den
    let uF := F128.ofRat false (pSh - t0Den) hDen
    let σF := F128.ofRat false tier.sigNum 100
    match computeRSGeom tF with
    | none => false
    | some g =>
      if !(g.ν == ν) then false
      else match thetaApprox128 a tF with
      | none => false
      | some θF =>
        match correction128 g.p with
        | none => false
        | some corrPsi =>
          match checkSincStencil128Aux σF uF mStart sGrid wGrid 0 0 0 0 with
          | none => false
          | some (maxW, sumPhi, sumS, prodN) =>
            match cosSin128 (θF.sub ((logNu.divPow2 1).mul tF)) with
            | none => false
            | some cs =>
              checkSincFinal128 tier.Rs tier.truncCapNum tier.truncCapDen ν epsGrid48 maxW sumPhi sumS prodN
                g.errBound g.tNegQuarter corrPsi cs sGrid wGrid rot corrTerm errBound48 wantNeg

/-- Bundle of endpoint parameters for one reflected sinc-narrowed bracket `(pLo/den, pHi/den)`. -/
structure SincBracketData where
  tier : SincTier
  pLo : Nat
  pHi : Nat
  uFloorLo : Nat
  uFloorHi : Nat
  mStartLo : Nat
  mStartHi : Nat
  sGridLo : List CN48
  sGridHi : List CN48
  wLo : List Nat
  wHi : List Nat
  rotLo : CN48
  rotHi : CN48
  corrLo : Nat
  corrHi : Nat
  errBound48 : Nat
  initNeg : Bool
  deriving Repr

/-- Check one full sinc-narrowed bracket `(b.pLo / den, b.pHi / den)` with all 5 error sources
    certified on `F128` + `OSFFTSincNarrow.checkSincEndpoint48`. -/
def checkSincBracketCert128 (a : ThetaAnchor) (logNu : F128) (ν t0Num hNum tShift den epsGrid48 : Nat)
    (b : SincBracketData) : Bool :=
  Nat.ble b.pLo b.pHi &&
  checkSincEndpointCert128 a logNu ν b.tier t0Num hNum tShift den b.pLo b.uFloorLo b.mStartLo
    epsGrid48 b.sGridLo b.wLo b.rotLo b.corrLo b.errBound48 b.initNeg &&
  checkSincEndpointCert128 a logNu ν b.tier t0Num hNum tShift den b.pHi b.uFloorHi b.mStartHi
    epsGrid48 b.sGridHi b.wHi b.rotHi b.corrHi b.errBound48 (!b.initNeg)

private theorem sum_stencilSet_eq_fin_glue (Rs : ℕ) (u : ℝ) (f : ℤ → ℝ) :
    ∑ k ∈ stencilSet Rs u, f k = ∑ j : Fin (2 * Rs), f (stencilIdx Rs u j.1) := by
  symm
  refine Finset.sum_nbij (fun j : Fin (2 * Rs) => stencilIdx Rs u j.1) ?_ ?_ ?_ ?_
  · intro j _
    simp only [stencilSet, stencilIdx, Finset.mem_Icc]
    have hj : (j.1 : ℤ) < (2 * Rs : ℕ) := by exact_mod_cast j.2
    push_cast at hj; omega
  · intro j₁ _ j₂ _ h; simp only [stencilIdx] at h; exact Fin.ext (by omega)
  · intro k hk
    simp only [stencilSet, Finset.mem_coe, Finset.mem_Icc] at hk
    have hlt : (k - (⌊u⌋ - (Rs : ℤ) + 1)).toNat < 2 * Rs := by omega
    refine ⟨⟨(k - (⌊u⌋ - (Rs : ℤ) + 1)).toNat, hlt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    simp only [stencilIdx]; omega
  · intro _ _; rfl

private theorem eq_true_of_not_neg {b : Bool} (h : ¬((!b) = true)) : b = true := by
  cases b
  · exact absurd rfl h
  · rfl

private theorem mul_div_shift_bound (a b s : Nat) :
    ((a : ℝ) * (b : ℝ)) / ((2 : ℝ) ^ s) ≤ ((((a * b) >>> s) + 2 : Nat) : ℝ) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ s := pow_pos (by norm_num : (0 : ℝ) < 2) s
  rw [div_le_iff₀ hpos]
  have hlt : a * b < (((a * b) >>> s) + 1) * 2 ^ s := by
    rw [Nat.shiftRight_eq_div_pow]
    have := Nat.lt_div_mul_add (a := a * b) (b := 2 ^ s) (Nat.pow_pos (by decide))
    linarith
  have hle : a * b ≤ (((a * b) >>> s) + 2) * 2 ^ s := by
    calc a * b ≤ (((a * b) >>> s) + 1) * 2 ^ s := hlt.le
      _ ≤ (((a * b) >>> s) + 2) * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
  have hleR := Nat.cast_le (α := ℝ).mpr hle
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hleR

private theorem checkSincBudget128_sound
    {Rs truncCapNum truncCapDen epsGrid48 maxW sumPhi sumS prodN
      epsRot128 epsCorr128 errRS128 sHatB rotB corrB errBound48 : Nat}
    {prodR sHatR rotR corrR sumPhiR sumSR errRSR : ℝ}
    (hdPos : 0 < truncCapDen)
    (hProd0 : prodR ≤ (prodN : ℝ) / (Q : Nat))
    (hsHat0 : sHatR ≤ (sHatB : ℝ) / (Q : Nat))
    (hRot0 : rotR ≤ (rotB : ℝ) / (Q : Nat))
    (hCorr0 : corrR ≤ (corrB : ℝ) / (Q : Nat))
    (hSumPhi : sumPhiR ≤ (sumPhi : ℝ) / (Q : Nat))
    (hSumS : sumSR ≤ (sumS : ℝ) / (Q : Nat))
    (hErrRS : errRSR ≤ (errRS128 : ℝ) / (Q : Nat))
    (hok : checkSincBudget128 Rs truncCapNum truncCapDen epsGrid48 maxW sumPhi sumS prodN
      epsRot128 epsCorr128 errRS128 sHatB rotB corrB errBound48 = true) :
    prodR + ((2 * Rs : ℕ) : ℝ) / Q48R ≤ 2000 ∧
    sHatR ≤ 1000 ∧ rotR ≤ 1.05 ∧ corrR ≤ 10 ∧
    2 * ((epsGrid48 : ℝ) / Q48R) * sumPhiR +
      (2 * (((maxW : ℝ) / (Q : Nat)) * sumSR + (4 * (Rs : ℝ)) / Q48R) + 4 / Q48R) +
      2 * ((truncCapNum : ℝ) / (truncCapDen : ℝ)) +
      2 * ((epsRot128 : ℝ) / (Q : Nat)) * sHatR +
      (((epsCorr128 : ℝ) / (Q : Nat)) + errRSR) ≤ (errBound48 : ℝ) / Q48R := by
  unfold checkSincBudget128 at hok
  split at hok
  · cases hok
  rename_i hGuards
  have hGuards' := eq_true_of_not_neg hGuards
  simp only [Bool.and_eq_true] at hGuards'
  rcases hGuards' with ⟨⟨⟨hProdB, hsHatB⟩, hRotB⟩, hCorrB⟩
  set tGrid : Nat := ((2 * epsGrid48 * sumPhi) >>> 48) + 2
  set tW : Nat := ((2 * maxW * sumS) >>> BITS) + 2
  set tArith : Nat := (8 * Rs + 4) <<< 80
  set tTrunc : Nat := (2 * truncCapNum * Q) / truncCapDen + 1
  set tRot : Nat := ((2 * epsRot128 * sHatB) >>> BITS) + 2
  set tRS : Nat := epsCorr128 + errRS128
  have hBudB : tGrid + tW + tArith + tTrunc + tRot + tRS ≤ errBound48 <<< 80 :=
    Nat.le_of_ble_eq_true hok
  have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
  have h2_80_ne : ((2 ^ 80 : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide : 0 < 2)).ne'
  have hQpow := Q_eq_Q48_mul_pow80
  have hProdBd : prodR + ((2 * Rs : ℕ) : ℝ) / Q48R ≤ 2000 := by
    have h1 : ((prodN + ((2 * Rs) <<< 80) : Nat) : ℝ) ≤ ((2000 * Q : Nat) : ℝ) := by
      exact_mod_cast Nat.le_of_ble_eq_true hProdB
    have h2 : ((2 * Rs : ℕ) : ℝ) / Q48R = (((2 * Rs) <<< 80 : Nat) : ℝ) / (Q : Nat) := by
      rw [Nat.shiftLeft_eq, Nat.cast_mul (2 * Rs) (2 ^ 80), hQpow, mul_div_mul_right _ _ h2_80_ne]
    rw [h2]
    have h3 : ((prodN : ℝ) + (((2 * Rs) <<< 80 : Nat) : ℝ)) / (Q : Nat) ≤ 2000 := by
      rw [div_le_iff₀ hQR]
      rw [Nat.cast_add, Nat.cast_mul 2000 Q] at h1
      simpa only [Nat.cast_ofNat] using h1
    rw [add_div] at h3; linarith only [hProd0, h3]
  have hsHatBd : sHatR ≤ 1000 := by
    have h1 : (sHatB : ℝ) ≤ (1000 : ℝ) * (Q : Nat) := by
      have := Nat.cast_le (α := ℝ).mpr (Nat.le_of_ble_eq_true hsHatB)
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using this
    exact hsHat0.trans ((div_le_iff₀ hQR).mpr h1)
  have hRotBd : rotR ≤ 1.05 := by
    have h1 : (rotB : ℝ) * 20 ≤ 21 * (Q : Nat) := by
      have := Nat.cast_le (α := ℝ).mpr (Nat.le_of_ble_eq_true hRotB)
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using this
    refine hRot0.trans ?_; rw [div_le_iff₀ hQR]
    have h2 := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 1 / 20)
    have hL : (rotB : ℝ) * 20 * (1 / 20) = (rotB : ℝ) := by ring
    have hR : 21 * ((Q : Nat) : ℝ) * (1 / 20) = 1.05 * ((Q : Nat) : ℝ) := by ring
    rw [hL, hR] at h2; exact h2
  have hCorrBd : corrR ≤ 10 := by
    have h1 : (corrB : ℝ) ≤ 10 * (Q : Nat) := by
      have := Nat.cast_le (α := ℝ).mpr (Nat.le_of_ble_eq_true hCorrB)
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using this
    exact hCorr0.trans ((div_le_iff₀ hQR).mpr h1)
  have hTerm1 : 2 * ((epsGrid48 : ℝ) / Q48R) * sumPhiR ≤ (tGrid : ℝ) / (Q : Nat) := by
    have h1 := mul_le_mul_of_nonneg_left hSumPhi
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (div_nonneg (Nat.cast_nonneg epsGrid48) Q48R_pos.le))
    have h2 := mul_div_shift_bound (2 * epsGrid48) sumPhi 48
    refine h1.trans ?_
    rw [Q48R_eq_pow48, show 2 * ((epsGrid48 : ℝ) / (2 : ℝ) ^ 48) * ((sumPhi : ℝ) / (Q : Nat)) =
      (((2 * epsGrid48 : Nat) : ℝ) * (sumPhi : ℝ) / (2 : ℝ) ^ 48) / (Q : Nat) by
        rw [Nat.cast_mul, Nat.cast_ofNat]; ring]
    exact div_le_div_of_nonneg_right h2 hQR.le
  have hTerm2 : 2 * (((maxW : ℝ) / (Q : Nat)) * sumSR) ≤ (tW : ℝ) / (Q : Nat) := by
    have h1 := mul_le_mul_of_nonneg_left hSumS
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (div_nonneg (Nat.cast_nonneg maxW) hQR.le))
    have h1' : 2 * (((maxW : ℝ) / (Q : Nat)) * sumSR) ≤ 2 * ((maxW : ℝ) / (Q : Nat)) * ((sumS : ℝ) / (Q : Nat)) := by
      rw [← mul_assoc]; exact h1
    have h2 := mul_div_shift_bound (2 * maxW) sumS BITS
    refine h1'.trans ?_
    rw [show 2 * ((maxW : ℝ) / (Q : Nat)) * ((sumS : ℝ) / (Q : Nat)) =
      (((2 * maxW : Nat) : ℝ) * (sumS : ℝ) / (2 : ℝ) ^ BITS) / (Q : Nat) by
        rw [← Q_eq_pow128R, Nat.cast_mul, Nat.cast_ofNat]; ring]
    exact div_le_div_of_nonneg_right h2 hQR.le
  have hTerm3 : 2 * ((4 * (Rs : ℝ)) / Q48R) + 4 / Q48R = (tArith : ℝ) / (Q : Nat) := by
    dsimp only [tArith]
    rw [Nat.shiftLeft_eq, Nat.cast_mul (8 * Rs + 4) (2 ^ 80), hQpow, mul_div_mul_right _ _ h2_80_ne]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hTerm4 : 2 * ((truncCapNum : ℝ) / (truncCapDen : ℝ)) ≤ (tTrunc : ℝ) / (Q : Nat) := by
    have hlt := Nat.lt_div_mul_add (a := 2 * truncCapNum * Q) (b := truncCapDen) hdPos
    have hleN : 2 * truncCapNum * Q ≤ tTrunc * truncCapDen := by
      dsimp only [tTrunc]; rw [Nat.add_mul, Nat.one_mul]; exact hlt.le
    have hltR := Nat.cast_le (α := ℝ).mpr hleN
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hltR
    rw [← mul_div_assoc, div_le_div_iff₀ (by exact_mod_cast hdPos) hQR]
    linarith only [hltR]
  have hTerm5 : 2 * ((epsRot128 : ℝ) / (Q : Nat)) * sHatR ≤ (tRot : ℝ) / (Q : Nat) := by
    have h1 := mul_le_mul_of_nonneg_left hsHat0
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (div_nonneg (Nat.cast_nonneg epsRot128) hQR.le))
    have h2 := mul_div_shift_bound (2 * epsRot128) sHatB BITS
    refine h1.trans ?_
    rw [show 2 * ((epsRot128 : ℝ) / (Q : Nat)) * ((sHatB : ℝ) / (Q : Nat)) =
      (((2 * epsRot128 : Nat) : ℝ) * (sHatB : ℝ) / (2 : ℝ) ^ BITS) / (Q : Nat) by
        rw [← Q_eq_pow128R, Nat.cast_mul, Nat.cast_ofNat]; ring]
    exact div_le_div_of_nonneg_right h2 hQR.le
  have hTerm6 : (epsCorr128 : ℝ) / (Q : Nat) + errRSR ≤ (tRS : ℝ) / (Q : Nat) := by
    have hsp : (tRS : ℝ) / (Q : Nat) = (epsCorr128 : ℝ) / (Q : Nat) + (errRS128 : ℝ) / (Q : Nat) := by
      dsimp only [tRS]; rw [Nat.cast_add, add_div]
    linarith only [hErrRS, hsp]
  have hBudR : ((tGrid + tW + tArith + tTrunc + tRot + tRS : Nat) : ℝ) / (Q : Nat) ≤ (errBound48 : ℝ) / Q48R := by
    have hE : (errBound48 : ℝ) / Q48R = ((errBound48 <<< 80 : Nat) : ℝ) / (Q : Nat) := by
      rw [Nat.shiftLeft_eq, Nat.cast_mul errBound48 (2 ^ 80), hQpow, mul_div_mul_right _ _ h2_80_ne]
    rw [hE]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hBudB) hQR.le
  have hBudSplit : ((tGrid + tW + tArith + tTrunc + tRot + tRS : Nat) : ℝ) / (Q : Nat) =
      (tGrid : ℝ) / (Q : Nat) + (tW : ℝ) / (Q : Nat) + (tArith : ℝ) / (Q : Nat) +
      (tTrunc : ℝ) / (Q : Nat) + (tRot : ℝ) / (Q : Nat) + (tRS : ℝ) / (Q : Nat) := by
    simp only [Nat.cast_add, add_div]
  exact ⟨hProdBd, hsHatBd, hRotBd, hCorrBd,
    by linarith only [hTerm1, hTerm2, hTerm3, hTerm4, hTerm5, hTerm6, hBudR, hBudSplit]⟩

private theorem checkSincEndpointGuards128_sound
    {Rs ν hNum den uFloor mStart t0Num tShift pNum sLen wLen : Nat}
    (hok : checkSincEndpointGuards128 Rs ν hNum den uFloor mStart t0Num tShift pNum sLen wLen = true) :
    1 ≤ ν ∧ ν ≤ 70805 ∧ 1 ≤ hNum ∧ 0 < den ∧ Rs - 1 ≤ uFloor ∧ mStart = uFloor + 1 - Rs ∧
    sLen = 2 * Rs ∧ wLen = 2 * Rs ∧ t0Num * den ≤ pNum <<< tShift ∧
    uFloor * (hNum * den) ≤ (pNum <<< tShift) - t0Num * den ∧
    (pNum <<< tShift) - t0Num * den < (uFloor + 1) * (hNum * den) := by
  unfold checkSincEndpointGuards128 at hok
  split at hok; · cases hok
  rename_i h1
  split at hok; · cases hok
  rename_i h2
  split at hok; · cases hok
  rename_i h3
  split at hok; · cases hok
  rename_i h4
  split at hok; · cases hok
  rename_i h5
  split at hok; · cases hok
  rename_i h6
  split at hok; · cases hok
  rename_i h7
  split at hok; · cases hok
  rename_i h8
  split at hok; · cases hok
  rename_i h9
  split at hok; · cases hok
  rename_i h10
  exact ⟨Nat.le_of_ble_eq_true (eq_true_of_not_neg h1),
    Nat.le_of_ble_eq_true (eq_true_of_not_neg h2),
    Nat.le_of_ble_eq_true (eq_true_of_not_neg h3),
    Nat.le_of_ble_eq_true (eq_true_of_not_neg h4),
    Nat.le_of_ble_eq_true (eq_true_of_not_neg h5),
    beq_iff_eq.mp (eq_true_of_not_neg h6),
    beq_iff_eq.mp (eq_true_of_not_neg h7),
    beq_iff_eq.mp (eq_true_of_not_neg h8),
    Nat.le_of_ble_eq_true (eq_true_of_not_neg h9),
    Nat.le_of_ble_eq_true (eq_true_of_not_neg h10),
    Nat.blt_eq.mp hok⟩

private theorem checkNyq128_sound {logNu : F128} {ν hNum tShift : Nat}
    (hlogNu : logNu.Encloses (Real.log (ν : ℝ)))
    (hok : checkNyq128 logNu hNum tShift = true) :
    (Real.log (ν : ℝ) / 2) * ((hNum : ℝ) / ((2 ^ tShift : Nat) : ℝ)) / (2 * Real.pi) + 45 / 100 ≤ 1 / 2 := by
  unfold checkNyq128 at hok; dsimp only at hok
  set nyqF := ((logNu.divPow2 1).mul (F128.ofRat false hNum (1 <<< tShift))).mul invTwoPiF
  have hhFE : (F128.ofRat false hNum (1 <<< tShift)).Encloses ((hNum : ℝ) / ((2 ^ tShift : Nat) : ℝ)) := by
    have h1 : 1 <<< tShift = 2 ^ tShift := by rw [Nat.shiftLeft_eq, one_mul]
    rw [h1]; simpa [sfrac_false_div] using
      F128.ofRat_encloses (Nat.pow_pos (by decide : 0 < 2)) false (a := hNum)
  have hNyqE : nyqF.Encloses ((Real.log (ν : ℝ) / 2) * ((hNum : ℝ) / ((2 ^ tShift : Nat) : ℝ)) / (2 * Real.pi)) := by
    have h1 := F128.mul_encloses
      (F128.mul_encloses (by simpa [pow_one] using F128.divPow2_encloses 1 hlogNu) hhFE)
      invTwoPiF_encloses
    simpa [div_eq_mul_inv] using h1
  have hhi := (abs_le.mp hNyqE).2
  have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
  have h1 : ((nyqF.c + (nyqF.r : Int) : Int) : ℝ) / (Q : Nat) ≤ 1 / 20 := by
    cases hsum : nyqF.c + (nyqF.r : Int) with
    | ofNat n =>
      rw [hsum] at hok
      have hle : n * 20 ≤ Q := Nat.le_of_ble_eq_true hok
      have hleR : (n : ℝ) * 20 ≤ (Q : Nat) := by
        have := Nat.cast_le (α := ℝ).mpr hle
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using this
      rw [div_le_div_iff₀ hQR (by norm_num : (0 : ℝ) < 20)]
      simpa only [Int.ofNat_eq_natCast, Int.cast_natCast, one_mul] using hleR
    | negSucc m =>
      have hneg : ((Int.negSucc m : Int) : ℝ) ≤ 0 := by
        rw [Int.cast_negSucc]; linarith [Nat.cast_nonneg (α := ℝ) m]
      have : ((Int.negSucc m : Int) : ℝ) / (Q : Nat) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg hQR.le
      linarith only [this]
  have hsplit : (nyqF.c : ℝ) / (Q : Nat) + (nyqF.r : ℝ) / (Q : Nat) =
      ((nyqF.c + (nyqF.r : Int) : Int) : ℝ) / (Q : Nat) := by push_cast; ring
  linarith only [hhi, h1, hsplit]

theorem checkSincEndpointCert128_sound
    {a : ThetaAnchor} {logNu : F128} {ν : Nat} {tier : SincTier}
    {t0Num hNum tShift den pNum uFloor mStart epsGrid48 : Nat}
    {sGrid : List CN48} {wGrid : List Nat} {rot : CN48} {corrTerm errBound48 : Nat}
    {wantNeg : Bool}
    (ha : a.Valid) (hlogNu : logNu.Encloses (Real.log (ν : ℝ)))
    (hGrid : ∀ (j : Nat) (hj : j < sGrid.length),
      ‖cn48Val (sGrid[j]'hj) -
        centeredMainPoly ν (((t0Num : ℝ) / ((2 ^ tShift : Nat) : ℝ)) +
          ((mStart + j : Nat) : ℝ) * ((hNum : ℝ) / ((2 ^ tShift : Nat) : ℝ)))‖ ≤
        (epsGrid48 : ℝ) / Q48R)
    (hok : checkSincEndpointCert128 a logNu ν tier t0Num hNum tShift den pNum uFloor mStart
      epsGrid48 sGrid wGrid rot corrTerm errBound48 wantNeg = true) :
    let t0R : ℝ := (t0Num : ℝ) / ((2 ^ tShift : Nat) : ℝ)
    let hR : ℝ := (hNum : ℝ) / ((2 ^ tShift : Nat) : ℝ)
    let uR : ℝ := ((pNum : ℝ) / (den : ℝ) - t0R) / hR
    0 < den ∧ t0R + uR * hR = (pNum : ℝ) / (den : ℝ) ∧
    Nonempty (SincEndpointCert ν tier.Rs ((tier.sigNum : ℝ) / 100) hR (45 / 100) t0R uR
      sGrid wGrid rot corrTerm errBound48) ∧
    (if wantNeg then Zeta.hardyZ ((pNum : ℝ) / (den : ℝ)) < 0
     else 0 < Zeta.hardyZ ((pNum : ℝ) / (den : ℝ))) := by
  intro t0R hR uR
  unfold checkSincEndpointCert128 at hok
  split at hok; · cases hok
  rename_i hGdNeg
  split at hok; · cases hok
  rename_i hNyqNeg
  obtain ⟨hν1, hνMax, hh1, hden1, huFGe, hmStartEq, hLenS, hLenW, ht0LeN, huLoN, huHiN⟩ :=
    checkSincEndpointGuards128_sound (eq_true_of_not_neg hGdNeg)
  have hNyq : (Real.log (ν : ℝ) / 2) * hR / (2 * Real.pi) + 45 / 100 ≤ 1 / 2 :=
    checkNyq128_sound hlogNu (eq_true_of_not_neg hNyqNeg)
  have h2shPos : (0 : ℝ) < ((2 ^ tShift : Nat) : ℝ) := by positivity
  have hdenPosR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden1
  have hhPos : 0 < hR := div_pos (by exact_mod_cast hh1) h2shPos
  have htEq : t0R + uR * hR = (pNum : ℝ) / (den : ℝ) := by
    dsimp only [uR]; rw [div_mul_cancel₀ _ hhPos.ne']; ring
  have huRatEq : uR = (((pNum <<< tShift) - t0Num * den : Nat) : ℝ) / ((hNum * den : Nat) : ℝ) := by
    dsimp only [uR, t0R, hR]
    rw [Nat.cast_sub ht0LeN, Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    field_simp [h2shPos.ne', hdenPosR.ne', (show (hNum : ℝ) ≠ 0 by exact_mod_cast (by omega : hNum ≠ 0))]
  have huFloorEq : ⌊uR⌋ = (uFloor : ℤ) := by
    rw [Int.floor_eq_iff, huRatEq]
    have hhdPos : (0 : ℝ) < ((hNum * den : Nat) : ℝ) := by exact_mod_cast Nat.mul_pos hh1 hden1
    constructor
    · rw [le_div_iff₀ hhdPos]; exact_mod_cast huLoN
    · rw [div_lt_iff₀ hhdPos]; push_cast; exact_mod_cast huHiN
  have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
  have hRs2 : 2 ≤ tier.Rs := by cases tier <;> decide
  have hdPos : 0 < tier.truncCapDen := by cases tier <;> decide
  have hσPos : (0 : ℝ) < (tier.sigNum : ℝ) / 100 := by cases tier <;> norm_num [SincTier.sigNum]
  dsimp only at hok
  cases hG : computeRSGeom (F128.ofRat false pNum den) with
  | none => rw [hG] at hok; cases hok
  | some g =>
    rw [hG] at hok; dsimp only at hok
    split at hok; · cases hok
    rename_i hνEqNeg
    have hνEq : g.ν = ν := beq_iff_eq.mp (eq_true_of_not_neg hνEqNeg)
    cases hθ : thetaApprox128 a (F128.ofRat false pNum den) with
    | none => rw [hθ] at hok; cases hok
    | some θF =>
      rw [hθ] at hok; dsimp only at hok
      cases hC : correction128 g.p with
      | none => rw [hC] at hok; cases hok
      | some corrPsi =>
        rw [hC] at hok; dsimp only at hok
        cases hSt : checkSincStencil128Aux (F128.ofRat false tier.sigNum 100)
            (F128.ofRat false ((pNum <<< tShift) - t0Num * den) (hNum * den))
            mStart sGrid wGrid 0 0 0 0 with
        | none => rw [hSt] at hok; cases hok
        | some stRes =>
          rcases stRes with ⟨maxW, sumPhi, sumS, prodN⟩
          rw [hSt] at hok; dsimp only at hok
          cases hCS : cosSin128 (θF.sub ((logNu.divPow2 1).mul (F128.ofRat false pNum den))) with
          | none => rw [hCS] at hok; cases hok
          | some cs =>
            rw [hCS] at hok
            have hFin := checkSincFinal128_split hok
            have hBudOk := hFin.1
            have hEndOk : checkSincEndpoint48 sGrid wGrid rot corrTerm errBound48 wantNeg = true := hFin.2
            -- 1. Enclosures for `t`, `u`, `σ`
            have htFE : (F128.ofRat false pNum den).Encloses ((pNum : ℝ) / (den : ℝ)) := by
              simpa [sfrac_false_div] using F128.ofRat_encloses hden1 false (a := pNum)
            have hσFE : (F128.ofRat false tier.sigNum 100).Encloses ((tier.sigNum : ℝ) / 100) := by
              simpa [sfrac_false_div] using F128.ofRat_encloses (by decide : 0 < 100) false (a := tier.sigNum)
            have huFE : (F128.ofRat false ((pNum <<< tShift) - t0Num * den) (hNum * den)).Encloses uR := by
              rw [huRatEq]
              simpa [sfrac_false_div] using
                F128.ofRat_encloses (Nat.mul_pos hh1 hden1) false (a := (pNum <<< tShift) - t0Num * den)
            -- 2. RSGeom + θ + rotation + correction
            obtain ⟨h16, hfloor, hpE, hT14, hErrRS⟩ := computeRSGeom_spec htFE hG
            rw [hνEq] at hfloor hpE
            have htPos : 0 < (pNum : ℝ) / (den : ℝ) := by
              have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
              have h16m := (le_div_iff₀ h2pi).mp h16
              linarith only [h2pi, h16m]
            have hθE := thetaApprox128_encloses ha htPos htFE hθ
            have hφE : (θF.sub ((logNu.divPow2 1).mul (F128.ofRat false pNum den))).Encloses
                (sincTargetPhase ν ((pNum : ℝ) / (den : ℝ))) := by
              unfold sincTargetPhase
              exact F128.sub_encloses hθE
                (F128.mul_encloses (by simpa [pow_one] using F128.divPow2_encloses 1 hlogNu) htFE)
            have hcsE := cosSin128_encloses hφE hCS
            have hRotAcc : ‖cn48Val rot - expI (sincTargetPhase ν (t0R + uR * hR))‖ ≤
                ((((n48ToF128 rot.re).sub cs.1).absBound +
                  ((n48ToF128 rot.im).sub cs.2).absBound : Nat) : ℝ) / (Q : Nat) := by
              rw [htEq]
              have hre := F128.abs_le_absBound (F128.sub_encloses (n48ToF128_encloses rot.re) hcsE.1)
              have him := F128.abs_le_absBound (F128.sub_encloses (n48ToF128_encloses rot.im) hcsE.2)
              have h1 := Complex.norm_le_abs_re_add_abs_im (cn48Val rot - expI (sincTargetPhase ν ((pNum : ℝ) / (den : ℝ))))
              simp only [Complex.sub_re, Complex.sub_im, cn48Val_re, cn48Val_im, expI_re, expI_im] at h1
              rw [Nat.cast_add, add_div]; linarith only [hre, him, h1]
            have hp0 : 0 ≤ Real.sqrt (((pNum : ℝ) / (den : ℝ)) / (2 * Real.pi)) - ν := by
              rw [← hfloor]; exact sub_nonneg.mpr (Nat.floor_le (Real.sqrt_nonneg _))
            have hp1 : Real.sqrt (((pNum : ℝ) / (den : ℝ)) / (2 * Real.pi)) - ν ≤ 1 := by
              rw [← hfloor]
              have hlt := Nat.lt_floor_add_one (Real.sqrt (((pNum : ℝ) / (den : ℝ)) / (2 * Real.pi)))
              linarith only [hlt]
            have hcorrPsiE := correction128_encloses hp0 hp1 hpE hC
            have htermE := F128.mul_encloses hT14 hcorrPsiE
            set corrF := if ν % 2 == 0 then (g.tNegQuarter.mul corrPsi).neg else g.tNegQuarter.mul corrPsi
            have hcorrFE : corrF.Encloses (rsCorrTerm ν ((pNum : ℝ) / (den : ℝ))) := by
              unfold rsCorrTerm
              by_cases hev : ν % 2 = 0
              · have hbe : (ν % 2 == 0) = true := beq_iff_eq.mpr hev
                have hpow : (-1 : ℝ) ^ ν = 1 := Even.neg_one_pow (Nat.even_iff.mpr hev)
                rw [hpow, one_mul]
                simpa [corrF, hbe] using F128.neg_encloses htermE
              · have hbe : (ν % 2 == 0) = false := Bool.eq_false_iff.mpr (fun hb => hev (eq_of_beq hb))
                have hpow : (-1 : ℝ) ^ ν = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
                rw [hpow]; simp only [neg_mul, one_mul, neg_neg]
                simpa [corrF, hbe] using htermE
            have hCorrAcc : |n48Val corrTerm - rsCorrTerm ν (t0R + uR * hR)| ≤
                (((n48ToF128 corrTerm).sub corrF).absBound : ℝ) / (Q : Nat) := by
              rw [htEq]; exact F128.abs_le_absBound (F128.sub_encloses (n48ToF128_encloses corrTerm) hcorrFE)
            -- 3. Stencil weights & guards via pure-`Nat` `checkSincBudget128_sound`
            obtain ⟨_, _, hWAcc0, hSumPhi0, hSumS0, hProd0⟩ :=
              checkSincStencil128Aux_spec hσFE huFE mStart sGrid wGrid 0 0 0 0 maxW sumPhi sumS prodN hSt
            simp only [Nat.cast_zero, zero_div, zero_add] at hSumPhi0 hSumS0 hProd0
            have hIdxEq : ∀ j : Nat, ((mStart + j : Nat) : ℝ) = (stencilIdx tier.Rs uR j : ℝ) := by
              intro j; unfold stencilIdx; rw [huFloorEq, hmStartEq]
              have : ((uFloor + 1 - tier.Rs + j : Nat) : ℤ) = (uFloor : ℤ) - (tier.Rs : ℤ) + 1 + (j : ℤ) := by
                omega
              exact_mod_cast this
            have hSumPhi : ∑ k ∈ stencilSet tier.Rs uR, |gaussSinc ((tier.sigNum : ℝ) / 100) (uR - (k : ℝ))| ≤
                (sumPhi : ℝ) / (Q : Nat) := by
              rw [sum_stencilSet_eq_fin_glue]
              have hrew : ∑ j : Fin (2 * tier.Rs), |gaussSinc ((tier.sigNum : ℝ) / 100) (uR - (stencilIdx tier.Rs uR j.1 : ℝ))| =
                  ∑ j : Fin sGrid.length, |gaussSinc ((tier.sigNum : ℝ) / 100) (uR - ((mStart + j.1 : Nat) : ℝ))| := by
                refine Finset.sum_nbij (fun j : Fin (2 * tier.Rs) => ⟨j.1, hLenS.symm ▸ j.2⟩)
                  (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                  (fun j _ => ⟨⟨j.1, hLenS ▸ j.2⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun j _ => ?_)
                rw [hIdxEq j.1]
              rw [hrew]; exact hSumPhi0
            have hSumS : ∑ j : Fin (2 * tier.Rs), ‖cn48Val (sGrid[j.1]'(hLenS.symm ▸ j.2))‖ ≤
                (sumS : ℝ) / (Q : Nat) := by
              have hrew : ∑ j : Fin (2 * tier.Rs), ‖cn48Val (sGrid[j.1]'(hLenS.symm ▸ j.2))‖ =
                  ∑ j : Fin sGrid.length, ‖cn48Val (sGrid[j.1]'j.2)‖ :=
                Finset.sum_nbij (fun j : Fin (2 * tier.Rs) => ⟨j.1, hLenS.symm ▸ j.2⟩)
                  (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                  (fun j _ => ⟨⟨j.1, hLenS ▸ j.2⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
              rw [hrew]; exact hSumS0
            have hErrRS' : hardyZErrorBoundRS₀ (t0R + uR * hR) ≤ (g.errBound : ℝ) / (Q : Nat) := by
              rw [htEq]; exact hErrRS
            have hRot0 : ‖cn48Val rot‖ ≤
                ((Q + (((n48ToF128 rot.re).sub cs.1).absBound +
                  ((n48ToF128 rot.im).sub cs.2).absBound) : Nat) : ℝ) / (Q : Nat) := by
              have htri := norm_add_le (expI (sincTargetPhase ν (t0R + uR * hR)))
                (cn48Val rot - expI (sincTargetPhase ν (t0R + uR * hR)))
              have hexp1 : ‖expI (sincTargetPhase ν (t0R + uR * hR))‖ = 1 := by
                unfold expI; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
              rw [add_sub_cancel, hexp1] at htri
              rw [Nat.cast_add, add_div, div_self hQR.ne']
              linarith only [htri, hRotAcc]
            obtain ⟨hProdBd, hsHatBd, hRotNorm, hCorrNorm, hRem⟩ :=
              checkSincBudget128_sound hdPos hProd0
                (norm_cn48Val_le_absBound128 (evalSincSum48 sGrid wGrid))
                hRot0
                (F128.abs_le_absBound (n48ToF128_encloses corrTerm))
                hSumPhi hSumS hErrRS' hBudOk
            have hCert : SincEndpointCert ν tier.Rs ((tier.sigNum : ℝ) / 100) hR (45 / 100) t0R uR
                sGrid wGrid rot corrTerm errBound48 := {
              hν := hν1
              hRs := hRs2
              hLenS := hLenS
              hLenW := hLenW
              hσ := hσPos
              hh := hhPos
              hg := by norm_num
              hNyq := hNyq
              hT16 := by rw [htEq]; exact h16
              hFloor := by rw [htEq]; exact hfloor
              hProdBd := hProdBd
              hsHatBd := hsHatBd
              hRotNorm := hRotNorm
              hCorrNorm := hCorrNorm
              epsGrid := (epsGrid48 : ℝ) / Q48R
              epsWeight := (maxW : ℝ) / (Q : Nat)
              epsRot := ((((n48ToF128 rot.re).sub cs.1).absBound +
                ((n48ToF128 rot.im).sub cs.2).absBound : Nat) : ℝ) / (Q : Nat)
              epsCorr := (((n48ToF128 corrTerm).sub corrF).absBound : ℝ) / (Q : Nat)
              hEpsGridNN := div_nonneg (Nat.cast_nonneg _) Q48R_pos.le
              hEpsWeightNN := div_nonneg (Nat.cast_nonneg _) hQR.le
              hEpsRotNN := div_nonneg (Nat.cast_nonneg _) hQR.le
              hEpsCorrNN := div_nonneg (Nat.cast_nonneg _) hQR.le
              hGridAcc := fun j hj => by
                rw [← hIdxEq j]; exact hGrid j (hLenS.symm ▸ hj)
              hWeightAcc := fun j hj => by
                rw [← hIdxEq j]; exact hWAcc0 j (hLenW.symm ▸ hj)
              hRotAcc := hRotAcc
              hCorrAcc := hCorrAcc
              hBudget := budget_of_truncCap hLenS (tier.trunc_lt hνMax) hRem
            }
            refine ⟨hden1, htEq, ⟨hCert⟩, ?_⟩
            have hs := checkSincEndpoint48_sound hCert hEndOk
            rw [htEq] at hs; exact hs

/-- Soundness of `checkSincBracketCert128`: yields a genuine critical-line zero inside
    `(b.pLo / den, b.pHi / den)` by discharging `SincEndpointCert` for both endpoints! -/
theorem checkSincBracketCert128_zero
    {a : ThetaAnchor} {logNu : F128} {ν t0Num hNum tShift den epsGrid48 : Nat}
    {b : SincBracketData}
    (ha : a.Valid) (hlogNu : logNu.Encloses (Real.log (ν : ℝ)))
    (hGridLo : ∀ (j : Nat) (hj : j < b.sGridLo.length),
      ‖cn48Val (b.sGridLo[j]'hj) -
        centeredMainPoly ν (((t0Num : ℝ) / ((2 ^ tShift : Nat) : ℝ)) +
          ((b.mStartLo + j : Nat) : ℝ) * ((hNum : ℝ) / ((2 ^ tShift : Nat) : ℝ)))‖ ≤
        (epsGrid48 : ℝ) / Q48R)
    (hGridHi : ∀ (j : Nat) (hj : j < b.sGridHi.length),
      ‖cn48Val (b.sGridHi[j]'hj) -
        centeredMainPoly ν (((t0Num : ℝ) / ((2 ^ tShift : Nat) : ℝ)) +
          ((b.mStartHi + j : Nat) : ℝ) * ((hNum : ℝ) / ((2 ^ tShift : Nat) : ℝ)))‖ ≤
        (epsGrid48 : ℝ) / Q48R)
    (hok : checkSincBracketCert128 a logNu ν t0Num hNum tShift den epsGrid48 b = true) :
    ∃ t ∈ Set.Ioo ((b.pLo : ℝ) / (den : ℝ)) ((b.pHi : ℝ) / (den : ℝ)),
      riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
  unfold checkSincBracketCert128 at hok
  simp only [Bool.and_eq_true] at hok
  have hleN : b.pLo ≤ b.pHi := Nat.le_of_ble_eq_true hok.1.1
  obtain ⟨hdenPos, _, ⟨hCertLo⟩, hSignLo⟩ := checkSincEndpointCert128_sound ha hlogNu hGridLo hok.1.2
  obtain ⟨_, _, _, hSignHi⟩ := checkSincEndpointCert128_sound ha hlogNu hGridHi hok.2
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hdenPos
  have hle : (b.pLo : ℝ) / (den : ℝ) ≤ (b.pHi : ℝ) / (den : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hleN) hdenR.le
  have hloPos : 0 < (b.pLo : ℝ) / (den : ℝ) := by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have h16 := hCertLo.hT16
    have htEq : ((t0Num : ℝ) / ((2 ^ tShift : Nat) : ℝ)) +
        (((b.pLo : ℝ) / (den : ℝ) - ((t0Num : ℝ) / ((2 ^ tShift : Nat) : ℝ))) /
          ((hNum : ℝ) / ((2 ^ tShift : Nat) : ℝ))) * ((hNum : ℝ) / ((2 ^ tShift : Nat) : ℝ)) =
        (b.pLo : ℝ) / (den : ℝ) := by
      rw [div_mul_cancel₀ _ hCertLo.hh.ne']; ring
    rw [htEq] at h16
    linarith [(le_div_iff₀ h2pi).mp h16]
  have hprod : Zeta.hardyZ ((b.pLo : ℝ) / (den : ℝ)) * Zeta.hardyZ ((b.pHi : ℝ) / (den : ℝ)) < 0 := by
    cases h : b.initNeg <;> simp [h] at hSignLo hSignHi
    · exact mul_neg_of_pos_of_neg hSignLo hSignHi
    · exact mul_neg_of_neg_of_pos hSignLo hSignHi
  have hcont : ContinuousOn Zeta.hardyZ (Set.Icc ((b.pLo : ℝ) / (den : ℝ)) ((b.pHi : ℝ) / (den : ℝ))) :=
    continuousOn_hardyZ.mono fun x hx => hloPos.le.trans hx.1
  obtain ⟨t, ht, hzero⟩ : ∃ t ∈ Set.Icc ((b.pLo : ℝ) / (den : ℝ)) ((b.pHi : ℝ) / (den : ℝ)),
      Zeta.hardyZ t = 0 := by
    rcases mul_neg_iff.mp hprod with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · exact intermediate_value_Icc' hle hcont ⟨hn.le, hp.le⟩
    · exact intermediate_value_Icc hle hcont ⟨hn.le, hp.le⟩
  have hne := ne_of_lt hprod
  have htIoo : t ∈ Set.Ioo ((b.pLo : ℝ) / (den : ℝ)) ((b.pHi : ℝ) / (den : ℝ)) :=
    ⟨lt_of_le_of_ne ht.1 (fun heq => left_ne_zero_of_mul hne (heq ▸ hzero)),
     lt_of_le_of_ne ht.2 (fun heq => right_ne_zero_of_mul hne (heq ▸ hzero))⟩
  exact ⟨t, htIoo, (hardyZ_eq_zero_iff_riemannZeta (hloPos.le.trans htIoo.1.le)).mp hzero⟩

/-! ### 4. Certified OS-FFT Grid Sample Extraction for Sinc Stencils -/

/-- Extract and certify one centered main-sum grid sample `sVal` at OS-FFT grid index `m < cert.M`
    against `extractCombineOrders` rotated by `expI((log ν / 2) * t_m - δ_m * (du/2) - β * d_m²)`. -/
def checkOneGridSampleOSFFT (cert : OSWindowCert) (logNu : F128) (core : BluesteinCore)
    (bigs : List Nat) (sums : List (Nat × Nat)) (kBaBc2 halfDu96 h96 halfAlpha96 rawErr48 epsGrid48 : Nat)
    (m : Nat) (sVal : CN48) : Bool :=
  if !(Nat.blt m cert.M) then false
  else
    let slot := m + (cert.K - 1)
    let shBits := slot * KRON_SLOT
    let wRaw := Nat.land (Nat.shiftRight core.wConv shBits) KRON_MASK264
    let wRe := Nat.land wRaw KRON_MASK88
    let wIm := Nat.shiftRight wRaw KRON_SUB
    let dNeg := Nat.blt m cert.cIdx
    let dAbs := if dNeg then Nat.sub cert.cIdx m else Nat.sub m cert.cIdx
    let δMag96 := Nat.mul h96 dAbs
    let zMag48 := Nat.shiftRight (Nat.mul δMag96 halfDu96) 144
    let rawC := extractCombineOrders shBits kBaBc2 wRe wIm dNeg zMag48 0 false Q48 B48 B48 bigs sums
    -- Exact `F128` rotation angle `φ = (log ν / 2) * t_m - δ_m * (du / 2) - β * d_m²`
    let tF := F128.ofRat false (cert.t0Num + m * cert.hNum) (1 <<< cert.tShift)
    let duHalfF := F128.ofRat false cert.duNum (1 <<< (cert.duShift + 1))
    let hF := F128.ofRat false cert.hNum (1 <<< cert.tShift)
    let dInt : Int := (m : Int) - (cert.cIdx : Int)
    let δF := hF.smul dInt
    let zF := δF.mul duHalfF
    let betaF := F128.ofRat false halfAlpha96 (1 <<< 96)
    let quadF := betaF.smul (dInt * dInt)
    let φF := ((logNu.divPow2 1).mul tF).sub (zF.add quadF)
    match cosSin128 φF with
    | none => false
    | some cs =>
      let rawF : C128 := (n48ToF128 rawC.re, n48ToF128 rawC.im)
      let rotF : C128 := C128.mul cs rawF
      let diff128 := ((n48ToF128 sVal.re).sub rotF.1).absBound +
                     ((n48ToF128 sVal.im).sub rotF.2).absBound
      Nat.ble (diff128 + (rawErr48 <<< 80)) (epsGrid48 <<< 80)

def checkGridStencilOSFFTAux (cert : OSWindowCert) (logNu : F128) (core : BluesteinCore)
    (bigs : List Nat) (sums : List (Nat × Nat)) (kBaBc2 halfDu96 h96 halfAlpha96 rawErr48 epsGrid48 : Nat) :
    Nat → List CN48 → Bool
  | _, [] => true
  | mCur, s :: ss =>
    checkOneGridSampleOSFFT cert logNu core bigs sums kBaBc2 halfDu96 h96 halfAlpha96 rawErr48 epsGrid48 mCur s &&
    checkGridStencilOSFFTAux cert logNu core bigs sums kBaBc2 halfDu96 h96 halfAlpha96 rawErr48 epsGrid48 (mCur + 1) ss

/-- Certify a batch of OS-FFT grid stencils `(mStart, sGrid)` against `centeredMainPoly cert.ν`,
    running `collectConvOrders` ONCE across all stencils! -/
def checkGridStencilsOSFFT (cert : OSWindowCert) (core : BluesteinCore) (pb : PackBundle)
    (logNu : F128) (epsGrid48 : Nat) (stencils : List (Nat × List CN48)) : Bool :=
  if !(Nat.ble 1 cert.R && Nat.ble cert.R 8 &&
       Nat.ble 1 cert.K && Nat.ble cert.K 65536 &&
       Nat.ble 1 cert.M && Nat.ble cert.M 65536 &&
       Nat.blt cert.cIdx cert.M &&
       Nat.ble 4 cert.ν && Nat.ble cert.ν 80000 &&
       Nat.ble cert.tShift 80 && Nat.ble cert.duShift 80 &&
       (core.K == cert.K) && (core.M == cert.M) && (core.cIdx == cert.cIdx)) then false
  else
    let tcNum := Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)
    let tcInt := Nat.shiftRight tcNum cert.tShift
    let h96 := Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift)
    let du96 := Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)
    let halfDu96 := Nat.shiftRight du96 1
    let alpha96 := Nat.shiftRight (Nat.mul du96 h96) 96
    let halfAlpha96 := Nat.shiftRight alpha96 1
    let maxGap96 := Nat.shiftLeft cert.maxGap80 16
    let maxDeltaIdx := max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)
    let maxZ48 := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul h96 maxDeltaIdx) halfDu96) 144) 2
    let maxGapZ48 := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul h96 maxDeltaIdx) maxGap96) 144) 2
    if !(Nat.ble 100 tcInt && Nat.ble tcInt 40000000000 &&
         Nat.ble (Nat.shiftLeft 1 77) halfDu96 &&
         Nat.ble halfDu96 (Nat.shiftLeft 1 98) &&
         Nat.ble maxGap96 (Nat.add halfDu96 (Nat.shiftRight halfDu96 10)) &&
         Nat.ble maxZ48 (Nat.shiftRight Q48 1) &&
         Nat.ble maxGapZ48 Q48 &&
         Nat.ble alpha96 (Nat.shiftLeft 1 100)) then false
    else
      let hasPartial := !Nat.beq pb.slotInChunk 0
      let convProds := collectConvOrders cert.R cert.K core.pConv hasPartial pb
      let maxL1 := maxL1Aux convProds 0
      if !(Nat.ble maxL1 (Nat.shiftLeft 1000 30)) then false
      else
        let maxConvErr48 := maxConvErrAux convProds 0
        let bigs := extractBigs convProds
        let sums := extractSums convProds
        let zPowHi := zPow48Hi maxGapZ48 cert.R Q48
        let taylorRad48 := Nat.add (Nat.div (Nat.mul (Nat.mul 4 (Nat.add (Nat.sqrt cert.ν) 1)) zPowHi) (factNat cert.R)) 4
        let sieveErr48 := Nat.add (Nat.add (Nat.mul cert.ν (Nat.shiftLeft 1 12))
          (Nat.shiftRight (Nat.mul (Nat.mul tcInt cert.ν) (Nat.add (Nat.sqrt cert.ν) 1)) 38)) 4096
        let baseErr48 := Nat.add (Nat.add taylorRad48 (Nat.mul 6 maxConvErr48)) sieveErr48
        let rawErr48 := (baseErr48 + 1) / 2
        let kBaBc2 := Nat.mul (Nat.mul (Nat.mul 2 cert.K) KRON_BA) KRON_BC
        stencils.all fun st =>
          checkGridStencilOSFFTAux cert logNu core bigs sums kBaBc2 halfDu96 h96 halfAlpha96
            rawErr48 epsGrid48 st.1 st.2

private theorem collectConvOrders_len_glue {R K pConv : Nat} {hasPartial : Bool} {pb : PackBundle}
    (hR8 : R ≤ 8) : (collectConvOrders R K pConv hasPartial pb).length = R := by
  unfold collectConvOrders
  simp [Nat.min_eq_left hR8]

private theorem collectConvOrders_get_glue {R K pConv : Nat} {hasPartial : Bool} {pb : PackBundle}
    (hR8 : R ≤ 8) (r : Nat) (hr : r < R) :
    (collectConvOrders R K pConv hasPartial pb)[r]'(by rw [collectConvOrders_len_glue hR8]; exact hr) =
      finalizeOrder K pConv hasPartial (pb.getSt r) := by
  unfold collectConvOrders
  simp only [List.getElem_map, List.getElem_take]
  have hr8 : r < 8 := Nat.lt_of_lt_of_le hr hR8
  match r, hr8 with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
  | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl

private theorem ble_ite_eq_max (a b : Nat) : (if Nat.ble a b then b else a) = max a b := by
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h]; simp only [ite_true]; exact (Nat.max_eq_right h).symm
  · have hb : Nat.ble a b = false := Bool.eq_false_iff.mpr fun hc => h (Nat.le_of_ble_eq_true hc)
    rw [hb]; simp only [Bool.false_eq_true, ite_false]; exact (Nat.max_eq_left (by omega)).symm

private theorem maxL1Aux_ge_glue :
    ∀ (os : List ConvOrderProd) (acc : Nat),
      acc ≤ maxL1Aux os acc ∧ ∀ o ∈ os, o.l1A ≤ maxL1Aux os acc
  | [], acc => ⟨le_rfl, fun _ h => by simp at h⟩
  | o :: os, acc => by
    unfold maxL1Aux; rw [ble_ite_eq_max]
    have ⟨h1, h2⟩ := maxL1Aux_ge_glue os (max acc o.l1A)
    exact ⟨le_trans (le_max_left _ _) h1, fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hm
      · exact le_trans (le_max_right _ _) h1
      · exact h2 x hm⟩

private theorem maxConvErrAux_ge_glue :
    ∀ (os : List ConvOrderProd) (acc : Nat),
      acc ≤ maxConvErrAux os acc ∧ ∀ o ∈ os, o.convErr48 ≤ maxConvErrAux os acc
  | [], acc => ⟨le_rfl, fun _ h => by simp at h⟩
  | o :: os, acc => by
    unfold maxConvErrAux; rw [ble_ite_eq_max]
    have ⟨h1, h2⟩ := maxConvErrAux_ge_glue os (max acc o.convErr48)
    exact ⟨le_trans (le_max_left _ _) h1, fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hm
      · exact le_trans (le_max_right _ _) h1
      · exact h2 x hm⟩

private theorem sum_bins_eq_Icc_glue {K ν : Nat} {bins : Nat → Finset Nat}
    (hPart : (∀ k < K, ∀ n ∈ bins k, 1 ≤ n ∧ n ≤ ν) ∧
             (∀ k1 < K, ∀ k2 < K, k1 ≠ k2 → Disjoint (bins k1) (bins k2)) ∧
             (∀ n, 1 ≤ n → n ≤ ν → ∃ k < K, n ∈ bins k))
    {α : Type*} [AddCommMonoid α] (f : Nat → α) :
    ∑ k ∈ range K, ∑ n ∈ bins k, f n = ∑ n ∈ Finset.Icc 1 ν, f n := by
  rw [← Finset.sum_biUnion (fun k1 hk1 k2 hk2 hne =>
    hPart.2.1 k1 (Finset.mem_range.mp hk1) k2 (Finset.mem_range.mp hk2) hne)]
  congr 1; ext n
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc]
  exact ⟨fun ⟨k, hk, hn⟩ => hPart.1 k hk n hn, fun ⟨h1, h2⟩ => hPart.2.2 n h1 h2⟩

private theorem extractBigs_len_glue (os : List ConvOrderProd) : (extractBigs os).length = os.length := by
  induction os with | nil => rfl | cons _ _ ih => simp [extractBigs, ih]

private theorem extractSums_len_glue (os : List ConvOrderProd) : (extractSums os).length = os.length := by
  induction os with | nil => rfl | cons _ _ ih => simp [extractSums, ih]

private theorem extractBigs_get_glue (os : List ConvOrderProd) (i : Nat) (hi : i < os.length) :
    (extractBigs os)[i]'(by rw [extractBigs_len_glue]; exact hi) = os[i].bigProd := by
  induction os generalizing i with
  | nil => simp at hi
  | cons o os ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j (by simp at hi; omega)

private theorem extractSums_get_glue (os : List ConvOrderProd) (i : Nat) (hi : i < os.length) :
    (extractSums os)[i]'(by rw [extractSums_len_glue]; exact hi) = (os[i].sumARe, os[i].sumAIm) := by
  induction os generalizing i with
  | nil => simp at hi
  | cons o os ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j (by simp at hi; omega)

private theorem sum_half_pow_fact_le_glue {R : Nat} (hR8 : R ≤ 8) :
    ∑ r ∈ range R, ((1 / 2 : ℝ) ^ r / (Nat.factorial r : ℝ)) ≤ 1.65 := by
  have hle : ∑ r ∈ range R, ((1 / 2 : ℝ) ^ r / (Nat.factorial r : ℝ)) ≤
      ∑ r ∈ range 8, ((1 / 2 : ℝ) ^ r / (Nat.factorial r : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hR8) (fun _ _ _ => by positivity)
  exact hle.trans (by norm_num [Finset.sum_range_succ, Nat.factorial])

private theorem sum_range_nat_le_28_glue {R : Nat} (hR8 : R ≤ 8) :
    ∑ r ∈ range R, (r : ℝ) ≤ 28 := by
  have hle : ∑ r ∈ range R, (r : ℝ) ≤ ∑ r ∈ range 8, (r : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hR8) (fun _ _ _ => by positivity)
  exact hle.trans (by norm_num [Finset.sum_range_succ])

/-- Single-sample soundness for `checkOneGridSampleOSFFT`. -/
private theorem checkOneGridSampleOSFFT_sound
    {cert : OSWindowCert} {logNu : F128} {core : BluesteinCore}
    {bigs : List Nat} {sums : List (Nat × Nat)}
    {kBaBc2 halfDu96 h96 halfAlpha96 maxL1 maxConvErr48 taylorRad48 sieveErr48 rawErr48 epsGrid48 m : Nat}
    {sVal : CN48} {cRe cIm : Nat → Nat} {bins : Nat → Finset Nat}
    (hlogNu : logNu.Encloses (Real.log (cert.ν : ℝ)))
    (hR1 : 1 ≤ cert.R) (hR8 : cert.R ≤ 8)
    (hK1 : 1 ≤ cert.K) (_hKLe : cert.K ≤ 65536) (_hM1 : 1 ≤ cert.M) (_hMLe : cert.M ≤ 65536)
    (hcIdx : cert.cIdx < cert.M) (hν4 : 4 ≤ cert.ν) (hνLe : cert.ν ≤ 80000)
    (_hShift : cert.tShift ≤ 80) (_hduShift : cert.duShift ≤ 80)
    (hHalfDuLb : 2 ^ 77 ≤ halfDu96) (_hAlphaLe : halfAlpha96 ≤ 2 ^ 99)
    (_hh96 : h96 = Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))
    (_hdu96 : halfDu96 = Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)
    (hhdR : (halfDu96 : ℝ) / Q96R = duR cert / 2)
    (hhR96 : (h96 : ℝ) / Q96R = hR cert)
    (hmaxZ : Nat.add (Nat.shiftRight (Nat.mul (Nat.mul h96 (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx))) halfDu96) 144) 2 ≤ Nat.shiftRight Q48 1)
    (_hmaxGapZ : Nat.add (Nat.shiftRight (Nat.mul (Nat.mul h96 (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx))) (Nat.shiftLeft cert.maxGap80 16)) 144) 2 ≤ Q48)
    (htcGe : 100 ≤ Nat.shiftRight (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift)
    (hmaxL1 : maxL1 ≤ Nat.shiftLeft 1000 30)
    (hConvGe : 2 * cert.K * 2 ^ 18 + 1024 ≤ maxConvErr48)
    (htayEq : taylorRad48 = Nat.add (Nat.div (Nat.mul (Nat.mul 4 (Nat.add (Nat.sqrt cert.ν) 1))
      (zPow48Hi (Nat.add (Nat.shiftRight (Nat.mul (Nat.mul h96 (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)))
        (Nat.shiftLeft cert.maxGap80 16)) 144) 2) cert.R Q48)) (factNat cert.R)) 4)
    (hsieveEq : sieveErr48 = Nat.add (Nat.add (Nat.mul cert.ν (Nat.shiftLeft 1 12))
      (Nat.shiftRight (Nat.mul (Nat.mul (Nat.shiftRight (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift) cert.ν)
        (Nat.add (Nat.sqrt cert.ν) 1)) 38)) 4096)
    (hrawErrGe : (taylorRad48 + 6 * maxConvErr48 + sieveErr48 : ℝ) / (2 * Q48R) ≤ (rawErr48 : ℝ) / Q48R)
    (hBinsPart :
      (∀ k < cert.K, ∀ n ∈ bins k, 1 ≤ n ∧ n ≤ cert.ν) ∧
      (∀ k1 < cert.K, ∀ k2 < cert.K, k1 ≠ k2 → Disjoint (bins k1) (bins k2)) ∧
      (∀ n, 1 ≤ n → n ≤ cert.ν → ∃ k < cert.K, n ∈ bins k))
    (hBinsGap : ∀ k < cert.K, ∀ n ∈ bins k,
      |Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)| ≤
        ((Nat.shiftLeft cert.maxGap80 16 : Nat) : ℝ) / Q96R + 64 * ((n - 1 : Nat) : ℝ) / Q96R)
    (hwExtract : ∀ mm < cert.M,
      let wRaw := Nat.land (Nat.shiftRight core.wConv ((mm + (cert.K - 1)) * KRON_SLOT)) KRON_MASK264
      Nat.land wRaw KRON_MASK88 = ∑ k ∈ range cert.K, cRe (mm + (cert.K - 1) - k) ∧
      Nat.shiftRight wRaw KRON_SUB = ∑ k ∈ range cert.K, cIm (mm + (cert.K - 1) - k))
    (hlenB : bigs.length = cert.R) (hlenS : sums.length = cert.R)
    (hDec : ∀ mm < cert.M, ∀ (r : Nat) (hr1 : r < bigs.length) (hr2 : r < sums.length),
      let sh := (mm + (cert.K - 1)) * KRON_SLOT
      let raw := Nat.land (Nat.shiftRight (bigs[r]'hr1) sh) KRON_MASK264
      let wRe := ∑ k ∈ range cert.K, cRe (mm + (cert.K - 1) - k)
      let wIm := ∑ k ∈ range cert.K, cIm (mm + (cert.K - 1) - k)
      let dec := decodeSlotCN48 kBaBc2 (sums[r]'hr2).1 (sums[r]'hr2).2 wRe wIm raw
      let target := expI (((halfAlpha96 : ℝ) / Q96R) * (((mm : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ) ^ 2) *
        ∑ k ∈ range cert.K, expI (-(((mm : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ) * (k : ℝ) * (duR cert * hR cert)) *
          binTarget (tCenter cert) (duR cert / 2) (duR cert / 2 + (k : ℝ) * duR cert) (bins k) r
      ‖cn48Val dec - target‖ ≤ (maxConvErr48 : ℝ) / Q48R + ∑ k ∈ range cert.K, binSieveErr (tCenter cert) (bins k) ∧
      ‖cn48Val dec‖ ≤ 1.01 * ((maxL1 : ℝ) / Q30R) + 2 / Q48R)
    (hok : checkOneGridSampleOSFFT cert logNu core bigs sums kBaBc2 halfDu96 h96 halfAlpha96 rawErr48 epsGrid48 m sVal = true) :
    ‖cn48Val sVal - centeredMainPoly cert.ν (gridPoint cert m)‖ ≤ (epsGrid48 : ℝ) / Q48R := by
  unfold checkOneGridSampleOSFFT at hok; dsimp only at hok
  split at hok
  · cases hok
  rename_i hmLtB
  have hmLt : m < cert.M := Nat.blt_eq.mp (eq_true_of_not_neg hmLtB)
  set tR : ℝ := gridPoint cert m
  set tcR : ℝ := tCenter cert
  set dInt : ℝ := (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ)
  set δR : ℝ := dInt * hR cert
  set zR : ℝ := δR * (duR cert / 2)
  set betaR : ℝ := (halfAlpha96 : ℝ) / Q96R
  set dNeg := Nat.blt m cert.cIdx
  set dAbs := if dNeg then Nat.sub cert.cIdx m else Nat.sub m cert.cIdx
  set δMag96 := Nat.mul h96 dAbs
  set zMag48 := Nat.shiftRight (Nat.mul δMag96 halfDu96) 144
  set slot := m + (cert.K - 1)
  set shBits := slot * KRON_SLOT
  set wRaw := Nat.land (Nat.shiftRight core.wConv shBits) KRON_MASK264
  set wRe := Nat.land wRaw KRON_MASK88
  set wIm := Nat.shiftRight wRaw KRON_SUB
  set rawC := extractCombineOrders shBits kBaBc2 wRe wIm dNeg zMag48 0 false Q48 B48 B48 bigs sums
  set maxDeltaIdx := max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)
  have hdAbsLe : dAbs ≤ maxDeltaIdx := by
    dsimp only [dAbs, dNeg, maxDeltaIdx]; split_ifs with hlt
    · have := Nat.blt_eq.mp hlt; simp only [nat_sub_eq]; omega
    · simp only [nat_sub_eq]; omega
  have hdIntAbs : |dInt| = (dAbs : ℝ) := by
    dsimp only [dInt, dAbs, dNeg]
    by_cases hlt : m < cert.cIdx
    · simp only [Nat.blt_eq.mpr hlt, ite_true, nat_sub_eq]
      have hltR : (m : ℝ) < (cert.cIdx : ℝ) := by exact_mod_cast hlt
      have hcast : (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ) = (m : ℝ) - (cert.cIdx : ℝ) := by push_cast; ring
      rw [hcast, abs_of_neg (by linarith), Nat.cast_sub hlt.le]; ring
    · simp only [Bool.eq_false_iff.mpr (fun h => hlt (Nat.blt_eq.mp h)), Bool.false_eq_true, ite_false, nat_sub_eq]
      have hgeR : (cert.cIdx : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show cert.cIdx ≤ m by omega)
      have hcast : (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ) = (m : ℝ) - (cert.cIdx : ℝ) := by push_cast; ring
      rw [hcast, abs_of_nonneg (by linarith), Nat.cast_sub (by omega)]
  have hδAbs : |δR| = (δMag96 : ℝ) / Q96R := by
    dsimp only [δR, δMag96]
    rw [abs_mul, hdIntAbs, abs_of_nonneg (by unfold hR; positivity), ← hhR96, nat_mul_eq, Nat.cast_mul]; ring
  have hzAbs : |zR| = ((Nat.mul δMag96 halfDu96 : Nat) : ℝ) / ((2 ^ 144 : Nat) : ℝ) / Q48R := by
    have hpow : ((2 ^ 144 : Nat) : ℝ) * Q48R = Q96R * Q96R := by
      rw [Q48R_eq_pow48, Q96R_eq_pow96]; norm_num [← pow_add]
    calc |zR| = |δR| * |duR cert / 2| := abs_mul _ _
      _ = ((δMag96 : ℝ) / Q96R) * ((halfDu96 : ℝ) / Q96R) := by
          rw [hδAbs, abs_of_nonneg (by unfold duR; positivity), ← hhdR]
      _ = ((Nat.mul δMag96 halfDu96 : Nat) : ℝ) / (Q96R * Q96R) := by
          rw [div_mul_div_comm, nat_mul_eq, Nat.cast_mul]
      _ = ((Nat.mul δMag96 halfDu96 : Nat) : ℝ) / ((2 ^ 144 : Nat) : ℝ) / Q48R := by
          rw [← hpow, div_div]
  have hzMagErr : abs ((zMag48 : ℝ) / Q48R - |zR|) ≤ 1 / Q48R := by
    have hsh := abs_nat_shiftRight_sub_le (Nat.mul δMag96 halfDu96) 144
    rw [hzAbs, ← sub_div, abs_div, abs_of_pos Q48R_pos]
    exact div_le_div_of_nonneg_right hsh Q48R_pos.le
  have hzMagLeN : zMag48 + 2 ≤ Q48 / 2 := by
    have h1 : zMag48 ≤ Nat.shiftRight (Nat.mul (Nat.mul h96 maxDeltaIdx) halfDu96) 144 := by
      dsimp only [zMag48, δMag96]; rw [nat_shiftRight_div, nat_shiftRight_div]
      simp only [nat_mul_eq]
      exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdAbsLe))
    have hq : Nat.shiftRight Q48 1 = Q48 / 2 := by rw [nat_shiftRight_div, pow_one]
    rw [hq, nat_add_eq] at hmaxZ; omega
  have hzMagLe : (zMag48 : ℝ) / Q48R ≤ 1 / 2 := by
    rw [div_le_div_iff₀ Q48R_pos (by norm_num : (0 : ℝ) < 2), show (Q48R : ℝ) = (Q48 : ℝ) from rfl]
    exact_mod_cast (show zMag48 * 2 ≤ Q48 by unfold Q48 at hzMagLeN ⊢; omega)
  have hzLe : |zR| ≤ 1 / 2 := by
    have h1 := (abs_le.mp hzMagErr).1
    have h2 : ((zMag48 + 2 : Nat) : ℝ) / Q48R ≤ 1 / 2 := by
      rw [div_le_div_iff₀ Q48R_pos (by norm_num : (0 : ℝ) < 2), show (Q48R : ℝ) = (Q48 : ℝ) from rfl]
      exact_mod_cast (show (zMag48 + 2) * 2 ≤ Q48 by unfold Q48 at hzMagLeN ⊢; omega)
    rw [Nat.cast_add, add_div] at h2; linarith only [h1, h2]
  have hzSign : zR = if dNeg then -|zR| else |zR| := by
    have hhd0 : 0 ≤ duR cert / 2 := by unfold duR; positivity
    have hh0 : 0 ≤ hR cert := by unfold hR; positivity
    dsimp only [zR, δR, dInt, dNeg]
    by_cases hlt : m < cert.cIdx
    · simp only [Nat.blt_eq.mpr hlt, ite_true]
      have hltR : (m : ℝ) < (cert.cIdx : ℝ) := by exact_mod_cast hlt
      have hdNegR : (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ) ≤ 0 := by push_cast; linarith only [hltR]
      have hneg : (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ) * hR cert * (duR cert / 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hdNegR hh0) hhd0
      rw [abs_of_nonpos hneg, neg_neg]
    · simp only [Bool.eq_false_iff.mpr (fun h => hlt (Nat.blt_eq.mp h)), Bool.false_eq_true, ite_false]
      have hgeR : (cert.cIdx : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show cert.cIdx ≤ m by omega)
      have hdPosR : 0 ≤ (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ) := by push_cast; linarith only [hgeR]
      have hpos : 0 ≤ (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ) * hR cert * (duR cert / 2) :=
        mul_nonneg (mul_nonneg hdPosR hh0) hhd0
      rw [abs_of_nonneg hpos]
  -- Step 1: `extractCombineOrders_spec`
  let targets : Nat → ℂ := fun r =>
    expI (betaR * dInt ^ 2) * ∑ k ∈ range cert.K, expI (-dInt * (k : ℝ) * (duR cert * hR cert)) *
      binTarget tcR (duR cert / 2) (duR cert / 2 + (k : ℝ) * duR cert) (bins k) r
  let ordErr : ℝ := (maxConvErr48 : ℝ) / Q48R + ∑ k ∈ range cert.K, binSieveErr tcR (bins k)
  let sumTarget : ℂ := ∑ r ∈ range cert.R, ((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) * targets r
  have hmaxL1R : (maxL1 : ℝ) / Q30R ≤ 1000 := by
    rw [div_le_iff₀ Q30R_pos, show (Q30R : ℝ) = ((2 ^ 30 : Nat) : ℝ) by unfold Q30R; norm_num]
    exact_mod_cast (by simpa [nat_shiftLeft_mul] using hmaxL1 : maxL1 ≤ 1000 * 2 ^ 30)
  have hordNN : 0 ≤ ordErr := by
    dsimp only [ordErr]
    exact add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by
      unfold binSieveErr; exact Finset.sum_nonneg fun _ _ => by
        have htcNN : 0 ≤ tcR := by unfold tcR tCenter gridPoint; positivity
        positivity)
  have hrawErr0 := extractCombineOrders_spec (shBits := shBits) (kBaBc2 := kBaBc2) (wRe := wRe) (wIm := wIm)
    hzSign hzLe hzMagErr hzMagLe
    bigs 0 false Q48 B48 B48 sums targets (fun _ => ordErr) ((maxL1 : ℝ) / Q30R)
    (by omega) (by omega) (by positivity) hmaxL1R (fun _ _ => hordNN)
    (by simp only [n48Val_B48, abs_zero, pow_zero, sub_self, mul_zero, le_refl])
    (by simp only [n48Val_B48, abs_zero, pow_zero, sub_self, mul_zero, le_refl])
    (by simp only [Bool.false_eq_true, ite_false, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, Nat.cast_zero, mul_zero, zero_div, show (Q48R : ℝ) = (Q48 : ℝ) from rfl,
      div_self Q48R_pos.ne', sub_self, abs_zero, le_refl])
    (by rw [show (Q48R : ℝ) = (Q48 : ℝ) from rfl, div_self Q48R_pos.ne']; norm_num)
    (fun r hr1 hr2 => by
      have hw := hwExtract m hmLt; dsimp only at hw
      have hd := hDec m hmLt r hr1 hr2; dsimp only at hd
      dsimp only [wRe, wIm, wRaw, shBits, slot]
      rw [hw.1, hw.2]
      simpa only [Nat.zero_add] using hd)
  simp only [show cn48Val ⟨B48, B48⟩ = 0 from cn48Val_zero, zero_add, hlenB] at hrawErr0
  have hrawErr : ‖cn48Val rawC - sumTarget‖ ≤
      1.65 * ordErr + (112 * (1.01 * ((maxL1 : ℝ) / Q30R) + 2 / Q48R) + 12) / Q48R := by
    refine hrawErr0.trans ?_
    rw [Finset.sum_add_distrib]
    have hA : ∑ r ∈ range cert.R, (|zR| ^ r / (Nat.factorial r : ℝ)) * ordErr ≤ 1.65 * ordErr := by
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ hordNN
      exact (Finset.sum_le_sum fun r _ => div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hzLe r)
        (Nat.cast_nonneg _)).trans (sum_half_pow_fact_le_glue hR8)
    have hB : ∑ r ∈ range cert.R, ((4 * (r : ℝ) * (1.01 * ((maxL1 : ℝ) / Q30R) + 2 / Q48R) + 1.42) / Q48R) ≤
        (112 * (1.01 * ((maxL1 : ℝ) / Q30R) + 2 / Q48R) + 12) / Q48R := by
      rw [← Finset.sum_div]; refine div_le_div_of_nonneg_right ?_ Q48R_pos.le
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hsr := sum_range_nat_le_28_glue hR8
      have hR_le : (cert.R : ℝ) ≤ 8 := by exact_mod_cast hR8
      have hpos : 0 ≤ 1.01 * ((maxL1 : ℝ) / Q30R) + 2 / Q48R := by positivity
      have h1 : 4 * (∑ r ∈ range cert.R, (r : ℝ)) * (1.01 * ((maxL1 : ℝ) / Q30R) + 2 / Q48R) ≤
          112 * (1.01 * ((maxL1 : ℝ) / Q30R) + 2 / Q48R) := by
        calc _ ≤ (4 * 28) * (1.01 * ((maxL1 : ℝ) / Q30R) + 2 / Q48R) :=
            mul_le_mul_of_nonneg_right (by linarith only [hsr]) hpos
          _ = 112 * _ := by ring
      linarith only [h1, hR_le]
    exact add_le_add hA hB
  -- Step 2: Taylor approximation `BSN.headSumC` vs `expI (-zR - betaR * dInt^2) * sumTarget`
  have htEq : tR = tcR + δR := gridPoint_eq_tCenter_add cert m
  set maxGapZ48 := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul h96 maxDeltaIdx) (Nat.shiftLeft cert.maxGap80 16)) 144) 2
  have htayBound :
      ‖BSN.headSumC (1 / 2 + Complex.I * (tR : ℂ)) (cert.ν + 1) -
        expI (-zR - betaR * dInt ^ 2) * sumTarget‖ ≤ (taylorRad48 : ℝ) / (2 * Q48R) := by
    rw [headSumC_eq_sum_dirTerm, ← sum_bins_eq_Icc_glue hBinsPart]
    have hhdPosR : (duR cert / 2 : ℝ) ≠ 0 := by
      rw [← hhdR]
      have : (0 : ℝ) < halfDu96 := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hHalfDuLb)
      exact (div_pos this Q96R_pos).ne'
    have hsumTargetEq : expI (-zR - betaR * dInt ^ 2) * sumTarget =
        ∑ k ∈ range cert.K, ∑ n ∈ bins k,
          dirTerm tcR n * expI (-δR * (duR cert / 2 + (k : ℝ) * duR cert)) *
            ∑ r ∈ range cert.R, (-Complex.I * ((δR * (Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)) : ℝ) : ℂ)) ^ r / (Nat.factorial r : ℂ) := by
      dsimp only [sumTarget, targets]; rw [Finset.mul_sum]
      have hstep1 : ∀ r ∈ range cert.R,
          expI (-zR - betaR * dInt ^ 2) * (((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) *
            (expI (betaR * dInt ^ 2) * ∑ k ∈ range cert.K, expI (-dInt * (k : ℝ) * (duR cert * hR cert)) *
              binTarget tcR (duR cert / 2) (duR cert / 2 + (k : ℝ) * duR cert) (bins k) r)) =
          ∑ k ∈ range cert.K, ∑ n ∈ bins k,
            dirTerm tcR n * expI (-δR * (duR cert / 2 + (k : ℝ) * duR cert)) *
              ((-Complex.I * ((δR * (Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)) : ℝ) : ℂ)) ^ r / (Nat.factorial r : ℂ)) := by
        intro r _
        have hcancel : expI (-zR - betaR * dInt ^ 2) * expI (betaR * dInt ^ 2) = expI (-zR) := by
          rw [← expI_add]; exact congrArg expI (by ring)
        rw [show expI (-zR - betaR * dInt ^ 2) * (((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) *
            (expI (betaR * dInt ^ 2) * ∑ k ∈ range cert.K, expI (-dInt * (k : ℝ) * (duR cert * hR cert)) *
              binTarget tcR (duR cert / 2) (duR cert / 2 + (k : ℝ) * duR cert) (bins k) r)) =
            (expI (-zR - betaR * dInt ^ 2) * expI (betaR * dInt ^ 2)) *
              ((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) *
              ∑ k ∈ range cert.K, expI (-dInt * (k : ℝ) * (duR cert * hR cert)) *
                binTarget tcR (duR cert / 2) (duR cert / 2 + (k : ℝ) * duR cert) (bins k) r by ring,
          hcancel, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold binTarget; rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hphase : expI (-zR) * expI (-dInt * (k : ℝ) * (duR cert * hR cert)) =
            expI (-δR * (duR cert / 2 + (k : ℝ) * duR cert)) := by
          rw [← expI_add]; exact congrArg expI (by dsimp only [zR, δR]; ring)
        have hpow : (-Complex.I * (zR : ℂ)) ^ r * (((Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)) / (duR cert / 2) : ℝ) : ℂ) ^ r =
            (-Complex.I * ((δR * (Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)) : ℝ) : ℂ)) ^ r := by
          rw [← mul_pow]; refine congrArg (· ^ r) ?_
          rw [mul_assoc, ← Complex.ofReal_mul]
          refine congrArg (-Complex.I * ·) (congrArg Complex.ofReal ?_)
          dsimp only [zR]; rw [mul_assoc, mul_div_cancel₀ _ hhdPosR]
        calc expI (-zR) * ((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) *
              (expI (-dInt * (k : ℝ) * (duR cert * hR cert)) *
                (dirTerm tcR n * (((Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)) / (duR cert / 2) : ℝ) : ℂ) ^ r))
            = dirTerm tcR n * (expI (-zR) * expI (-dInt * (k : ℝ) * (duR cert * hR cert))) *
                (((-Complex.I * (zR : ℂ)) ^ r * (((Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)) / (duR cert / 2) : ℝ) : ℂ) ^ r) /
                  (Nat.factorial r : ℂ)) := by ring
          _ = _ := by rw [hphase, hpow]
      rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n _ => by rw [← Finset.mul_sum]
    rw [hsumTargetEq, ← Finset.sum_sub_distrib]
    have hmaxDeltaLe : Nat.mul h96 maxDeltaIdx ≤ 2 ^ 114 := by
      have hmulLe : Nat.mul h96 maxDeltaIdx * halfDu96 < 2 ^ 47 * 2 ^ 144 := by
        have hq : Nat.shiftRight Q48 1 = 2 ^ 47 := by unfold Q48; decide
        rw [hq, nat_shiftRight_div, nat_add_eq, nat_mul_eq] at hmaxZ
        exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).mp (by omega)
      have hmul2 : Nat.mul h96 maxDeltaIdx * 2 ^ 77 < 2 ^ 114 * 2 ^ 77 := by
        have h1 := Nat.mul_le_mul_left (Nat.mul h96 maxDeltaIdx) hHalfDuLb
        have h2 : (2 ^ 47 : Nat) * 2 ^ 144 = 2 ^ 114 * 2 ^ 77 := by decide
        exact lt_of_le_of_lt h1 (h2 ▸ hmulLe)
      exact (Nat.lt_of_mul_lt_mul_right hmul2).le
    have htermB : ∀ k ∈ range cert.K,
        ‖∑ n ∈ bins k, dirTerm tR n - ∑ n ∈ bins k,
          dirTerm tcR n * expI (-δR * (duR cert / 2 + (k : ℝ) * duR cert)) *
            ∑ r ∈ range cert.R, (-Complex.I * ((δR * (Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)) : ℝ) : ℂ)) ^ r / (Nat.factorial r : ℂ)‖ ≤
        ∑ n ∈ bins k, (1 / Real.sqrt n) * (((maxGapZ48 : ℝ) / Q48R) ^ cert.R / (Nat.factorial cert.R : ℝ)) := by
      intro k hk
      have hkLt := Finset.mem_range.mp hk
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      have hnB := hBinsPart.1 k hkLt n hn
      set uk := duR cert / 2 + (k : ℝ) * duR cert
      set ξ := Real.log n - uk
      have hdirSplit : dirTerm tR n = dirTerm tcR n * expI (-δR * uk) * expI (-δR * ξ) := by
        unfold dirTerm; rw [htEq, mul_assoc, mul_assoc, ← expI_add, ← expI_add]
        exact congrArg (((1 / Real.sqrt n : ℝ) : ℂ) * ·) (congrArg expI (by dsimp only [ξ]; ring))
      rw [hdirSplit, ← mul_sub, norm_mul, norm_mul, norm_dirTerm tcR hnB.1, norm_expI, mul_one]
      have hargLe : |δR * ξ| ≤ (maxGapZ48 : ℝ) / Q48R := by
        rw [abs_mul]
        have h1 : |δR| * |ξ| ≤ ((Nat.mul h96 maxDeltaIdx : Nat) : ℝ) / Q96R *
            (((Nat.shiftLeft cert.maxGap80 16 : Nat) : ℝ) / Q96R + 64 * ((n - 1 : Nat) : ℝ) / Q96R) := by
          have hδLe : |δR| ≤ ((Nat.mul h96 maxDeltaIdx : Nat) : ℝ) / Q96R := by
            rw [hδAbs]
            have hleN : δMag96 ≤ Nat.mul h96 maxDeltaIdx := by
              dsimp only [δMag96]; simp only [nat_mul_eq]; exact Nat.mul_le_mul_left h96 hdAbsLe
            exact div_le_div_of_nonneg_right (by exact_mod_cast hleN) Q96R_pos.le
          exact mul_le_mul hδLe (hBinsGap k hkLt n hn) (abs_nonneg _) (by positivity)
        have hpow : ((2 ^ 144 : Nat) : ℝ) * Q48R = Q96R * Q96R := by
          rw [Q48R_eq_pow48, Q96R_eq_pow96]; norm_num [← pow_add]
        have hsh := (nat_shiftRight_bounds (Nat.mul (Nat.mul h96 maxDeltaIdx) (Nat.shiftLeft cert.maxGap80 16)) 144).2
        have hpart1 : ((Nat.mul h96 maxDeltaIdx : Nat) : ℝ) / Q96R * (((Nat.shiftLeft cert.maxGap80 16 : Nat) : ℝ) / Q96R) ≤
            ((Nat.shiftRight (Nat.mul (Nat.mul h96 maxDeltaIdx) (Nat.shiftLeft cert.maxGap80 16)) 144 : Nat) : ℝ) / Q48R + 1 / Q48R := by
          rw [div_mul_div_comm, ← hpow, ← div_div, ← Nat.cast_mul, ← nat_mul_eq, ← add_div]
          exact div_le_div_of_nonneg_right hsh.le Q48R_pos.le
        have hpart2 : ((Nat.mul h96 maxDeltaIdx : Nat) : ℝ) / Q96R * (64 * ((n - 1 : Nat) : ℝ) / Q96R) ≤ 1 / Q48R := by
          have hnLeR : ((n - 1 : Nat) : ℝ) ≤ 80000 := by exact_mod_cast (show n - 1 ≤ 80000 by omega)
          have hmdR : ((Nat.mul h96 maxDeltaIdx : Nat) : ℝ) ≤ (2 ^ 114 : ℝ) := by exact_mod_cast hmaxDeltaLe
          rw [div_mul_div_comm, ← hpow, ← div_div]
          refine div_le_div_of_nonneg_right ?_ Q48R_pos.le
          rw [div_le_one (by positivity : (0 : ℝ) < ((2 ^ 144 : Nat) : ℝ))]
          have h1p : ((Nat.mul h96 maxDeltaIdx : Nat) : ℝ) * (64 * ((n - 1 : Nat) : ℝ)) ≤ (2 ^ 114 : ℝ) * (64 * 80000) :=
            mul_le_mul hmdR (by linarith only [hnLeR]) (by positivity) (by positivity)
          have hnum : (2 ^ 114 : ℝ) * (64 * 80000) ≤ ((2 ^ 144 : Nat) : ℝ) := by norm_num
          linarith only [h1p, hnum]
        dsimp only [maxGapZ48]; rw [nat_add_eq, Nat.cast_add, add_div]
        have h2div : ((2 : Nat) : ℝ) / Q48R = 1 / Q48R + 1 / Q48R := by push_cast; ring
        have hmulD : ((Nat.mul h96 maxDeltaIdx : Nat) : ℝ) / Q96R *
            (((Nat.shiftLeft cert.maxGap80 16 : Nat) : ℝ) / Q96R + 64 * ((n - 1 : Nat) : ℝ) / Q96R) =
            ((Nat.mul h96 maxDeltaIdx : Nat) : ℝ) / Q96R * (((Nat.shiftLeft cert.maxGap80 16 : Nat) : ℝ) / Q96R) +
            ((Nat.mul h96 maxDeltaIdx : Nat) : ℝ) / Q96R * (64 * ((n - 1 : Nat) : ℝ) / Q96R) := by ring
        linarith only [h1, hmulD, hpart1, hpart2, h2div]
      have htay0 := exp_neg_I_taylor_bound cert.R (δR * ξ)
      have htay : ‖expI (-δR * ξ) - ∑ r ∈ range cert.R, (-Complex.I * ((δR * ξ : ℝ) : ℂ)) ^ r / (Nat.factorial r : ℂ)‖ ≤
          |δR * ξ| ^ cert.R / (Nat.factorial cert.R : ℝ) := by
        simpa only [show expI (-δR * ξ) = Complex.exp (-Complex.I * ((δR * ξ : ℝ) : ℂ)) by
          unfold expI; exact congrArg Complex.exp (by push_cast; ring)] using htay0
      have hpowLe : |δR * ξ| ^ cert.R ≤ ((maxGapZ48 : ℝ) / Q48R) ^ cert.R :=
        pow_le_pow_left₀ (abs_nonneg _) hargLe cert.R
      exact mul_le_mul_of_nonneg_left (htay.trans (div_le_div_of_nonneg_right hpowLe (Nat.cast_nonneg _))) (by positivity)
    calc ‖∑ k ∈ range cert.K, (∑ n ∈ bins k, dirTerm tR n - _)‖
        ≤ ∑ k ∈ range cert.K, ∑ n ∈ bins k, (1 / Real.sqrt n) * (((maxGapZ48 : ℝ) / Q48R) ^ cert.R / (Nat.factorial cert.R : ℝ)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum htermB)
      _ = (∑ n ∈ Finset.Icc 1 cert.ν, (1 : ℝ) / Real.sqrt n) * (((maxGapZ48 : ℝ) / Q48R) ^ cert.R / (Nat.factorial cert.R : ℝ)) := by
          rw [sum_bins_eq_Icc_glue hBinsPart, ← Finset.sum_mul]
      _ ≤ (2 * Real.sqrt cert.ν) * (((maxGapZ48 : ℝ) / Q48R) ^ cert.R / (Nat.factorial cert.R : ℝ)) :=
          mul_le_mul_of_nonneg_right (sum_inv_sqrt_le cert.ν) (by positivity)
      _ ≤ (taylorRad48 : ℝ) / (2 * Q48R) := by
          have hsq : Real.sqrt cert.ν ≤ ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) := by
            have hlt : cert.ν < (Nat.sqrt cert.ν + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt cert.ν
            have hleR : (cert.ν : ℝ) ≤ ((Nat.sqrt cert.ν + 1 : Nat) : ℝ) ^ 2 := by exact_mod_cast hlt.le
            exact (Real.sqrt_le_sqrt hleR).trans (by rw [Real.sqrt_sq (Nat.cast_nonneg _), nat_add_eq])
          have hzp : ((maxGapZ48 : ℝ) / Q48R) ^ cert.R ≤ (zPow48Hi maxGapZ48 cert.R Q48 : ℝ) / Q48R := by
            simpa only [one_mul] using
              zPow48Hi_ge maxGapZ48 cert.R Q48 1 ((maxGapZ48 : ℝ) / Q48R)
                (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le) le_rfl (by norm_num)
                (by rw [show (Q48R : ℝ) = (Q48 : ℝ) from rfl, div_self Q48R_pos.ne'])
          have h1 : (2 * Real.sqrt cert.ν) * (((maxGapZ48 : ℝ) / Q48R) ^ cert.R / (Nat.factorial cert.R : ℝ)) ≤
              (4 * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) * (zPow48Hi maxGapZ48 cert.R Q48 : ℝ) / (factNat cert.R : ℝ)) / (2 * Q48R) := by
            rw [factNat_eq, show (4 * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) * (zPow48Hi maxGapZ48 cert.R Q48 : ℝ) / (Nat.factorial cert.R : ℝ)) / (2 * Q48R) =
              (2 * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ)) * (((zPow48Hi maxGapZ48 cert.R Q48 : ℝ) / Q48R) / (Nat.factorial cert.R : ℝ)) by ring]
            exact mul_le_mul (by linarith only [hsq]) (div_le_div_of_nonneg_right hzp (Nat.cast_nonneg _)) (by positivity) (by positivity)
          refine h1.trans (div_le_div_of_nonneg_right ?_ (by positivity))
          have hfacPos : 0 < factNat cert.R := by rw [factNat_eq]; exact Nat.factorial_pos cert.R
          set numTay := Nat.mul (Nat.mul 4 (Nat.add (Nat.sqrt cert.ν) 1)) (zPow48Hi maxGapZ48 cert.R Q48)
          have hd := (abs_le.mp (abs_nat_div_sub_le numTay (factNat cert.R) hfacPos)).1
          have hnum : (numTay : ℝ) = 4 * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) * (zPow48Hi maxGapZ48 cert.R Q48 : ℝ) := by
            dsimp only [numTay]; simp only [nat_mul_eq, Nat.cast_mul, Nat.cast_ofNat]
          have htayR : (taylorRad48 : ℝ) = ((numTay / factNat cert.R : Nat) : ℝ) + 4 := by
            rw [htayEq, nat_add_eq, Nat.cast_add, Nat.cast_ofNat]; rfl
          rw [← hnum, htayR]; linarith only [hd]
  -- Step 3: Sieve & combined error `≤ rawErr48 / Q48R`
  have hsieveBound : 3.3 * ∑ k ∈ range cert.K, binSieveErr tcR (bins k) ≤ (sieveErr48 : ℝ) / Q48R := by
    rw [show ∑ k ∈ range cert.K, binSieveErr tcR (bins k) =
        ∑ n ∈ Finset.Icc 1 cert.ν, (920 / Q48R + 130 * (tcR + 1) * Real.sqrt n / Q96R) from
      sum_bins_eq_Icc_glue hBinsPart _]
    have hsqNu : ∀ n ∈ Finset.Icc 1 cert.ν, Real.sqrt n ≤ ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) := by
      intro n hn
      have hnLe : (n : ℝ) ≤ (cert.ν : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
      have hlt : cert.ν < (Nat.sqrt cert.ν + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt cert.ν
      have hleR : (cert.ν : ℝ) ≤ ((Nat.sqrt cert.ν + 1 : Nat) : ℝ) ^ 2 := by exact_mod_cast hlt.le
      exact (Real.sqrt_le_sqrt (hnLe.trans hleR)).trans (by rw [Real.sqrt_sq (Nat.cast_nonneg _), nat_add_eq])
    set tcInt := Nat.shiftRight (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift
    have htcInt : tcR < (tcInt : ℝ) + 1 ∧ (tcInt : ℝ) ≤ tcR := by
      have hb := nat_shiftRight_bounds (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift
      have htcD : tcR = ((Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum) : Nat) : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ) := by
        dsimp only [tcR]; unfold tCenter gridPoint; rw [nat_add_eq, nat_mul_eq]
      rw [htcD]; exact ⟨hb.2, hb.1⟩
    have htc1 : tcR + 1 ≤ 1.03 * (tcInt : ℝ) := by
      have h100 : (100 : ℝ) ≤ (tcInt : ℝ) := by exact_mod_cast htcGe
      linarith only [htcInt.1, h100]
    have htermLe : ∑ n ∈ Finset.Icc 1 cert.ν, (920 / Q48R + 130 * (tcR + 1) * Real.sqrt n / Q96R) ≤
        (cert.ν : ℝ) * (920 / Q48R) + (cert.ν : ℝ) * (130 * (1.03 * (tcInt : ℝ)) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) / Q96R) := by
      calc _ ≤ ∑ _n ∈ Finset.Icc 1 cert.ν, (920 / Q48R + 130 * (1.03 * (tcInt : ℝ)) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) / Q96R) :=
            Finset.sum_le_sum fun n hn => add_le_add le_rfl (div_le_div_of_nonneg_right
              (mul_le_mul (by linarith only [htc1]) (hsqNu n hn) (Real.sqrt_nonneg _) (by positivity)) Q96R_pos.le)
        _ = (cert.ν : ℝ) * (920 / Q48R + 130 * (1.03 * (tcInt : ℝ)) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) / Q96R) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ = _ := by ring
    have h1 : 3.3 * ((cert.ν : ℝ) * (920 / Q48R)) ≤ ((Nat.mul cert.ν (Nat.shiftLeft 1 12) : Nat) : ℝ) / Q48R := by
      rw [nat_mul_eq, nat_shiftLeft_mul, one_mul, Nat.cast_mul, mul_div_assoc]
      rw [show (3.3 : ℝ) * ((cert.ν : ℝ) * (920 / Q48R)) = (cert.ν : ℝ) * (3036 / Q48R) by ring]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le) (Nat.cast_nonneg _)
    have h2 : 3.3 * ((cert.ν : ℝ) * (130 * (1.03 * (tcInt : ℝ)) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) / Q96R)) ≤
        ((Nat.shiftRight (Nat.mul (Nat.mul tcInt cert.ν) (Nat.add (Nat.sqrt cert.ν) 1)) 38 : Nat) : ℝ) / Q48R + 1 / Q48R := by
      have hsh := (nat_shiftRight_bounds (Nat.mul (Nat.mul tcInt cert.ν) (Nat.add (Nat.sqrt cert.ν) 1)) 38).2
      have hpow : ((2 ^ 38 : Nat) : ℝ) * Q48R * 1024 = Q96R := by
        rw [Q48R_eq_pow48, Q96R_eq_pow96]; norm_num [← pow_add]
      have hle : 3.3 * ((cert.ν : ℝ) * (130 * (1.03 * (tcInt : ℝ)) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) / Q96R)) ≤
          ((Nat.mul (Nat.mul tcInt cert.ν) (Nat.add (Nat.sqrt cert.ν) 1) : Nat) : ℝ) / ((2 ^ 38 : Nat) : ℝ) / Q48R := by
        rw [div_div, show ((2 ^ 38 : Nat) : ℝ) * Q48R = Q96R / 1024 by linarith only [hpow], div_div_eq_mul_div,
          nat_mul_eq, nat_mul_eq, Nat.cast_mul, Nat.cast_mul]
        rw [show 3.3 * ((cert.ν : ℝ) * (130 * (1.03 * (tcInt : ℝ)) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) / Q96R)) =
            441.87 * ((tcInt : ℝ) * (cert.ν : ℝ) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ)) / Q96R by ring]
        refine div_le_div_of_nonneg_right ?_ Q96R_pos.le
        have hnn : 0 ≤ (tcInt : ℝ) * (cert.ν : ℝ) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) := by positivity
        linarith only [hnn]
      have hshD := div_le_div_of_nonneg_right hsh.le Q48R_pos.le
      rw [add_div] at hshD; linarith only [hle, hshD]
    rw [hsieveEq]; simp only [nat_add_eq, Nat.cast_add, add_div]
    have h4096 : (1 : ℝ) / Q48R ≤ ((4096 : Nat) : ℝ) / Q48R := div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
    linarith only [htermLe, h1, h2, h4096]
  have hHeadDist : ‖expI (-zR - betaR * dInt ^ 2) * cn48Val rawC -
      BSN.headSumC (1 / 2 + Complex.I * (tR : ℂ)) (cert.ν + 1)‖ ≤ (rawErr48 : ℝ) / Q48R := by
    have h1 : ‖expI (-zR - betaR * dInt ^ 2) * cn48Val rawC -
        expI (-zR - betaR * dInt ^ 2) * sumTarget‖ = ‖cn48Val rawC - sumTarget‖ := by
      rw [← mul_sub, norm_mul, norm_expI, one_mul]
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (expI (-zR - betaR * dInt ^ 2) * cn48Val rawC)
      (expI (-zR - betaR * dInt ^ 2) * sumTarget)
      (BSN.headSumC (1 / 2 + Complex.I * (tR : ℂ)) (cert.ν + 1))
    rw [h1, norm_sub_rev (expI (-zR - betaR * dInt ^ 2) * sumTarget)] at htri
    have hq2 : (2 : ℝ) / Q48R ≤ 1 := by unfold Q48R Q48; norm_num
    have hconv : (524288 : ℝ) ≤ (maxConvErr48 : ℝ) := by
      have : 524288 ≤ maxConvErr48 := le_trans (by calc 524288 = 2 * 1 * 2 ^ 18 := by decide
        _ ≤ 2 * cert.K * 2 ^ 18 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK1))
        (le_trans (Nat.le_add_right _ 1024) hConvGe)
      exact_mod_cast this
    have hextra : 2 * ((112 * (1.01 * ((maxL1 : ℝ) / Q30R) + 2 / Q48R) + 12) / Q48R) ≤
        2.7 * ((maxConvErr48 : ℝ) / Q48R) := by
      rw [← mul_div_assoc (2 : ℝ), ← mul_div_assoc (2.7 : ℝ)]
      refine div_le_div_of_nonneg_right ?_ Q48R_pos.le
      linarith only [hmaxL1R, hq2, hconv]
    have htot2 : 2 * ‖cn48Val rawC - sumTarget‖ + 2 * ‖BSN.headSumC (1 / 2 + Complex.I * (tR : ℂ)) (cert.ν + 1) -
        expI (-zR - betaR * dInt ^ 2) * sumTarget‖ ≤
        ((taylorRad48 + 6 * maxConvErr48 + sieveErr48 : Nat) : ℝ) / Q48R := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div, mul_div_assoc]
      have hconv0 : 0 ≤ (maxConvErr48 : ℝ) / Q48R := by positivity
      dsimp only [ordErr] at hrawErr
      have htay2 : 2 * ‖BSN.headSumC (1 / 2 + Complex.I * (tR : ℂ)) (cert.ν + 1) -
          expI (-zR - betaR * dInt ^ 2) * sumTarget‖ ≤ (taylorRad48 : ℝ) / Q48R := by
        have h := mul_le_mul_of_nonneg_left htayBound (by norm_num : (0 : ℝ) ≤ 2)
        have h2d : 2 * ((taylorRad48 : ℝ) / (2 * Q48R)) = (taylorRad48 : ℝ) / Q48R := by ring
        linarith only [h, h2d]
      linarith only [hrawErr, hextra, htay2, hsieveBound, hconv0]
    have hdiv2 : ‖cn48Val rawC - sumTarget‖ + ‖BSN.headSumC (1 / 2 + Complex.I * (tR : ℂ)) (cert.ν + 1) -
        expI (-zR - betaR * dInt ^ 2) * sumTarget‖ ≤
        ((taylorRad48 + 6 * maxConvErr48 + sieveErr48 : Nat) : ℝ) / (2 * Q48R) := by
      have h2d : ((taylorRad48 + 6 * maxConvErr48 + sieveErr48 : Nat) : ℝ) / (2 * Q48R) =
          (((taylorRad48 + 6 * maxConvErr48 + sieveErr48 : Nat) : ℝ) / Q48R) / 2 := by ring
      linarith only [htot2, h2d]
    have hcast : ((taylorRad48 + 6 * maxConvErr48 + sieveErr48 : Nat) : ℝ) =
        (taylorRad48 : ℝ) + 6 * (maxConvErr48 : ℝ) + (sieveErr48 : ℝ) := by push_cast; ring
    rw [hcast] at hdiv2
    exact htri.trans (hdiv2.trans hrawErrGe)
  -- Step 4: Multiply by `expI ((log ν / 2) * tR)` and compare with `sVal`!
  set φF := ((logNu.divPow2 1).mul (F128.ofRat false (cert.t0Num + m * cert.hNum) (1 <<< cert.tShift))).sub
    ((((F128.ofRat false cert.hNum (1 <<< cert.tShift)).smul ((m : Int) - (cert.cIdx : Int))).mul
      (F128.ofRat false cert.duNum (1 <<< (cert.duShift + 1)))).add
      ((F128.ofRat false halfAlpha96 (1 <<< 96)).smul (((m : Int) - (cert.cIdx : Int)) * ((m : Int) - (cert.cIdx : Int)))))
  cases hCS : cosSin128 φF with
  | none => rw [hCS] at hok; cases hok
  | some cs =>
    rw [hCS] at hok; dsimp only at hok
    have hDiffLe := Nat.le_of_ble_eq_true hok
    have hsh1 : ∀ k : Nat, 1 <<< k = 2 ^ k := fun k => by rw [Nat.shiftLeft_eq, one_mul]
    have htFE : (F128.ofRat false (cert.t0Num + m * cert.hNum) (1 <<< cert.tShift)).Encloses tR := by
      rw [hsh1]; simpa [tR, gridPoint, sfrac_false_div] using
        F128.ofRat_encloses (Nat.pow_pos (by decide : 0 < 2)) false (a := cert.t0Num + m * cert.hNum)
    have hhFE : (F128.ofRat false cert.hNum (1 <<< cert.tShift)).Encloses (hR cert) := by
      rw [hsh1]; simpa [hR, sfrac_false_div] using
        F128.ofRat_encloses (Nat.pow_pos (by decide : 0 < 2)) false (a := cert.hNum)
    have hduHalfFE : (F128.ofRat false cert.duNum (1 <<< (cert.duShift + 1))).Encloses (duR cert / 2) := by
      rw [hsh1]
      have h1 := F128.ofRat_encloses (Nat.pow_pos (n := cert.duShift + 1) (by decide : 0 < 2)) false (a := cert.duNum)
      convert h1 using 1; unfold duR; rw [sfrac_false_div, pow_succ, Nat.cast_mul]; push_cast; ring
    have hbetaFE : (F128.ofRat false halfAlpha96 (1 <<< 96)).Encloses betaR := by
      rw [hsh1]; simpa [betaR, Q96R, sfrac_false_div] using
        F128.ofRat_encloses (Nat.pow_pos (n := 96) (by decide : 0 < 2)) false (a := halfAlpha96)
    have hδFE : ((F128.ofRat false cert.hNum (1 <<< cert.tShift)).smul ((m : Int) - (cert.cIdx : Int))).Encloses δR := by
      simpa [δR, dInt] using F128.smul_encloses ((m : Int) - (cert.cIdx : Int)) hhFE
    have hquadFE : ((F128.ofRat false halfAlpha96 (1 <<< 96)).smul
        (((m : Int) - (cert.cIdx : Int)) * ((m : Int) - (cert.cIdx : Int)))).Encloses (betaR * dInt ^ 2) := by
      have h1 := F128.smul_encloses (((m : Int) - (cert.cIdx : Int)) * ((m : Int) - (cert.cIdx : Int))) hbetaFE
      convert h1 using 1; dsimp only [dInt]; push_cast; ring
    have hφFE : φF.Encloses ((Real.log (cert.ν : ℝ) / 2) * tR - (zR + betaR * dInt ^ 2)) :=
      F128.sub_encloses (F128.mul_encloses (by simpa [pow_one] using F128.divPow2_encloses 1 hlogNu) htFE)
        (F128.add_encloses (F128.mul_encloses hδFE hduHalfFE) hquadFE)
    have hcsE := cosSin128_encloses hφFE hCS
    have hcsCE : C128.Encloses cs (expI ((Real.log (cert.ν : ℝ) / 2) * tR - (zR + betaR * dInt ^ 2))) :=
      ⟨by simpa [expI_re] using hcsE.1, by simpa [expI_im] using hcsE.2⟩
    have hrawCE : C128.Encloses (n48ToF128 rawC.re, n48ToF128 rawC.im) (cn48Val rawC) :=
      ⟨by simpa [cn48Val_re] using n48ToF128_encloses rawC.re,
       by simpa [cn48Val_im] using n48ToF128_encloses rawC.im⟩
    have hrotE := C128.mul_encloses hcsCE hrawCE
    set rotC := expI ((Real.log (cert.ν : ℝ) / 2) * tR - (zR + betaR * dInt ^ 2)) * cn48Val rawC
    have hsValDiff : ‖cn48Val sVal - rotC‖ ≤
        ((((n48ToF128 sVal.re).sub (C128.mul cs (n48ToF128 rawC.re, n48ToF128 rawC.im)).1).absBound +
          ((n48ToF128 sVal.im).sub (C128.mul cs (n48ToF128 rawC.re, n48ToF128 rawC.im)).2).absBound : Nat) : ℝ) / (Q : Nat) := by
      have hre := F128.abs_le_absBound (F128.sub_encloses (n48ToF128_encloses sVal.re) hrotE.1)
      have him := F128.abs_le_absBound (F128.sub_encloses (n48ToF128_encloses sVal.im) hrotE.2)
      have h1 := Complex.norm_le_abs_re_add_abs_im (cn48Val sVal - rotC)
      simp only [Complex.sub_re, Complex.sub_im, cn48Val_re, cn48Val_im] at h1
      rw [Nat.cast_add, add_div]; linarith only [hre, him, h1]
    have hRotHead : ‖rotC - centeredMainPoly cert.ν tR‖ ≤ (rawErr48 : ℝ) / Q48R := by
      rw [centeredMainPoly_eq_expI_mul_headSumC]
      have heq : rotC = expI ((Real.log (cert.ν : ℝ) / 2) * tR) *
          (expI (-zR - betaR * dInt ^ 2) * cn48Val rawC) := by
        dsimp only [rotC]; rw [← mul_assoc, ← expI_add]
        exact congrArg (· * cn48Val rawC) (congrArg expI (by ring))
      rw [heq, ← mul_sub, norm_mul, norm_expI, one_mul]
      exact hHeadDist
    have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
    have hQpow := Q_eq_Q48_mul_pow80
    have h2_80_ne : ((2 ^ 80 : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide : 0 < 2)).ne'
    have hFin : ((((n48ToF128 sVal.re).sub (C128.mul cs (n48ToF128 rawC.re, n48ToF128 rawC.im)).1).absBound +
        ((n48ToF128 sVal.im).sub (C128.mul cs (n48ToF128 rawC.re, n48ToF128 rawC.im)).2).absBound : Nat) : ℝ) / (Q : Nat) +
        (rawErr48 : ℝ) / Q48R ≤ (epsGrid48 : ℝ) / Q48R := by
      have h1 : (rawErr48 : ℝ) / Q48R = ((rawErr48 <<< 80 : Nat) : ℝ) / (Q : Nat) := by
        rw [Nat.shiftLeft_eq, Nat.cast_mul, hQpow, mul_div_mul_right _ _ h2_80_ne]
      have h2 : (epsGrid48 : ℝ) / Q48R = ((epsGrid48 <<< 80 : Nat) : ℝ) / (Q : Nat) := by
        rw [Nat.shiftLeft_eq, Nat.cast_mul, hQpow, mul_div_mul_right _ _ h2_80_ne]
      rw [h1, h2, ← add_div, ← Nat.cast_add]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hDiffLe) hQR.le
    exact (norm_sub_le_norm_sub_add_norm_sub (cn48Val sVal) rotC (centeredMainPoly cert.ν tR)).trans
      (by linarith only [hsValDiff, hRotHead, hFin])

private theorem checkGridStencilOSFFTAux_sound
    {cert : OSWindowCert} {logNu : F128} {core : BluesteinCore}
    {bigs : List Nat} {sums : List (Nat × Nat)}
    {kBaBc2 halfDu96 h96 halfAlpha96 rawErr48 epsGrid48 : Nat}
    (hOne : ∀ m sVal,
      checkOneGridSampleOSFFT cert logNu core bigs sums kBaBc2 halfDu96 h96 halfAlpha96 rawErr48 epsGrid48 m sVal = true →
      ‖cn48Val sVal - centeredMainPoly cert.ν (gridPoint cert m)‖ ≤ (epsGrid48 : ℝ) / Q48R) :
    ∀ (mCur : Nat) (sGrid : List CN48),
      checkGridStencilOSFFTAux cert logNu core bigs sums kBaBc2 halfDu96 h96 halfAlpha96 rawErr48 epsGrid48 mCur sGrid = true →
      ∀ (j : Nat) (hj : j < sGrid.length),
        ‖cn48Val (sGrid[j]'hj) - centeredMainPoly cert.ν (gridPoint cert (mCur + j))‖ ≤ (epsGrid48 : ℝ) / Q48R
  | _, [], _, j, hj => by simp at hj
  | mCur, s :: ss, hok, j, hj => by
    unfold checkGridStencilOSFFTAux at hok
    simp only [Bool.and_eq_true] at hok
    cases j with
    | zero => simpa using hOne mCur s hok.1
    | succ j' =>
      simpa [show mCur + (j' + 1) = mCur + 1 + j' by omega] using
        checkGridStencilOSFFTAux_sound hOne (mCur + 1) ss hok.2 j' (by simp at hj; omega)

/-- **Certified OS-FFT Grid Stencil Soundness Theorem**:
    Given a verified `core` (`buildBluesteinCore`) and `pb` (`hPbSpec`, the exact same spec
    hypothesis used by `checkOSWindowWithCoreV53_zeros`), `checkGridStencilsOSFFT = true` certifies
    `hGridAcc` for EVERY stencil `(mStart, sGrid) ∈ stencils` against `centeredMainPoly cert.ν`! -/
theorem checkGridStencilsOSFFT_sound
    {cert : OSWindowCert} {core : BluesteinCore} {pb : PackBundle}
    {logNu : F128} {epsGrid48 : Nat} {stencils : List (Nat × List CN48)}
    (hlogNu : logNu.Encloses (Real.log (cert.ν : ℝ)))
    (hCore : buildBluesteinCore (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
      (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) cert.K cert.M cert.cIdx = some core)
    (hPbSpec : ∀ (_hR8 : cert.R ≤ 8) (_hK1 : 1 ≤ cert.K) (_hKLe : cert.K ≤ 65536) (_hνLe : cert.ν ≤ 80000)
      (_hShift : cert.tShift ≤ 80) (_hduShift : cert.duShift ≤ 80) (_hM1 : 1 ≤ cert.M) (_hcIdx : cert.cIdx < cert.M)
      (_hν1 : 1 ≤ cert.ν) (_hνGe4 : 4 ≤ cert.ν)
      (_hAlphaLe : Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96 ≤ 2 ^ 100)
      (_hHalfDuLb : 2 ^ 77 ≤ Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)
      (_hHalfDuUb : Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1 ≤ 2 ^ 98)
      (_hgapDiv : Nat.shiftLeft cert.maxGap80 16 ≤
        Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift) / 2 +
        (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift) / 2) / 1024)
      (_htcLe : tCenter cert ≤ 40000000001),
      let beta96 := Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) 1
      ∃ bins : Nat → Finset Nat,
        pb.kIdx = cert.K ∧
        (∀ k < cert.K, ∀ m ∈ bins k, 1 ≤ m ∧ m ≤ cert.ν) ∧
        (∀ k < cert.K, ∀ m ∈ bins k,
          |Real.log m - (duR cert / 2 + (k : ℝ) * (2 * (duR cert / 2)))| ≤
            ((Nat.shiftLeft cert.maxGap80 16 : Nat) : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R) ∧
        (∀ k1 < cert.K, ∀ k2 < cert.K, k1 ≠ k2 → Disjoint (bins k1) (bins k2)) ∧
        (∀ m, 1 ≤ m → m ≤ cert.ν → ∃ k < cert.K, m ∈ bins k) ∧
        pb.Good (tCenter cert) (duR cert / 2) ((beta96 : ℝ) / Q96R) cert.R bins)
    (hok : checkGridStencilsOSFFT cert core pb logNu epsGrid48 stencils = true) :
    ∀ st ∈ stencils, ∀ (j : Nat) (hj : j < st.2.length),
      ‖cn48Val (st.2[j]'hj) -
        centeredMainPoly cert.ν (((cert.t0Num : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ)) +
          ((st.1 + j : Nat) : ℝ) * ((cert.hNum : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ)))‖ ≤
        (epsGrid48 : ℝ) / Q48R := by
  unfold checkGridStencilsOSFFT at hok; dsimp only at hok
  split at hok
  · cases hok
  rename_i hG1
  have hG1' := eq_true_of_not_neg hG1
  simp only [Bool.and_eq_true, beq_iff_eq] at hG1'
  have hA12 := hG1'.1; have hA11 := hA12.1; have hA10 := hA11.1
  have hduShb := hA10.2; have hA9 := hA10.1
  have hShb := hA9.2; have hA8 := hA9.1
  have hνLeb := hA8.2; have hA7 := hA8.1
  have hν4b := hA7.2; have hA6 := hA7.1
  have hcIdxb := hA6.2; have hA5 := hA6.1
  have hMLeb := hA5.2; have hA4 := hA5.1
  have hM1b := hA4.2; have hA3 := hA4.1
  have hKLeb := hA3.2; have hA2 := hA3.1
  have hK1b := hA2.2; have hA1 := hA2.1
  have hR8b := hA1.2; have hR1b := hA1.1
  clear hG1' hA12 hA11 hA10 hA9 hA8 hA7 hA6 hA5 hA4 hA3 hA2 hA1
  have hR1 : 1 ≤ cert.R := Nat.le_of_ble_eq_true hR1b
  have hR8 : cert.R ≤ 8 := Nat.le_of_ble_eq_true hR8b
  have hK1 : 1 ≤ cert.K := Nat.le_of_ble_eq_true hK1b
  have hKLe : cert.K ≤ 65536 := Nat.le_of_ble_eq_true hKLeb
  have hM1 : 1 ≤ cert.M := Nat.le_of_ble_eq_true hM1b
  have hMLe : cert.M ≤ 65536 := Nat.le_of_ble_eq_true hMLeb
  have hcIdx : cert.cIdx < cert.M := Nat.blt_eq.mp hcIdxb
  have hν4 : 4 ≤ cert.ν := Nat.le_of_ble_eq_true hν4b
  have hνLe : cert.ν ≤ 80000 := Nat.le_of_ble_eq_true hνLeb
  have hShift : cert.tShift ≤ 80 := Nat.le_of_ble_eq_true hShb
  have hduShift : cert.duShift ≤ 80 := Nat.le_of_ble_eq_true hduShb
  split at hok
  · cases hok
  rename_i hG2
  have hG2' := eq_true_of_not_neg hG2
  simp only [Bool.and_eq_true] at hG2'
  have hAlphaLeB := hG2'.2; have hB6 := hG2'.1
  have hmaxGapZB := hB6.2; have hB5 := hB6.1
  have hmaxZB := hB5.2; have hB4 := hB5.1
  have hgapB := hB4.2; have hB3 := hB4.1
  have hHalfDuUbB := hB3.2; have hB2 := hB3.1
  have hHalfDuLbB := hB2.2; have hB1 := hB2.1
  have htcLeB := hB1.2; have htcGeB := hB1.1
  clear hG2' hB6 hB5 hB4 hB3 hB2 hB1
  have htcGe : 100 ≤ Nat.shiftRight (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift :=
    Nat.le_of_ble_eq_true htcGeB
  have htcIntLe : Nat.shiftRight (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift ≤ 40000000000 :=
    Nat.le_of_ble_eq_true htcLeB
  have hHalfDuLb : 2 ^ 77 ≤ Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1 := by
    simpa [nat_shiftLeft_mul, one_mul] using Nat.le_of_ble_eq_true hHalfDuLbB
  have hHalfDuUb : Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1 ≤ 2 ^ 98 := by
    simpa [nat_shiftLeft_mul, one_mul] using Nat.le_of_ble_eq_true hHalfDuUbB
  have hAlphaLe : Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
      (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96 ≤ 2 ^ 100 := by
    simpa [nat_shiftLeft_mul, one_mul] using Nat.le_of_ble_eq_true hAlphaLeB
  have hgapDiv : Nat.shiftLeft cert.maxGap80 16 ≤
      Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift) / 2 +
      (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift) / 2) / 1024 := by
    have h := Nat.le_of_ble_eq_true hgapB
    rw [nat_add_eq, nat_shiftRight_div, nat_shiftRight_div, pow_one,
      show (2 : Nat) ^ 10 = 1024 by decide] at h
    exact h
  have htcLe : tCenter cert ≤ 40000000001 := by
    have hb := (nat_shiftRight_bounds (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift).2
    have h1 : ((Nat.shiftRight (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift : Nat) : ℝ) ≤ 40000000000 := by
      exact_mod_cast htcIntLe
    rw [nat_add_eq, nat_mul_eq] at hb h1
    unfold tCenter gridPoint; linarith only [hb, h1]
  split at hok
  · cases hok
  rename_i hL1B
  have hmaxL1 : maxL1Aux (collectConvOrders cert.R cert.K core.pConv (!Nat.beq pb.slotInChunk 0) pb) 0 ≤ Nat.shiftLeft 1000 30 :=
    Nat.le_of_ble_eq_true (eq_true_of_not_neg hL1B)
  set h96 := Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift)
  set du96 := Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)
  set halfDu96 := Nat.shiftRight du96 1
  set alpha96 := Nat.shiftRight (Nat.mul du96 h96) 96
  set halfAlpha96 := Nat.shiftRight alpha96 1
  obtain ⟨_, _, _, _, _, _, _, _, _, hcoreBeta, _, cRe, cIm, hpConv, hwConv, hcBound, hcErr⟩ :=
    buildBluesteinCore_spec hCore
  obtain ⟨bins, hpbK, hBinsB, hBinsGap0, hBinsDisj, hBinsCov, hpbGood0⟩ :=
    hPbSpec hR8 hK1 hKLe hνLe hShift hduShift hM1 hcIdx (by omega) hν4 hAlphaLe hHalfDuLb hHalfDuUb hgapDiv htcLe
  have hpbGood : pb.Good (tCenter cert) (duR cert / 2) ((core.beta96 : ℝ) / Q96R) cert.R bins := by
    rw [hcoreBeta]; exact hpbGood0
  have hdu96R : (du96 : ℝ) / Q96R = duR cert := by
    dsimp only [du96]; unfold duR Q96R
    rw [nat_shiftLeft_mul, nat_sub_eq, Nat.cast_mul, Nat.cast_pow]
    have hpow : ((2 ^ 96 : Nat) : ℝ) = (2 : ℝ) ^ cert.duShift * (2 : ℝ) ^ (96 - cert.duShift) := by
      rw [← pow_add, show cert.duShift + (96 - cert.duShift) = 96 by omega]; norm_cast
    rw [hpow, Nat.cast_ofNat, mul_div_mul_right _ _ (by positivity), Nat.cast_pow, Nat.cast_ofNat]
  have hh96R : (h96 : ℝ) / Q96R = hR cert := by
    dsimp only [h96]; unfold hR Q96R
    rw [nat_shiftLeft_mul, nat_sub_eq, Nat.cast_mul, Nat.cast_pow]
    have hpow : ((2 ^ 96 : Nat) : ℝ) = (2 : ℝ) ^ cert.tShift * (2 : ℝ) ^ (96 - cert.tShift) := by
      rw [← pow_add, show cert.tShift + (96 - cert.tShift) = 96 by omega]; norm_cast
    rw [hpow, Nat.cast_ofNat, mul_div_mul_right _ _ (by positivity), Nat.cast_pow, Nat.cast_ofNat]
  have hduEven : du96 = 2 * halfDu96 := by
    dsimp only [du96, halfDu96]
    rw [nat_shiftLeft_mul, nat_shiftRight_div, pow_one, nat_sub_eq]
    have hpow : 2 ^ (96 - cert.duShift) = 2 ^ (96 - cert.duShift - 1) * 2 := by
      rw [← Nat.pow_succ]; congr 1; omega
    rw [hpow, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide), Nat.mul_comm]
  have hhdR : (halfDu96 : ℝ) / Q96R = duR cert / 2 := by
    rw [← hdu96R]
    conv_rhs => rw [hduEven]
    rw [Nat.cast_mul]; push_cast; ring
  have hduAlpha : |2 * ((core.beta96 : ℝ) / Q96R) - (2 * (duR cert / 2)) * hR cert| ≤ 2 / Q96R := by
    have hsh := abs_nat_shiftRight_sub_le (Nat.mul du96 h96) 96
    have hA : |(alpha96 : ℝ) / Q96R - duR cert * hR cert| ≤ 1 / Q96R := by
      have heq : (alpha96 : ℝ) / Q96R - duR cert * hR cert =
          ((alpha96 : ℝ) - ((Nat.mul du96 h96 : Nat) : ℝ) / Q96R) / Q96R := by
        rw [← hdu96R, ← hh96R, nat_mul_eq, Nat.cast_mul]; ring
      rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hsh Q96R_pos.le
    have hB : |2 * ((core.beta96 : ℝ) / Q96R) - (alpha96 : ℝ) / Q96R| ≤ 1 / Q96R := by
      have hb : 2 * core.beta96 ≤ alpha96 ∧ alpha96 ≤ 2 * core.beta96 + 1 := by
        rw [hcoreBeta, nat_shiftRight_div, pow_one]; omega
      have h1 : 2 * (core.beta96 : ℝ) ≤ (alpha96 : ℝ) := by exact_mod_cast hb.1
      have h2 : (alpha96 : ℝ) ≤ 2 * (core.beta96 : ℝ) + 1 := by exact_mod_cast hb.2
      rw [show 2 * ((core.beta96 : ℝ) / Q96R) - (alpha96 : ℝ) / Q96R = (2 * (core.beta96 : ℝ) - (alpha96 : ℝ)) / Q96R by ring,
        abs_div, abs_of_pos Q96R_pos]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith only [h2], by linarith only [h1]⟩) Q96R_pos.le
    rw [show 2 * (duR cert / 2) = duR cert by ring]
    exact (abs_sub_le (2 * ((core.beta96 : ℝ) / Q96R)) ((alpha96 : ℝ) / Q96R) (duR cert * hR cert)).trans
      (by linarith only [hA, hB])
  have hBinSum : ∀ r < cert.R,
      ∑ k ∈ range cert.K, ‖binTarget (tCenter cert) (duR cert / 2)
        (duR cert / 2 + (k : ℝ) * (2 * (duR cert / 2))) (bins k) r‖ ≤ 580 := by
    intro r hr
    have h1 : ∀ k ∈ range cert.K,
        ‖binTarget (tCenter cert) (duR cert / 2)
          (duR cert / 2 + (k : ℝ) * (2 * (duR cert / 2))) (bins k) r‖ ≤
        ∑ n ∈ bins k, (1 / Real.sqrt n) * (1.002 : ℝ) ^ 7 := by
      intro k hk; have hkLt := Finset.mem_range.mp hk
      unfold binTarget; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      have hnB := hBinsB k hkLt n hn
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_dirTerm _ hnB.1]
      have hscaled : |(Real.log n - (duR cert / 2 + (k : ℝ) * (2 * (duR cert / 2)))) / (duR cert / 2)| ≤ 1.002 := by
        have hduHalfPosR : 0 < duR cert / 2 := by
          rw [← hhdR]; exact div_pos (Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hHalfDuLb)) Q96R_pos
        rw [abs_div, abs_of_pos hduHalfPosR, div_le_iff₀ hduHalfPosR]
        have h1m : ((Nat.shiftLeft cert.maxGap80 16 : Nat) : ℝ) / Q96R ≤ 1.001 * (duR cert / 2) := by
          rw [← hhdR, ← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ Q96R_pos.le
          have h1n : ((Nat.shiftLeft cert.maxGap80 16 : Nat) : ℝ) ≤ (halfDu96 : ℝ) + ((halfDu96 / 1024 : Nat) : ℝ) := by
            have hdEq : du96 / 2 = halfDu96 := by rw [hduEven]; omega
            rw [hdEq] at hgapDiv; exact_mod_cast hgapDiv
          have h2n : ((halfDu96 / 1024 : Nat) : ℝ) ≤ (halfDu96 : ℝ) / 1024 := by
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1024)]; exact_mod_cast Nat.div_mul_le_self halfDu96 1024
          linarith only [h1n, h2n]
        have h2m : 64 * ((n - 1 : Nat) : ℝ) / Q96R ≤ 0.001 * (duR cert / 2) := by
          rw [← hhdR, ← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ Q96R_pos.le
          have hnR : ((n - 1 : Nat) : ℝ) ≤ 80000 := by exact_mod_cast (show n - 1 ≤ 80000 by omega)
          have hduR : (2 ^ 77 : ℝ) ≤ (halfDu96 : ℝ) := by exact_mod_cast hHalfDuLb
          have hnum : (64 : ℝ) * 80000 ≤ 0.001 * (2 ^ 77 : ℝ) := by norm_num
          linarith only [hnR, hduR, hnum]
        linarith only [hBinsGap0 k hkLt n hn, h1m, h2m]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _) hscaled r).trans
        (pow_le_pow_right₀ (by norm_num) (by omega : r ≤ 7))) (by positivity)
    calc _ ≤ ∑ k ∈ range cert.K, ∑ n ∈ bins k, (1 / Real.sqrt n) * (1.002 : ℝ) ^ 7 := Finset.sum_le_sum h1
      _ = (∑ n ∈ Finset.Icc 1 cert.ν, (1 : ℝ) / Real.sqrt n) * (1.002 : ℝ) ^ 7 := by
          rw [sum_bins_eq_Icc_glue ⟨hBinsB, hBinsDisj, hBinsCov⟩, ← Finset.sum_mul]
      _ ≤ (2 * Real.sqrt cert.ν) * (1.002 : ℝ) ^ 7 := mul_le_mul_of_nonneg_right (sum_inv_sqrt_le cert.ν) (by positivity)
      _ ≤ (2 * 285) * (1.002 : ℝ) ^ 7 := by
          have hsq : Real.sqrt cert.ν ≤ 285 := by
            have hνR : (cert.ν : ℝ) ≤ (285 : ℝ) ^ 2 := by
              have h80 : (cert.ν : ℝ) ≤ 80000 := by exact_mod_cast hνLe
              linarith only [h80]
            exact (Real.sqrt_le_sqrt hνR).trans (by rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 285)])
          exact mul_le_mul_of_nonneg_right (by linarith only [hsq]) (by positivity)
      _ ≤ 580 := by norm_num
  set convProds := collectConvOrders cert.R cert.K core.pConv (!Nat.beq pb.slotInChunk 0) pb
  set maxL1 := maxL1Aux convProds 0
  set maxConvErr48 := maxConvErrAux convProds 0
  set bigs := extractBigs convProds
  set sums := extractSums convProds
  have hlenP : convProds.length = cert.R := collectConvOrders_len_glue hR8
  have hConvGe : 2 * cert.K * 2 ^ 18 + 1024 ≤ maxConvErr48 := by
    have h0lt : 0 < convProds.length := by omega
    have hge0 := (maxConvErrAux_ge_glue convProds 0).2 convProds[0] (List.getElem_mem h0lt)
    have h0eq : convProds[0] = finalizeOrder cert.K core.pConv (!Nat.beq pb.slotInChunk 0) (pb.getSt 0) :=
      collectConvOrders_get_glue hR8 0 (by omega)
    rw [h0eq] at hge0; unfold finalizeOrder at hge0; dsimp only at hge0
    simp only [nat_add_eq, nat_mul_eq, nat_shiftLeft_mul, one_mul] at hge0; omega
  have hOne : ∀ m sVal,
      checkOneGridSampleOSFFT cert logNu core bigs sums
        (Nat.mul (Nat.mul (Nat.mul 2 cert.K) KRON_BA) KRON_BC) halfDu96 h96 halfAlpha96
        ((Nat.add (Nat.add (Nat.add (Nat.div (Nat.mul (Nat.mul 4 (Nat.add (Nat.sqrt cert.ν) 1))
          (zPow48Hi (Nat.add (Nat.shiftRight (Nat.mul (Nat.mul h96 (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)))
            (Nat.shiftLeft cert.maxGap80 16)) 144) 2) cert.R Q48)) (factNat cert.R)) 4)
          (Nat.mul 6 maxConvErr48))
          (Nat.add (Nat.add (Nat.mul cert.ν (Nat.shiftLeft 1 12))
            (Nat.shiftRight (Nat.mul (Nat.mul (Nat.shiftRight (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift) cert.ν)
              (Nat.add (Nat.sqrt cert.ν) 1)) 38)) 4096) + 1) / 2)
        epsGrid48 m sVal = true →
      ‖cn48Val sVal - centeredMainPoly cert.ν (gridPoint cert m)‖ ≤ (epsGrid48 : ℝ) / Q48R := by
    intro m sVal hmOk
    refine checkOneGridSampleOSFFT_sound (cRe := cRe) (cIm := cIm) (bins := bins)
      hlogNu hR1 hR8 hK1 hKLe hM1 hMLe hcIdx hν4 hνLe hShift hduShift hHalfDuLb
      (by dsimp only [halfAlpha96]; rw [nat_shiftRight_div, pow_one]; omega)
      rfl rfl hhdR hh96R (Nat.le_of_ble_eq_true hmaxZB) (Nat.le_of_ble_eq_true hmaxGapZB)
      htcGe hmaxL1 hConvGe rfl rfl ?_ ⟨hBinsB, hBinsDisj, hBinsCov⟩
      (fun k hk n hn => by simpa [show 2 * (duR cert / 2) = duR cert by ring] using hBinsGap0 k hk n hn)
      (fun mm hmm => by
        have hw := kron_ones_extract hK1 hKLe hmm (fun j hj => (hcBound j hj).1) (fun j hj => (hcBound j hj).2)
        dsimp only at hw
        have hwConv' := hwConv
        simp only [nat_mul_eq] at hw hwConv'
        rw [← hpConv, ← hwConv', show mm + cert.K - 1 = mm + (cert.K - 1) by omega] at hw
        exact hw)
      (by rw [extractBigs_len_glue, hlenP]) (by rw [extractSums_len_glue, hlenP])
      (fun mm hmm r hr1 hr2 => by
        have hrR : r < cert.R := by rw [extractBigs_len_glue, hlenP] at hr1; exact hr1
        have hrP : r < convProds.length := hlenP ▸ hrR
        have hstGood := hpbGood.2.2.2.2.2 r hrR
        rw [hpbK] at hstGood
        have hoEq := collectConvOrders_get_glue (K := cert.K) (pConv := core.pConv)
          (hasPartial := !Nat.beq pb.slotInChunk 0) (pb := pb) hR8 r hrR
        have hl1r : (pb.getSt r).l1A ≤ Nat.shiftLeft 1000 30 := by
          have hge := (maxL1Aux_ge_glue convProds 0).2 convProds[r] (List.getElem_mem hrP)
          have hl1Eq : convProds[r].l1A = (pb.getSt r).l1A := by rw [hoEq]; rfl
          omega
        have hfin := finalizeOrder_spec hK1 hKLe hM1 hMLe hcIdx hduAlpha hpConv hcBound hcErr
          hstGood hl1r (hBinSum r hrR)
        have hmSpec := hfin.2.2.2 mm hmm
        have hceLe : (finalizeOrder cert.K core.pConv (!Nat.beq pb.slotInChunk 0) (pb.getSt r)).convErr48 ≤ maxConvErr48 := by
          rw [← hoEq]; exact (maxConvErrAux_ge_glue convProds 0).2 convProds[r] (List.getElem_mem hrP)
        have hl1Le : (finalizeOrder cert.K core.pConv (!Nat.beq pb.slotInChunk 0) (pb.getSt r)).l1A ≤ maxL1 := by
          rw [← hoEq]; exact (maxL1Aux_ge_glue convProds 0).2 convProds[r] (List.getElem_mem hrP)
        rw [extractBigs_get_glue convProds r hrP, extractSums_get_glue convProds r hrP, hoEq]
        rw [hcoreBeta] at hmSpec
        simp only [show 2 * (duR cert / 2) = duR cert by ring] at hmSpec
        refine ⟨hmSpec.1.trans (add_le_add (div_le_div_of_nonneg_right (by exact_mod_cast hceLe) Q48R_pos.le) le_rfl),
          hmSpec.2.trans (add_le_add (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (by exact_mod_cast hl1Le) Q30R_pos.le) (by norm_num)) le_rfl)⟩)
      hmOk
    · -- `(baseErr48 : ℝ) / (2 * Q48R) ≤ ((baseErr48 + 1) / 2 : Nat) / Q48R`
      have hdiv : ∀ b : Nat, (b : ℝ) / (2 * Q48R) ≤ (((b + 1) / 2 : Nat) : ℝ) / Q48R := fun b => by
        have hb : b ≤ 2 * ((b + 1) / 2) := by omega
        have hbR : (b : ℝ) ≤ 2 * (((b + 1) / 2 : Nat) : ℝ) := by exact_mod_cast hb
        rw [div_le_div_iff₀ (by positivity) Q48R_pos]
        exact mul_le_mul_of_nonneg_right hbR Q48R_pos.le |>.trans (le_of_eq (by ring))
      simpa only [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
        hdiv (Nat.add (Nat.add (Nat.add (Nat.div (Nat.mul (Nat.mul 4 (Nat.add (Nat.sqrt cert.ν) 1))
          (zPow48Hi (Nat.add (Nat.shiftRight (Nat.mul (Nat.mul h96 (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)))
            (Nat.shiftLeft cert.maxGap80 16)) 144) 2) cert.R Q48)) (factNat cert.R)) 4)
          (Nat.mul 6 maxConvErr48))
          (Nat.add (Nat.add (Nat.mul cert.ν (Nat.shiftLeft 1 12))
            (Nat.shiftRight (Nat.mul (Nat.mul (Nat.shiftRight (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift) cert.ν)
              (Nat.add (Nat.sqrt cert.ν) 1)) 38)) 4096))
  intro st hst j hj
  have hstOk := List.all_eq_true.mp hok st hst
  have h := checkGridStencilOSFFTAux_sound hOne st.1 st.2 hstOk j hj
  have hgrid : gridPoint cert (st.1 + j) =
      ((cert.t0Num : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ)) +
        ((st.1 + j : Nat) : ℝ) * ((cert.hNum : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ)) := by
    unfold gridPoint; rw [Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc]
  rw [← hgrid]; exact h

/-- Lift any verified chunked sieve equality `sieveDirectFull ... = some pb` into the exact
    `hPbSpec` hypothesis required by `checkGridStencilsOSFFT_sound` and `closedTopWindow_of_v53_and_fallback`! -/
theorem pbSpec_of_sieveDirectFull {cert : OSWindowCert} {pb : PackBundle}
    {tcNum h96 du96 halfDu96 alpha96 beta96 maxGap96 invHalfDu48 : Nat} {step2Neg : CN48}
    (htcNum : tcNum = Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum))
    (hh96 : h96 = Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))
    (hdu96 : du96 = Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
    (hhalfDu96 : halfDu96 = Nat.shiftRight du96 1)
    (halpha96 : alpha96 = Nat.shiftRight (Nat.mul du96 h96) 96)
    (hbeta96 : beta96 = Nat.shiftRight alpha96 1)
    (hstep2Neg : step2Neg = cosSinNeg48 alpha96)
    (hmaxGap96 : maxGap96 = Nat.shiftLeft cert.maxGap80 16)
    (hinvHalfDu48 : invHalfDu48 = Nat.div (Nat.shiftLeft 1 144) halfDu96)
    (hSieve : sieveDirectFull tcNum cert.tShift cert.R beta96 step2Neg du96 maxGap96 invHalfDu48
      cert.ν cert.K halfDu96 = some pb) :
    ∀ (_hR8 : cert.R ≤ 8) (_hK1 : 1 ≤ cert.K) (_hKLe : cert.K ≤ 65536) (_hνLe : cert.ν ≤ 80000)
      (_hShift : cert.tShift ≤ 80) (_hduShift : cert.duShift ≤ 80) (_hM1 : 1 ≤ cert.M) (_hcIdx : cert.cIdx < cert.M)
      (_hν1 : 1 ≤ cert.ν) (_hνGe4 : 4 ≤ cert.ν)
      (_hAlphaLe : Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96 ≤ 2 ^ 100)
      (_hHalfDuLb : 2 ^ 77 ≤ Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)
      (_hHalfDuUb : Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1 ≤ 2 ^ 98)
      (_hgapDiv : Nat.shiftLeft cert.maxGap80 16 ≤
        Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift) / 2 +
        (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift) / 2) / 1024)
      (_htcLe : tCenter cert ≤ 40000000001),
      let beta96 := Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) 1
      ∃ bins : Nat → Finset Nat,
        pb.kIdx = cert.K ∧
        (∀ k < cert.K, ∀ m ∈ bins k, 1 ≤ m ∧ m ≤ cert.ν) ∧
        (∀ k < cert.K, ∀ m ∈ bins k,
          |Real.log m - (duR cert / 2 + (k : ℝ) * (2 * (duR cert / 2)))| ≤
            ((Nat.shiftLeft cert.maxGap80 16 : Nat) : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R) ∧
        (∀ k1 < cert.K, ∀ k2 < cert.K, k1 ≠ k2 → Disjoint (bins k1) (bins k2)) ∧
        (∀ m, 1 ≤ m → m ≤ cert.ν → ∃ k < cert.K, m ∈ bins k) ∧
        pb.Good (tCenter cert) (duR cert / 2) ((beta96 : ℝ) / Q96R) cert.R bins := by
  intro hR8 hK1 hKLe hνLe _hShift hduShift _ _ hν1 _ hAlphaLe hHalfDuLb hHalfDuUb hgapDiv htcLe
  have hAlphaLe' : alpha96 ≤ 2 ^ 100 := by rw [halpha96, hdu96, hh96]; exact hAlphaLe
  have hHalfDuLb' : 2 ^ 77 ≤ halfDu96 := by rw [hhalfDu96, hdu96]; exact hHalfDuLb
  have hHalfDuUb' : halfDu96 ≤ 2 ^ 98 := by rw [hhalfDu96, hdu96]; exact hHalfDuUb
  have hgapDiv' : maxGap96 ≤ du96 / 2 + (du96 / 2) / 1024 := by rw [hmaxGap96, hdu96]; exact hgapDiv
  have hduEven : du96 = 2 * (du96 / 2) := by
    rw [hdu96, nat_shiftLeft_mul, nat_sub_eq]
    have h2 : 2 ^ (96 - cert.duShift) = 2 * 2 ^ (95 - cert.duShift) := by
      rw [← pow_succ', show 95 - cert.duShift + 1 = 96 - cert.duShift by omega]
    rw [h2, ← mul_assoc, mul_comm cert.duNum 2, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  have hhalfEqDiv : halfDu96 = du96 / 2 := by rw [hhalfDu96, nat_shiftRight_div]; rfl
  have hdu96R : (du96 : ℝ) / Q96R = duR cert := by
    rw [hdu96]; unfold duR Q96R
    rw [nat_shiftLeft_mul, nat_sub_eq, Nat.cast_mul, Nat.cast_pow]
    have hpow : ((2 ^ 96 : Nat) : ℝ) = (2 : ℝ) ^ cert.duShift * (2 : ℝ) ^ (96 - cert.duShift) := by
      rw [← pow_add, show cert.duShift + (96 - cert.duShift) = 96 by omega]; norm_cast
    rw [hpow, Nat.cast_ofNat, mul_div_mul_right _ _ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)),
      Nat.cast_pow, Nat.cast_ofNat]
  have hhdEq : duR cert / 2 = ((du96 / 2 : Nat) : ℝ) / Q96R := by
    rw [← hdu96R]; conv_lhs => rw [hduEven]
    rw [Nat.cast_mul]; push_cast; ring
  have hbeta99 : beta96 ≤ 2 ^ 99 := by
    rw [hbeta96, nat_shiftRight_div]; exact (Nat.div_le_div_right hAlphaLe').trans (by decide)
  have htcEq : tCenter cert = (tcNum : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ) := by
    unfold tCenter gridPoint; rw [htcNum]; simp only [nat_add_eq, nat_mul_eq]
  have hstepSpec : ‖cn48Val step2Neg - expI (-2 * ((beta96 : ℝ) / Q96R))‖ ≤ 320 / Q48R := by
    rw [hstep2Neg]
    have hcs := cosSinNeg48_spec (hAlphaLe'.trans (by decide : 2 ^ 100 ≤ 2 ^ 140))
    have h1 := norm_cn48Val_sub_expI_of_coords (div_nonneg (by norm_num) Q48R_pos.le) hcs.1 hcs.2
    have h2 : ‖expI (-((alpha96 : ℝ) / Q96R)) - expI (-2 * ((beta96 : ℝ) / Q96R))‖ ≤ 1 / Q96R := by
      refine (norm_expI_sub_expI_le _ _).trans ?_
      have hb : 2 * beta96 ≤ alpha96 ∧ alpha96 ≤ 2 * beta96 + 1 := by
        rw [hbeta96, nat_shiftRight_div, pow_one]; omega
      have hR1 : 2 * (beta96 : ℝ) ≤ (alpha96 : ℝ) := by exact_mod_cast hb.1
      have hR2 : (alpha96 : ℝ) ≤ 2 * (beta96 : ℝ) + 1 := by exact_mod_cast hb.2
      have hsp : -((alpha96 : ℝ) / Q96R) - -2 * ((beta96 : ℝ) / Q96R) =
          (2 * (beta96 : ℝ) - (alpha96 : ℝ)) / Q96R := by ring
      rw [hsp, abs_div, abs_of_pos Q96R_pos]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith only [hR2], by linarith only [hR1]⟩) Q96R_pos.le
    have htri := norm_sub_le_norm_sub_add_norm_sub (cn48Val (cosSinNeg48 alpha96))
      (expI (-((alpha96 : ℝ) / Q96R))) (expI (-2 * ((beta96 : ℝ) / Q96R)))
    have hq : (1 : ℝ) / Q96R ≤ 1 / Q48R := div_Q96R_le_div_Q48R (by norm_num) (by norm_num)
    have h320 : 1.42 * (224 / Q48R) + 1 / Q48R ≤ 320 / Q48R := by
      rw [← mul_div_assoc, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
    linarith only [h1, h2, htri, hq, h320]
  have hFull := sieveDirectFull_spec hR8 hK1 hKLe hν1 hνLe hbeta99 htcEq htcLe hstepSpec
    hduEven hhalfEqDiv (by rw [hdu96R]; ring) hhdEq (by rwa [← hhalfEqDiv]) (by rwa [← hhalfEqDiv])
    hgapDiv' (by rw [hinvHalfDu48, hhalfEqDiv]) hSieve
  have hbetaEq : beta96 = Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
      (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) 1 := by
    rw [hbeta96, halpha96, hdu96, hh96]
  rw [hmaxGap96, hbetaEq] at hFull
  exact hFull

/-! ### 5. Top-Height Stage-2 Production Glue Theorems & Multi-Window Gluing -/

/-- **Production Top-Height Closed Window (OS-FFT `v5.3` Coarse + Close-Pair Fallback Merge)**:
    Connects coarse `checkOSWindowWithCoreV53_zeros`, explicit close-pair fallback merging
    (`checkSubseqPairs` + `mergeBracketLists`), Turing count upper bound (`windowCount_le_of_turingGains`),
    `MidErrBand.Good`, `gvMidErrConstWeighted_grouped_sound`, and OAI Family 384 `CriticalLineOn`! -/
theorem closedTopWindow_of_v53_and_fallback
    {lo hi sh H tMaxNum limQ30 tailHeight : ℕ} {Tmax : ℝ}
    {cert : OSWindowCert} {core : BluesteinCore} {pb : PackBundle}
    {coarseKept fallback : List (Nat × Nat)} {band : MidErrBand}
    (hH : 0 < H) (hT0 : 0 ≤ Tmax) (hTle : Tmax ≤ (tMaxNum : ℝ))
    (hValid : cert.Valid) (hGuards : V53CertGuards cert)
    (hCore : buildBluesteinCore (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
      (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) cert.K cert.M cert.cIdx = some core)
    (hPbSpec : ∀ (_hR8 : cert.R ≤ 8) (_hK1 : 1 ≤ cert.K) (_hKLe : cert.K ≤ 65536) (_hνLe : cert.ν ≤ 80000)
      (_hShift : cert.tShift ≤ 80) (_hduShift : cert.duShift ≤ 80) (_hM1 : 1 ≤ cert.M) (_hcIdx : cert.cIdx < cert.M)
      (_hν1 : 1 ≤ cert.ν) (_hνGe4 : 4 ≤ cert.ν)
      (_hAlphaLe : Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96 ≤ 2 ^ 100)
      (_hHalfDuLb : 2 ^ 77 ≤ Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)
      (_hHalfDuUb : Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1 ≤ 2 ^ 98)
      (_hgapDiv : Nat.shiftLeft cert.maxGap80 16 ≤
        Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift) / 2 +
        (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift) / 2) / 1024)
      (_htcLe : tCenter cert ≤ 40000000001),
      let beta96 := Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) 1
      ∃ bins : Nat → Finset Nat,
        pb.kIdx = cert.K ∧
        (∀ k < cert.K, ∀ m ∈ bins k, 1 ≤ m ∧ m ≤ cert.ν) ∧
        (∀ k < cert.K, ∀ m ∈ bins k,
          |Real.log m - (duR cert / 2 + (k : ℝ) * (2 * (duR cert / 2)))| ≤
            ((Nat.shiftLeft cert.maxGap80 16 : Nat) : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R) ∧
        (∀ k1 < cert.K, ∀ k2 < cert.K, k1 ≠ k2 → Disjoint (bins k1) (bins k2)) ∧
        (∀ m, 1 ≤ m → m ≤ cert.ν → ∃ k < cert.K, m ∈ bins k) ∧
        pb.Good (tCenter cert) (duR cert / 2) ((beta96 : ℝ) / Q96R) cert.R bins)
    (hV53 : checkOSWindowWithCoreV53 cert core pb = true)
    (hSub : checkSubseqPairs coarseKept ((adjacentPairs cert.sampleIdxs).map (osGridPairAt cert sh)) = true)
    (hFallback : ∀ p ∈ fallback,
      ∃ t ∈ Set.Ioo ((p.1 : ℝ) / ((2 ^ (cert.tShift + sh) : Nat) : ℝ))
                     ((p.2 : ℝ) / ((2 ^ (cert.tShift + sh) : Nat) : ℝ)),
        riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0)
    (hBandRows : band.rows = mergeBracketLists coarseKept fallback)
    (hGeom : checkOneShotGeomAux (lo * 2 ^ (cert.tShift + sh)) (hi * 2 ^ (cert.tShift + sh)) band.rows = true)
    (hCount : ZetaWindow.count (lo : ℝ) (hi : ℝ) ≤ band.rows.length)
    (hRows : checkMidErrBandRows (2 ^ (cert.tShift + sh)) band.base band.width band.count band.rows = true)
    (hMid : checkGVMidErrWeightedRatQ30 H tMaxNum (2 ^ (cert.tShift + sh)) limQ30 [band.virtualBox] = true) :
    let den := 2 ^ (cert.tShift + sh)
    ValidWideZeroList lo hi (band.rows.map (wideBoxOfRat den)) ∧
    ZetaWindow.count (lo : ℝ) (hi : ℝ) = band.rows.length ∧
    band.Good den ∧
    gvMidErrConstWeighted (H : ℝ) (([band].flatMap MidErrBand.rows).map (wideBoxOfRat den)) Tmax ≤
      (limQ30 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn hi tailHeight := by
  intro den
  have hdenPos : 0 < den := Nat.pow_pos (by decide : 0 < 2)
  have ⟨_, _, hZerosOS⟩ := checkOSWindowWithCoreV53_zeros hValid hGuards hCore hPbSpec hV53
  have hHasZero : ∀ p ∈ band.rows,
      ∃ t ∈ Set.Ioo ((p.1 : ℝ) / (den : ℝ)) ((p.2 : ℝ) / (den : ℝ)),
        riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
    rw [hBandRows]
    intro p hp
    rcases (mergeBracketLists_mem coarseKept fallback p).mp hp with h1 | h2
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (checkSubseqPairs_mem hSub p h1)
      obtain ⟨t, ht1, ht2, hζ⟩ := hZerosOS q hq
      have hval := osGridPairAt_val cert sh q
      exact ⟨t, ⟨hval.1.symm ▸ ht1, hval.2.symm ▸ ht2⟩, hζ⟩
    · exact hFallback p h2
  exact closedStage2Window_of_oneShot_with_band hdenPos hH hT0 hTle hGeom hHasZero hCount hRows hMid tailHeight

/-- **Production Top-Height Closed Window (Packed-Gaps `checkOSWindowWithCoreV53Packed` + Fallback)**:
    Exact companion to `closedTopWindow_of_v53_and_fallback` for compact gap-packed windows. -/
theorem closedTopWindow_of_v53Packed_and_fallback
    {lo hi sh H tMaxNum limQ30 tailHeight initIdx : ℕ} {Tmax : ℝ}
    {certBase : OSWindowCert} {gapWords : List Nat} {core : BluesteinCore} {pb : PackBundle}
    {coarseKept fallback : List (Nat × Nat)} {band : MidErrBand}
    (hH : 0 < H) (hT0 : 0 ≤ Tmax) (hTle : Tmax ≤ (tMaxNum : ℝ))
    (hValid : ({ certBase with sampleIdxs := unpackGapWords initIdx gapWords } : OSWindowCert).Valid)
    (hGuards : V53CertGuards { certBase with sampleIdxs := unpackGapWords initIdx gapWords })
    (hCore : buildBluesteinCore (Nat.shiftRight (Nat.mul (Nat.shiftLeft certBase.duNum (Nat.sub 96 certBase.duShift))
      (Nat.shiftLeft certBase.hNum (Nat.sub 96 certBase.tShift))) 96) certBase.K certBase.M certBase.cIdx = some core)
    (hPbSpec : ∀ (_hR8 : certBase.R ≤ 8) (_hK1 : 1 ≤ certBase.K) (_hKLe : certBase.K ≤ 65536) (_hνLe : certBase.ν ≤ 80000)
      (_hShift : certBase.tShift ≤ 80) (_hduShift : certBase.duShift ≤ 80) (_hM1 : 1 ≤ certBase.M) (_hcIdx : certBase.cIdx < certBase.M)
      (_hν1 : 1 ≤ certBase.ν) (_hνGe4 : 4 ≤ certBase.ν)
      (_hAlphaLe : Nat.shiftRight (Nat.mul (Nat.shiftLeft certBase.duNum (Nat.sub 96 certBase.duShift))
        (Nat.shiftLeft certBase.hNum (Nat.sub 96 certBase.tShift))) 96 ≤ 2 ^ 100)
      (_hHalfDuLb : 2 ^ 77 ≤ Nat.shiftRight (Nat.shiftLeft certBase.duNum (Nat.sub 96 certBase.duShift)) 1)
      (_hHalfDuUb : Nat.shiftRight (Nat.shiftLeft certBase.duNum (Nat.sub 96 certBase.duShift)) 1 ≤ 2 ^ 98)
      (_hgapDiv : Nat.shiftLeft certBase.maxGap80 16 ≤
        Nat.shiftLeft certBase.duNum (Nat.sub 96 certBase.duShift) / 2 +
        (Nat.shiftLeft certBase.duNum (Nat.sub 96 certBase.duShift) / 2) / 1024)
      (_htcLe : tCenter { certBase with sampleIdxs := unpackGapWords initIdx gapWords } ≤ 40000000001),
      let beta96 := Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft certBase.duNum (Nat.sub 96 certBase.duShift))
        (Nat.shiftLeft certBase.hNum (Nat.sub 96 certBase.tShift))) 96) 1
      ∃ bins : Nat → Finset Nat,
        pb.kIdx = certBase.K ∧
        (∀ k < certBase.K, ∀ m ∈ bins k, 1 ≤ m ∧ m ≤ certBase.ν) ∧
        (∀ k < certBase.K, ∀ m ∈ bins k,
          |Real.log m - (duR certBase / 2 + (k : ℝ) * (2 * (duR certBase / 2)))| ≤
            ((Nat.shiftLeft certBase.maxGap80 16 : Nat) : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R) ∧
        (∀ k1 < certBase.K, ∀ k2 < certBase.K, k1 ≠ k2 → Disjoint (bins k1) (bins k2)) ∧
        (∀ m, 1 ≤ m → m ≤ certBase.ν → ∃ k < certBase.K, m ∈ bins k) ∧
        pb.Good (tCenter { certBase with sampleIdxs := unpackGapWords initIdx gapWords })
          (duR certBase / 2) ((beta96 : ℝ) / Q96R) certBase.R bins)
    (hV53 : checkOSWindowWithCoreV53Packed certBase initIdx gapWords core pb = true)
    (hSub : checkSubseqPairs coarseKept
      ((adjacentPairs (unpackGapWords initIdx gapWords)).map (osGridPairAt certBase sh)) = true)
    (hFallback : ∀ p ∈ fallback,
      ∃ t ∈ Set.Ioo ((p.1 : ℝ) / ((2 ^ (certBase.tShift + sh) : Nat) : ℝ))
                     ((p.2 : ℝ) / ((2 ^ (certBase.tShift + sh) : Nat) : ℝ)),
        riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0)
    (hBandRows : band.rows = mergeBracketLists coarseKept fallback)
    (hGeom : checkOneShotGeomAux (lo * 2 ^ (certBase.tShift + sh)) (hi * 2 ^ (certBase.tShift + sh)) band.rows = true)
    (hCount : ZetaWindow.count (lo : ℝ) (hi : ℝ) ≤ band.rows.length)
    (hRows : checkMidErrBandRows (2 ^ (certBase.tShift + sh)) band.base band.width band.count band.rows = true)
    (hMid : checkGVMidErrWeightedRatQ30 H tMaxNum (2 ^ (certBase.tShift + sh)) limQ30 [band.virtualBox] = true) :
    let den := 2 ^ (certBase.tShift + sh)
    ValidWideZeroList lo hi (band.rows.map (wideBoxOfRat den)) ∧
    ZetaWindow.count (lo : ℝ) (hi : ℝ) = band.rows.length ∧
    band.Good den ∧
    gvMidErrConstWeighted (H : ℝ) (([band].flatMap MidErrBand.rows).map (wideBoxOfRat den)) Tmax ≤
      (limQ30 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn hi tailHeight :=
  closedTopWindow_of_v53_and_fallback (cert := { certBase with sampleIdxs := unpackGapWords initIdx gapWords })
    hH hT0 hTle hValid hGuards hCore hPbSpec hV53 hSub hFallback hBandRows hGeom hCount hRows hMid

/-- **Production Top-Height Closed Window (Unified Sinc-Narrowed Brackets)**:
    Connects `OSFFTSincBridge.validWideZeroList_and_OAI_RH_of_checkSincBracket48`,
    Turing count upper bound, `MidErrBand.Good`, `gvMidErrConstWeighted_grouped_sound`,
    and OAI Family 384 `CriticalLineOn`! -/
theorem closedTopWindow_of_sincNarrow
    {lo hi den H tMaxNum limQ30 tailHeight : ℕ} {Tmax : ℝ} {band : MidErrBand}
    (hden : 0 < den) (hH : 0 < H) (hT0 : 0 ≤ Tmax) (hTle : Tmax ≤ (tMaxNum : ℝ))
    (hGeom : checkOneShotGeomAux (lo * den) (hi * den) band.rows = true)
    (hBrackets : ∀ p ∈ band.rows,
      ∃ (ν Rs : ℕ) (σ h g t0 uLo uHi : ℝ)
        (sGrid : List CN48) (wLo wHi : List Nat) (rotLo rotHi : CN48)
        (corrLo corrHi errBound48 : Nat) (initNeg : Bool),
        t0 + uLo * h = (p.1 : ℝ) / (den : ℝ) ∧
        t0 + uHi * h = (p.2 : ℝ) / (den : ℝ) ∧
        uLo ≤ uHi ∧
        Nonempty (SincEndpointCert ν Rs σ h g t0 uLo sGrid wLo rotLo corrLo errBound48) ∧
        Nonempty (SincEndpointCert ν Rs σ h g t0 uHi sGrid wHi rotHi corrHi errBound48) ∧
        checkSincBracket48 sGrid wLo wHi rotLo rotHi corrLo corrHi errBound48 initNeg = true)
    (hCount : ZetaWindow.count (lo : ℝ) (hi : ℝ) ≤ band.rows.length)
    (hRows : checkMidErrBandRows den band.base band.width band.count band.rows = true)
    (hMid : checkGVMidErrWeightedRatQ30 H tMaxNum den limQ30 [band.virtualBox] = true) :
    ValidWideZeroList lo hi (band.rows.map (wideBoxOfRat den)) ∧
    ZetaWindow.count (lo : ℝ) (hi : ℝ) = band.rows.length ∧
    band.Good den ∧
    gvMidErrConstWeighted (H : ℝ) (([band].flatMap MidErrBand.rows).map (wideBoxOfRat den)) Tmax ≤
      (limQ30 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn hi tailHeight := by
  obtain ⟨hVW, hRH⟩ := validWideZeroList_and_OAI_RH_of_checkSincBracket48 (tailHeight := tailHeight)
    hden hGeom hBrackets hCount
  have hEq : ZetaWindow.count (lo : ℝ) (hi : ℝ) = band.rows.length := by
    have h := count_eq_length_of_validWideZeroList_simple hVW (by
      intro b hb; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hb; rfl)
    simpa [List.length_map] using h
  have hGood : band.Good den := checkMidErrBandRows_sound hRows
  have hErr := gvMidErrConstWeighted_grouped_sound hden hH hT0 hTle
    (bs := [band]) (fun b hb => by simpa [List.mem_singleton.mp hb] using hGood) hMid
  exact ⟨hVW, hEq, hGood, hErr, hRH⟩

/-- **Lossless Band Rescaling (e.g. Q20 → Q80 with `s = 2⁶⁰`)**: preserves all closed-window
    guarantees without losing a single bit of precision! -/
theorem closedTopWindow_scaleBand
    {lo hi den s H limQ30 tailHeight : ℕ} {Tmax : ℝ} {band : MidErrBand}
    (hs : 0 < s)
    (hWin :
      ValidWideZeroList lo hi (band.rows.map (wideBoxOfRat den)) ∧
      ZetaWindow.count (lo : ℝ) (hi : ℝ) = band.rows.length ∧
      band.Good den ∧
      gvMidErrConstWeighted (H : ℝ) (([band].flatMap MidErrBand.rows).map (wideBoxOfRat den)) Tmax ≤
        (limQ30 : ℝ) / (2 : ℝ) ^ 30 ∧
      Buthe.CriticalLineOn hi tailHeight) :
    let bandS := scaleBand s band
    ValidWideZeroList lo hi (bandS.rows.map (wideBoxOfRat (den * s))) ∧
    ZetaWindow.count (lo : ℝ) (hi : ℝ) = bandS.rows.length ∧
    bandS.Good (den * s) ∧
    gvMidErrConstWeighted (H : ℝ) (([bandS].flatMap MidErrBand.rows).map (wideBoxOfRat (den * s))) Tmax ≤
      (limQ30 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn hi tailHeight := by
  intro bandS
  have hBoxes : bandS.rows.map (wideBoxOfRat (den * s)) = band.rows.map (wideBoxOfRat den) :=
    scaleBand_boxes_eq hs den band
  have hLen : bandS.rows.length = band.rows.length := List.length_map _
  have hErr := hWin.2.2.2.1
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hErr ⊢
  rw [hBoxes, hLen]
  exact ⟨hWin.1, hWin.2.1, scaleBand_good hWin.2.2.1, hErr, hWin.2.2.2.2⟩

/-- **Multi-Window Batch Gluing Theorem**: glues two consecutive closed windows `(lo, mid]`
    and `(mid, hi]` (with common denominator `den`) across an exact integer seam `mid` into a
    single closed multi-band window `(lo, hi]` with combined count, `MidErrBand.Good`,
    grouped `gvMidErrConstWeighted`, and OAI Family 384 `CriticalLineOn`! -/
theorem closedTopWindow_append
    {lo mid hi den H tMaxNum limQ30 tailHeight : ℕ} {Tmax : ℝ}
    {bs1 bs2 : List MidErrBand}
    (hden : 0 < den) (hH : 0 < H) (hT0 : 0 ≤ Tmax) (hTle : Tmax ≤ (tMaxNum : ℝ))
    (h12 : lo ≤ mid) (h23 : mid ≤ hi)
    (hVW1 : ValidWideZeroList lo mid ((bs1.flatMap MidErrBand.rows).map (wideBoxOfRat den)))
    (hVW2 : ValidWideZeroList mid hi ((bs2.flatMap MidErrBand.rows).map (wideBoxOfRat den)))
    (hCnt1 : ZetaWindow.count (lo : ℝ) (mid : ℝ) = (bs1.flatMap MidErrBand.rows).length)
    (hCnt2 : ZetaWindow.count (mid : ℝ) (hi : ℝ) = (bs2.flatMap MidErrBand.rows).length)
    (hGood1 : ∀ b ∈ bs1, b.Good den)
    (hGood2 : ∀ b ∈ bs2, b.Good den)
    (hSeam1 : (bs1.flatMap MidErrBand.rows).all (fun p => Nat.ble p.2 (mid * den)) = true)
    (hSeam2 : (bs2.flatMap MidErrBand.rows).all (fun p => Nat.blt (mid * den) p.1) = true)
    (hMid : checkGVMidErrWeightedRatQ30 H tMaxNum den limQ30 ((bs1 ++ bs2).map MidErrBand.virtualBox) = true) :
    ValidWideZeroList lo hi (((bs1 ++ bs2).flatMap MidErrBand.rows).map (wideBoxOfRat den)) ∧
    ZetaWindow.count (lo : ℝ) (hi : ℝ) = ((bs1 ++ bs2).flatMap MidErrBand.rows).length ∧
    (∀ b ∈ bs1 ++ bs2, b.Good den) ∧
    gvMidErrConstWeighted (H : ℝ) (((bs1 ++ bs2).flatMap MidErrBand.rows).map (wideBoxOfRat den)) Tmax ≤
      (limQ30 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn hi tailHeight := by
  have hdenQ : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden
  have hVW : ValidWideZeroList lo hi (((bs1 ++ bs2).flatMap MidErrBand.rows).map (wideBoxOfRat den)) := by
    rw [List.flatMap_append, List.map_append]
    refine validWideZeroList_append h12 h23 hVW1 hVW2 ?_ ?_
    · intro b hb
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
      have hle : p.2 ≤ mid * den := Nat.le_of_ble_eq_true (List.all_eq_true.mp hSeam1 p hp)
      unfold wideBoxOfRat
      exact (div_le_iff₀ hdenQ).mpr (by exact_mod_cast hle)
    · intro b hb
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
      have hgt : mid * den < p.1 := Nat.blt_eq.mp (List.all_eq_true.mp hSeam2 p hp)
      unfold wideBoxOfRat
      exact (lt_div_iff₀ hdenQ).mpr (by exact_mod_cast hgt)
  have hCnt : ZetaWindow.count (lo : ℝ) (hi : ℝ) = ((bs1 ++ bs2).flatMap MidErrBand.rows).length := by
    rw [← ZetaWindow.count_append (Nat.cast_le.mpr h12) (Nat.cast_le.mpr h23),
      hCnt1, hCnt2, List.flatMap_append, List.length_append]
  have hGoodAll : ∀ b ∈ bs1 ++ bs2, b.Good den := fun b hb => by
    rcases List.mem_append.mp hb with h1 | h2
    · exact hGood1 b h1
    · exact hGood2 b h2
  have hErr := gvMidErrConstWeighted_grouped_sound hden hH hT0 hTle hGoodAll hMid
  exact ⟨hVW, hCnt, hGoodAll, hErr, criticalLineOn_of_OAI_RH hi tailHeight⟩

/-- Pure-`Nat` transfer check certifying `OSKernel.F80.Encloses f x` from `F128.Encloses g x`. -/
def checkF80OfF128 (g : F128) (f : OSKernel.F80) : Bool :=
  Nat.ble (Int.natAbs (g.c - (f.c <<< (48 : Nat))) + g.r) (f.r <<< (48 : Nat))

theorem f80_encloses_of_f128 {g : F128} {f : OSKernel.F80} {x : ℝ}
    (hg : g.Encloses x) (hok : checkF80OfF128 g f = true) :
    f.Encloses x := by
  unfold OSKernel.F80.Encloses
  have hleN : Int.natAbs (g.c - (f.c <<< (48 : Nat))) + g.r ≤ f.r <<< (48 : Nat) :=
    Nat.le_of_ble_eq_true hok
  have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
  have h248 : (0 : ℝ) < ((2 ^ 48 : Nat) : ℝ) := by positivity
  have hQeq : ((Q : Nat) : ℝ) = ((2 ^ 80 : Nat) : ℝ) * ((2 ^ 48 : Nat) : ℝ) := by
    have h1 : Q = 2 ^ 80 * 2 ^ 48 := by show 2 ^ 128 = 2 ^ 80 * 2 ^ 48; rw [← pow_add]
    rw [h1, Nat.cast_mul]
  have hshF : ((f.c <<< (48 : Nat) : Int) : ℝ) = (f.c : ℝ) * ((2 ^ 48 : Nat) : ℝ) := by
    rw [Int.shiftLeft_eq]; push_cast; rfl
  have hshR : ((f.r <<< (48 : Nat) : Nat) : ℝ) = (f.r : ℝ) * ((2 ^ 48 : Nat) : ℝ) := by
    rw [Nat.shiftLeft_eq, Nat.cast_mul]
  have hdiff : |(g.c : ℝ) / (Q : Nat) - (f.c : ℝ) / ((2 ^ 80 : Nat) : ℝ)| =
      ((Int.natAbs (g.c - (f.c <<< (48 : Nat))) : Nat) : ℝ) / (Q : Nat) := by
    rw [show (f.c : ℝ) / ((2 ^ 80 : Nat) : ℝ) = ((f.c <<< (48 : Nat) : Int) : ℝ) / (Q : Nat) by
      rw [hshF, hQeq, mul_div_mul_right _ _ h248.ne']]
    rw [← sub_div, abs_div, abs_of_pos hQR]
    congr 1
    rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have htri : |x - (f.c : ℝ) / ((2 ^ 80 : Nat) : ℝ)| ≤
      |x - (g.c : ℝ) / (Q : Nat)| + |(g.c : ℝ) / (Q : Nat) - (f.c : ℝ) / ((2 ^ 80 : Nat) : ℝ)| := by
    have h := abs_add_le (x - (g.c : ℝ) / (Q : Nat)) ((g.c : ℝ) / (Q : Nat) - (f.c : ℝ) / ((2 ^ 80 : Nat) : ℝ))
    rwa [sub_add_sub_cancel] at h
  have hsum : ((Int.natAbs (g.c - (f.c <<< (48 : Nat))) : Nat) : ℝ) / (Q : Nat) + (g.r : ℝ) / (Q : Nat) ≤
      (f.r : ℝ) / ((2 ^ 80 : Nat) : ℝ) := by
    rw [← add_div, ← Nat.cast_add, show (f.r : ℝ) / ((2 ^ 80 : Nat) : ℝ) =
      ((f.r <<< (48 : Nat) : Nat) : ℝ) / (Q : Nat) by
      rw [hshR, hQeq, mul_div_mul_right _ _ h248.ne']]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hleN) hQR.le
  unfold F128.Encloses at hg
  linarith only [htri, hg, hdiff, hsum]

/-- Reusable upper bound `Real.log (10 ^ 19) ≤ 44` for Stage-2 `gvMidErrConstWeighted` calls. -/
theorem log_1e19_le_44 : Real.log ((10 ^ 19 : ℕ) : ℝ) ≤ ((44 : ℕ) : ℝ) :=
  log_1e19_le_gv_tHi.trans (by norm_num)

end Buthe.Opt.Stage2TopWindowGlue
