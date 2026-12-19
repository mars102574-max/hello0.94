import Opt.OSFFTV4Kernel
import Opt.OSFFTChunked

/-!
# Exact Bit-for-Bit Soundness Bridge for the `v4` High-Speed OS-FFT Kernel

Proves that every `v4` fast kernel function produces the **exact same mathematical result** as
`OSChunked` (`sieveDirectSteps` & `checkOSWindowFromPB`), immediately lifting any `v4` verified
chunked window into `OSChunkedBridge.checkOSWindowChunked_sound` & `checkOSWindowChunked_zeros`!

ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`.
-/

namespace Buthe.StageTwo.Opt.OSV4Bridge

open Buthe.StageTwo.Opt.OSKernel
open Buthe.StageTwo.Opt.OSChunked
open Buthe.StageTwo.Opt.OSChunkedBridge
open Buthe.StageTwo.Opt.OSV4

/-! ### 1. Exact Equivalence of `log1pInv96Fast`, `fastSqrtNext`, `directFreqEntryV4`, and `sieveDirectStepsV4` -/

private theorem log1pInv96Aux_step_odd (m rem k p acc : Nat) (h : Nat.beq (Nat.land k 1) 1 = true) :
    log1pInv96Aux m (rem + 1) k p acc =
      log1pInv96Aux m rem (k + 1) (Nat.div p m) (Nat.add acc (Nat.div (Nat.div p m) k)) := by
  conv_lhs => unfold log1pInv96Aux
  simp only [h, ite_true]

private theorem log1pInv96Aux_step_even (m rem k p acc : Nat) (h : Nat.beq (Nat.land k 1) 1 = false) :
    log1pInv96Aux m (rem + 1) k p acc =
      log1pInv96Aux m rem (k + 1) (Nat.div p m) (Nat.sub acc (Nat.div (Nat.div p m) k)) := by
  conv_lhs => unfold log1pInv96Aux
  simp only [h, Bool.false_eq_true, ite_false]

private theorem log1pInv96Aux_8 (m p : Nat) :
    log1pInv96Aux m 8 1 p 0 =
    let p1 := Nat.div p m
    let p2 := Nat.div p1 m
    let p3 := Nat.div p2 m
    let p4 := Nat.div p3 m
    let p5 := Nat.div p4 m
    let p6 := Nat.div p5 m
    let p7 := Nat.div p6 m
    let p8 := Nat.div p7 m
    Nat.sub
      (Nat.add
        (Nat.sub
          (Nat.add
            (Nat.sub
              (Nat.add
                (Nat.sub p1 (Nat.div p2 2))
                (Nat.div p3 3))
              (Nat.div p4 4))
            (Nat.div p5 5))
          (Nat.div p6 6))
        (Nat.div p7 7))
      (Nat.div p8 8) := by
  rw [log1pInv96Aux_step_odd m 7 1 p 0 rfl,
      log1pInv96Aux_step_even m 6 2 _ _ rfl,
      log1pInv96Aux_step_odd m 5 3 _ _ rfl,
      log1pInv96Aux_step_even m 4 4 _ _ rfl,
      log1pInv96Aux_step_odd m 3 5 _ _ rfl,
      log1pInv96Aux_step_even m 2 6 _ _ rfl,
      log1pInv96Aux_step_odd m 1 7 _ _ rfl,
      log1pInv96Aux_step_even m 0 8 _ _ rfl]
  unfold log1pInv96Aux
  have h0 : Nat.add 0 (Nat.div (Nat.div p m) 1) = Nat.div p m := by
    change 0 + (p / m) / 1 = p / m; simp
  rw [h0]

theorem log1pInv96Fast_eq (m : Nat) : log1pInv96Fast m = log1pInv96 m := by
  unfold log1pInv96Fast log1pInv96
  cases h : Nat.ble 4096 m with
  | false => rfl
  | true =>
    simp only [ite_true]
    exact (log1pInv96Aux_8 m (Nat.shiftLeft 1 96)).symm

private theorem eq_sqrt_of_bracket {x s : Nat}
    (h : (Nat.ble (Nat.mul s s) x && Nat.blt x (Nat.mul (Nat.add s 1) (Nat.add s 1))) = true) :
    s = Nat.sqrt x := by
  simp only [Bool.and_eq_true] at h
  have hlo : s * s ≤ x := Nat.le_of_ble_eq_true h.1
  have hhi : x < (s + 1) * (s + 1) := by
    have hle := Nat.le_of_ble_eq_true h.2
    change x + 1 ≤ (s + 1) * (s + 1) at hle
    omega
  exact Nat.eq_sqrt.mpr ⟨hlo, hhi⟩

theorem fastSqrtNext_eq {x prevS s : Nat} (h : fastSqrtNext x prevS = some s) :
    s = Nat.sqrt x := by
  unfold fastSqrtNext at h
  cases h0 : Nat.beq prevS 0 with
  | true =>
    simp only [h0, ite_true, Option.some.injEq] at h
    exact h.symm
  | false =>
    simp only [h0, Bool.false_eq_true, ite_false] at h
    set s1 := Nat.shiftRight (Nat.add prevS (Nat.div x prevS)) 1
    cases h1 : Nat.beq s1 0 with
    | true =>
      simp only [h1, ite_true, Option.some.injEq] at h
      exact h.symm
    | false =>
      simp only [h1, Bool.false_eq_true, ite_false] at h
      set s2 := Nat.shiftRight (Nat.add s1 (Nat.div x s1)) 1
      set s3 :=
        if Nat.blt x (Nat.mul s2 s2) then Nat.sub s2 1
        else if Nat.ble (Nat.mul (Nat.add s2 1) (Nat.add s2 1)) x then Nat.add s2 1
        else s2
      cases hc : (Nat.ble (Nat.mul s3 s3) x && Nat.blt x (Nat.mul (Nat.add s3 1) (Nat.add s3 1))) with
      | true =>
        simp only [hc, ite_true, Option.some.injEq] at h
        subst h
        exact eq_sqrt_of_bracket hc
      | false =>
        simp only [hc, Bool.false_eq_true, ite_false] at h
        cases h2 : Nat.beq s2 0 with
        | true =>
          simp only [h2, ite_true, Option.some.injEq] at h
          exact h.symm
        | false =>
          simp only [h2, Bool.false_eq_true, ite_false] at h
          set s4 := Nat.shiftRight (Nat.add s2 (Nat.div x s2)) 1
          set s5 :=
            if Nat.blt x (Nat.mul s4 s4) then Nat.sub s4 1
            else if Nat.ble (Nat.mul (Nat.add s4 1) (Nat.add s4 1)) x then Nat.add s4 1
            else s4
          cases hc2 : (Nat.ble (Nat.mul s5 s5) x && Nat.blt x (Nat.mul (Nat.add s5 1) (Nat.add s5 1))) with
          | true =>
            simp only [hc2, ite_true, Option.some.injEq] at h
            subst h
            exact eq_sqrt_of_bracket hc2
          | false =>
            simp only [hc2, Bool.false_eq_true, ite_false, Option.some.injEq] at h
            exact h.symm

theorem directFreqEntryV4_eq {tcNum tShift n prevLg prevSqrt s : Nat} {e : OSKernel.FreqEntry}
    (h : directFreqEntryV4 tcNum tShift n prevLg prevSqrt = some (e, s)) :
    e = directFreqEntry tcNum tShift n prevLg := by
  unfold directFreqEntryV4 at h
  unfold directFreqEntry
  cases h1 : Nat.beq n 1 with
  | true =>
    simp only [h1, ite_true, Option.some.injEq, Prod.mk.injEq] at h
    simp only [ite_true]
    exact h.1.symm
  | false =>
    simp only [h1, Bool.false_eq_true, ite_false] at h ⊢
    cases hs : fastSqrtNext (Nat.shiftLeft n 96) prevSqrt with
    | none => rw [hs] at h; cases h
    | some s0 =>
      rw [hs] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      have hsq : s0 = Nat.sqrt (Nat.shiftLeft n 96) := fastSqrtNext_eq hs
      rw [← h.1, hsq, log1pInv96Fast_eq]

theorem sieveDirectStepsV4_sound {tcNum tShift R beta96 : Nat} {step2Neg : CN48}
    {du96 maxGap96 invHalfDu48 : Nat} :
    ∀ (count : Nat) (st : SieveState) (prevS : Nat) (stOut : SieveState) (sOut : Nat),
      sieveDirectStepsV4 tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 count st prevS =
        some (stOut, sOut) →
      sieveDirectSteps tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 count st = some stOut
  | 0, st, _, stOut, _, h => by
    unfold sieveDirectStepsV4 at h
    injection h with hp
    injection hp with hst _
    unfold sieveDirectSteps
    exact congrArg some hst
  | count + 1, st, prevS, stOut, sOut, h => by
    unfold sieveDirectStepsV4 at h
    unfold sieveDirectSteps
    cases he : directFreqEntryV4 tcNum tShift st.n st.prevLg prevS with
    | none => rw [he] at h; cases h
    | some p =>
      rcases p with ⟨e, sNew⟩
      rw [he] at h; dsimp only at h
      have heEq : e = directFreqEntry tcNum tShift st.n st.prevLg := directFreqEntryV4_eq he
      rw [← heEq]; dsimp only
      cases hadv : advanceBinPack du96 maxGap96 R beta96 step2Neg e.lg st.kRem st.uk96 st.nonempty st.cur st.pb with
      | none => rw [hadv] at h; cases h
      | some t =>
        rcases t with ⟨kRem1, uk96_1, ne1, cur1, pb1⟩
        rw [hadv] at h; dsimp only at h
        exact sieveDirectStepsV4_sound count _ sNew stOut sOut h

theorem checkSieveChunkV4_sound {tcNum tShift R beta96 : Nat} {step2Neg : CN48}
    {du96 maxGap96 invHalfDu48 count prevSqrtHint : Nat} {stIn stOut : SieveState}
    (h : checkSieveChunkV4 tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 count prevSqrtHint stIn stOut = true) :
    sieveDirectSteps tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 count stIn = some stOut := by
  unfold checkSieveChunkV4 at h
  cases hs : sieveDirectStepsV4 tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 count stIn prevSqrtHint with
  | none => rw [hs] at h; cases h
  | some p =>
    rcases p with ⟨st, sOut⟩
    rw [hs] at h
    have heq := eq_of_sieveStateBeq h
    rw [← heq]
    exact sieveDirectStepsV4_sound count stIn prevSqrtHint st sOut hs

/-! ### 2. Exact Equivalence of `checkBluesteinCore`, `decodeSlotV4`, and `checkOSWindowWithCore` -/

theorem eq_of_bluesteinCoreBeq {a b : BluesteinCore} (h : bluesteinCoreBeq a b = true) : a = b := by
  cases a; cases b; unfold bluesteinCoreBeq at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
      Nat.eq_of_beq_eq_true h4, eq_of_cn48Beq h5, Nat.eq_of_beq_eq_true h6, Nat.eq_of_beq_eq_true h7]

theorem checkBluesteinCore_sound {alpha96 K M cIdx : Nat} {coreOut : BluesteinCore}
    (h : checkBluesteinCore alpha96 K M cIdx coreOut = true) :
    buildBluesteinCore alpha96 K M cIdx = some coreOut := by
  unfold checkBluesteinCore at h
  cases hc : buildBluesteinCore alpha96 K M cIdx with
  | none => rw [hc] at h; cases h
  | some core => rw [hc] at h; exact congrArg some (eq_of_bluesteinCoreBeq h)

private theorem shiftLeft_31_eq_mul_BC (x : Nat) : Nat.shiftLeft x 31 = Nat.mul KRON_BC x := by
  rw [show Nat.shiftLeft x 31 = x * 2 ^ 31 from Nat.shiftLeft_eq x 31]
  change x * 2 ^ 31 = 2147483648 * x
  rw [show (2 ^ 31 : Nat) = 2147483648 by decide, Nat.mul_comm]

private theorem shiftLeft_36_eq_mul_BA (x : Nat) : Nat.shiftLeft x 36 = Nat.mul KRON_BA x := by
  rw [show Nat.shiftLeft x 36 = x * 2 ^ 36 from Nat.shiftLeft_eq x 36]
  change x * 2 ^ 36 = 68719476736 * x
  rw [show (2 ^ 36 : Nat) = 68719476736 by decide, Nat.mul_comm]

private theorem decodeSlotV4_eq (kBaBc2 sR sI wRe wIm raw264 : Nat) :
    decodeSlotV4 kBaBc2 (Nat.shiftLeft sR 31) (Nat.shiftLeft sI 31)
      (Nat.shiftLeft wRe 36) (Nat.shiftLeft wIm 36) raw264 =
      decodeSlotCN48 kBaBc2 sR sI wRe wIm raw264 := by
  unfold decodeSlotV4 decodeSlotCN48
  simp only [shiftLeft_31_eq_mul_BC, shiftLeft_36_eq_mul_BA]
  have h1 : Nat.add (Nat.mul KRON_BC sR) (Nat.mul KRON_BC sI) = Nat.mul KRON_BC (Nat.add sR sI) := by
    change KRON_BC * sR + KRON_BC * sI = KRON_BC * (sR + sI); rw [Nat.mul_add]
  have h2 : Nat.add (Nat.mul KRON_BA wRe) (Nat.mul KRON_BA wIm) = Nat.mul KRON_BA (Nat.add wRe wIm) := by
    change KRON_BA * wRe + KRON_BA * wIm = KRON_BA * (wRe + wIm); rw [Nat.mul_add]
  rw [h1, h2]

private theorem extractCombineOrdersV4_eq (shBits kBaBc2 wRe wIm : Nat) (zNeg : Bool) (zMag48 : Nat) :
    ∀ (r : Nat) (sNeg : Bool) (sMag accRe accIm : Nat) (chs : List Nat) (ss : List (Nat × Nat)),
      extractCombineOrdersV4 shBits kBaBc2 (Nat.shiftLeft wRe 36) (Nat.shiftLeft wIm 36)
        zNeg zMag48 r sNeg sMag accRe accIm chs (shiftSums31 ss) =
      extractCombineOrders shBits kBaBc2 wRe wIm
        zNeg zMag48 r sNeg sMag accRe accIm chs ss
  | _, _, _, _, _, [], [] => rfl
  | _, _, _, _, _, [], _ :: _ => rfl
  | _, _, _, _, _, _ :: _, [] => rfl
  | r, sNeg, sMag, accRe, accIm, ch :: chs, (sR, sI) :: ss => by
    unfold shiftSums31 extractCombineOrdersV4 extractCombineOrders
    dsimp only
    rw [decodeSlotV4_eq]
    exact extractCombineOrdersV4_eq shBits kBaBc2 wRe wIm zNeg zMag48
      (Nat.add r 1) (sNeg != zNeg) _ _ _ chs ss

private theorem optNat_match_eq {β : Type} (x : Option Nat) (n : Unit → β) (s : Nat → β) :
    directFreqEntryV4.match_1 (fun _ => β) x n s = chirpChunkAux.match_1 (fun _ => β) x n s := by
  cases x <;> rfl

private theorem optBool_tree_eq {β : Type} (x : Option Bool) (n : Unit → β) (s : Bool → β) :
    extAndCheckTreeV4.match_1 (fun _ => β) x n s = extAndCheckTree.match_1 (fun _ => β) x n s := by
  cases x <;> rfl

private theorem win_m1_eq {β : Type} (x : Option Bool) (n : Bool → β) (s : Unit → β) :
    checkOSWindowWithCore.match_1 (fun _ => β) x n s = checkOSWindowFromPB.match_1 (fun _ => β) x n s := by
  cases x <;> rfl

private theorem win_m3_eq {β : Type} (x : Option WindowThetaPlan) (n : Unit → β) (s : WindowThetaPlan → β) :
    checkOSWindowWithCore.match_3 (fun _ => β) x n s = checkOSWindowFromPB.match_5 (fun _ => β) x n s := by
  cases x <;> rfl

private theorem win_m5_eq {β : Type} (x : Option (Nat × Nat)) (n : Unit → β) (s : Nat → Nat → β) :
    checkOSWindowWithCore.match_5 (fun _ => β) x n s = checkOSWindowFromPB.match_7 (fun _ => β) x n s := by
  cases x <;> rfl

private theorem ite_congr_r {α : Type} (c : Bool) (a b1 b2 : α) (h : b1 = b2) :
    (if c then a else b1) = (if c then a else b2) := by rw [h]

private theorem opt_m7_congr {β : Type} (x : Option (Nat × Nat)) (n : Unit → β) {s1 s2 : Nat → Nat → β}
    (h : ∀ a b, s1 a b = s2 a b) :
    checkOSWindowFromPB.match_7 (fun _ => β) x n s1 = checkOSWindowFromPB.match_7 (fun _ => β) x n s2 := by
  cases x with | none => rfl | some p => exact h p.1 p.2

private theorem opt_m5_congr {β : Type} (x : Option WindowThetaPlan) (n : Unit → β) {s1 s2 : WindowThetaPlan → β}
    (h : ∀ tp, s1 tp = s2 tp) :
    checkOSWindowFromPB.match_5 (fun _ => β) x n s1 = checkOSWindowFromPB.match_5 (fun _ => β) x n s2 := by
  cases x with | none => rfl | some tp => exact h tp

private theorem checkOneSampleV4_eq (cIdx ν : Nat) (tp : WindowThetaPlan)
    (h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2 : Nat)
    (orderSums : List (Nat × Nat)) (shBits wChunk : Nat) (chunks : List Nat) (wantNeg : Bool) (m : Nat) :
    checkOneSampleV4 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
      (shiftSums31 orderSums) shBits wChunk chunks wantNeg m =
    checkOneSampleDirect cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
      orderSums shBits wChunk chunks wantNeg m := by
  unfold checkOneSampleV4 checkOneSampleDirect
  simp (config := { zeta := false, zetaDelta := false, zetaHave := false }) only
    [extractCombineOrdersV4_eq, optNat_match_eq]

private theorem checkLeafItemsV4_eq (kM1 cIdx ν : Nat) (tp : WindowThetaPlan)
    (h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2 : Nat)
    (orderSums : List (Nat × Nat)) (lo wChunk : Nat) (chunks : List Nat) :
    ∀ (wantNeg : Bool) (ms : List Nat),
      checkLeafItemsV4 kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
        (shiftSums31 orderSums) lo wChunk chunks wantNeg ms =
      checkLeafItems kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
        orderSums lo wChunk chunks wantNeg ms
  | _, [] => rfl
  | wantNeg, m :: rest => by
    have ih := checkLeafItemsV4_eq kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
      orderSums lo wChunk chunks (!wantNeg) rest
    unfold checkLeafItemsV4 checkLeafItems
    simp (config := { zeta := false, zetaDelta := false, zetaHave := false }) only [checkOneSampleV4_eq, ih]

private theorem extAndCheckTreeV4_eq (kM1 cIdx ν : Nat) (tp : WindowThetaPlan)
    (h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2 : Nat)
    (orderSums : List (Nat × Nat)) :
    ∀ (t : IdxTree) (wBig : Nat) (bigs : List Nat) (wantNeg : Bool),
      extAndCheckTreeV4 kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
        (shiftSums31 orderSums) t wBig bigs wantNeg =
      extAndCheckTree kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
        orderSums t wBig bigs wantNeg
  | .empty, _, _, _ => rfl
  | .leaf lo ms, wChunk, bigs, wantNeg =>
    checkLeafItemsV4_eq kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
      orderSums lo wChunk bigs wantNeg ms
  | .node sh .empty r, wBig, bigs, wantNeg =>
    extAndCheckTreeV4_eq kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
      orderSums r (Nat.shiftRight wBig sh) (splitBigsHi sh bigs) wantNeg
  | .node sh (.leaf lo ms) .empty, wBig, bigs, wantNeg =>
    extAndCheckTreeV4_eq kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
      orderSums (.leaf lo ms) _ _ wantNeg
  | .node sh (.node shL lL rL) .empty, wBig, bigs, wantNeg =>
    extAndCheckTreeV4_eq kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
      orderSums (.node shL lL rL) _ _ wantNeg
  | .node sh (.leaf lo ms) (.leaf loR msR), wBig, bigs, wantNeg => by
    have ihL := extAndCheckTreeV4_eq kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2 orderSums (.leaf lo ms)
    have ihR := extAndCheckTreeV4_eq kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2 orderSums (.leaf loR msR)
    unfold extAndCheckTreeV4 extAndCheckTree
    simp (config := { zeta := false, zetaDelta := false, zetaHave := false }) only [ihL, ihR, optBool_tree_eq]
  | .node sh (.leaf lo ms) (.node shR lR rR), wBig, bigs, wantNeg => by
    have ihL := extAndCheckTreeV4_eq kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2 orderSums (.leaf lo ms)
    have ihR := extAndCheckTreeV4_eq kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2 orderSums (.node shR lR rR)
    unfold extAndCheckTreeV4 extAndCheckTree
    simp (config := { zeta := false, zetaDelta := false, zetaHave := false }) only [ihL, ihR, optBool_tree_eq]
  | .node sh (.node shL lL rL) (.leaf loR msR), wBig, bigs, wantNeg => by
    have ihL := extAndCheckTreeV4_eq kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2 orderSums (.node shL lL rL)
    have ihR := extAndCheckTreeV4_eq kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2 orderSums (.leaf loR msR)
    unfold extAndCheckTreeV4 extAndCheckTree
    simp (config := { zeta := false, zetaDelta := false, zetaHave := false }) only [ihL, ihR, optBool_tree_eq]
  | .node sh (.node shL lL rL) (.node shR lR rR), wBig, bigs, wantNeg => by
    have ihL := extAndCheckTreeV4_eq kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2 orderSums (.node shL lL rL)
    have ihR := extAndCheckTreeV4_eq kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2 orderSums (.node shR lR rR)
    unfold extAndCheckTreeV4 extAndCheckTree
    simp (config := { zeta := false, zetaDelta := false, zetaHave := false }) only [ihL, ihR, optBool_tree_eq]

/-- Exact equivalence: a verified shared `BluesteinCore` + `checkOSWindowWithCore` implies
    `checkOSWindowFromPB cert pb = true`, ready for `checkOSWindowChunked_zeros`! -/
theorem checkOSWindowWithCore_sound {cert : OSWindowCert} {core : BluesteinCore} {pb : PackBundle}
    (hCore : buildBluesteinCore
      (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96)
      cert.K cert.M cert.cIdx = some core)
    (hCheck : checkOSWindowWithCore cert core pb = true) :
    checkOSWindowFromPB cert pb = true := by
  have hEq : checkOSWindowWithCore cert core pb = checkOSWindowFromPB cert pb := by
    unfold checkOSWindowWithCore checkOSWindowFromPB
    simp (config := { zeta := false, zetaDelta := false, zetaHave := false }) only
      [extAndCheckTreeV4_eq, win_m1_eq, win_m3_eq, win_m5_eq]
    apply ite_congr_r
    apply opt_m7_congr; intro tNegQ errRS0
    apply opt_m5_congr; intro tp
    extract_lets tcNum h96 du96 halfDu96 alpha96 halfAlpha96 maxGap96
    apply ite_congr_r
    have hC : buildBluesteinCore alpha96 cert.K cert.M cert.cIdx = some core := hCore
    rw [hC]
  exact hEq.symm.trans hCheck

/-- Standalone `v4` Phase-3 soundness: `checkOSWindowFromPBV4 cert pb = true` directly implies
    `checkOSWindowFromPB cert pb = true` (zero `BluesteinCore` serialization needed!). -/
theorem checkOSWindowFromPBV4_sound {cert : OSWindowCert} {pb : PackBundle}
    (h : checkOSWindowFromPBV4 cert pb = true) :
    checkOSWindowFromPB cert pb = true := by
  unfold checkOSWindowFromPBV4 at h
  dsimp only at h
  cases hc : buildBluesteinCore
      (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96)
      cert.K cert.M cert.cIdx with
  | none => rw [hc] at h; cases h
  | some core =>
    rw [hc] at h
    exact checkOSWindowWithCore_sound hc h

#print axioms log1pInv96Fast_eq
#print axioms fastSqrtNext_eq
#print axioms checkSieveChunkV4_sound
#print axioms checkBluesteinCore_sound
#print axioms checkOSWindowWithCore_sound
#print axioms checkOSWindowFromPBV4_sound

end Buthe.StageTwo.Opt.OSV4Bridge
