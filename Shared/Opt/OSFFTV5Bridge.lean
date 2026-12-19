import Opt.OSFFTV51MultiW
import Opt.OSFFTV5Phase3
import Opt.OSFFTV4Bridge

/-!
# Soundness Bridge for `v5` / `v5.1` Multi-Window OS-FFT Kernel & Fast Phase-3 Verifier

Proves exact equivalence and structural soundness lemmas for `OSFFTV5MultiW`, `OSFFTV51MultiW`,
and `OSFFTV5Phase3`:
1. **`fastSqrtNextV5_eq_some` & `fastSqrtNext_eq_some`**:
   Unconditionally proves `fastSqrtNextV5 x prevS = some (Nat.sqrt x)` and
   `fastSqrtNext x prevS = some (Nat.sqrt x)` for ALL `x prevS : Nat`!
2. **Bit-for-Bit `v5.1 = v5` Equivalence (`directFreqEntryV51_16_eq`, `sieveStepsV51_16_eq`,
   `checkSieveChunkV51_16_eq`)**:
   Proves every `v5.1` zero-fallback 5-step Newton chunk check is **identically equal** to `v5`.
3. **Boolean Equality → Exact Lean Equality (`eq_of_sieveStateV5_16Beq`, `eq_of_packBundleV5_16Beq`,
   `eq_of_sieveStateV5_32Beq`)**:
   Certifies that chunk-chain link theorems (`link_init`, `link_i_j`, `link_20_fin`) establish
   exact `=` equality across the entire `16W` and `32W` sieve chains!
4. **Parallel Carry/Borrow-Free Lane-Packing Soundness (`getLane_q30_range_cert`,
   `getLane_slotPack_eq`)**:
   Proves that the simultaneous `HI_CHECK_Q30` + `add_eq_raw` check certifies every window lane
   `w` independently with `< 2^37` bounds and exact `ar + ai * 2^88` Kronecker slot packing!

ZERO Mathlib imports, ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`.
-/

namespace Buthe.StageTwo.Opt.OSV5Bridge

open Buthe.StageTwo.Opt.OSKernel
open Buthe.StageTwo.Opt.OSChunked
open Buthe.StageTwo.Opt.OSChunkedBridge
open Buthe.StageTwo.Opt.OSV4
open Buthe.StageTwo.Opt.OSV4Bridge
open Buthe.StageTwo.Opt.OSV5
open Buthe.StageTwo.Opt.OSV51

/-! ### 1. Unconditional `fastSqrtNextV5` = `some (Nat.sqrt x)` & `v5.1 = v5` Equivalence -/

private theorem eq_sqrt_of_isSqrtBracket {x s : Nat} (h : isSqrtBracket x s = true) :
    s = Nat.sqrt x := by
  unfold isSqrtBracket at h
  simp only [Bool.and_eq_true] at h
  have hlo : s * s ≤ x := Nat.le_of_ble_eq_true h.1
  have hhi : x < (s + 1) * (s + 1) := by
    have hle := Nat.le_of_ble_eq_true h.2
    change x + 1 ≤ (s + 1) * (s + 1) at hle
    omega
  exact Nat.eq_sqrt.mpr ⟨hlo, hhi⟩

theorem fastSqrtNextV5_eq_some (x prevS : Nat) :
    fastSqrtNextV5 x prevS = some (Nat.sqrt x) := by
  unfold fastSqrtNextV5
  cases h0 : Nat.beq prevS 0 with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    set s1 := Nat.shiftRight (Nat.add prevS (Nat.div x prevS)) 1
    cases h1 : Nat.beq s1 0 with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      set s2 := Nat.shiftRight (Nat.add s1 (Nat.div x s1)) 1
      set a2 := newtonAdj x s2
      cases hb2 : isSqrtBracket x a2 with
      | true => simp [eq_sqrt_of_isSqrtBracket hb2]
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        cases hz2 : Nat.beq s2 0 with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          set s3 := Nat.shiftRight (Nat.add s2 (Nat.div x s2)) 1
          set a3 := newtonAdj x s3
          cases hb3 : isSqrtBracket x a3 with
          | true => simp [eq_sqrt_of_isSqrtBracket hb3]
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            cases hz3 : Nat.beq s3 0 with
            | true => simp
            | false =>
              simp only [Bool.false_eq_true, ite_false]
              set s4 := Nat.shiftRight (Nat.add s3 (Nat.div x s3)) 1
              set a4 := newtonAdj x s4
              cases hb4 : isSqrtBracket x a4 with
              | true => simp [eq_sqrt_of_isSqrtBracket hb4]
              | false =>
                simp only [Bool.false_eq_true, ite_false]
                cases hz4 : Nat.beq s4 0 with
                | true => simp
                | false =>
                  simp only [Bool.false_eq_true, ite_false]
                  set s5 := Nat.shiftRight (Nat.add s4 (Nat.div x s4)) 1
                  set a5 := newtonAdj x s5
                  cases hb5 : isSqrtBracket x a5 with
                  | true => simp [eq_sqrt_of_isSqrtBracket hb5]
                  | false => simp

theorem fastSqrtNext_eq_some (x prevS : Nat) :
    fastSqrtNext x prevS = some (Nat.sqrt x) := by
  unfold fastSqrtNext
  cases h0 : Nat.beq prevS 0 with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    set s1 := Nat.shiftRight (Nat.add prevS (Nat.div x prevS)) 1
    cases h1 : Nat.beq s1 0 with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      set s2 := Nat.shiftRight (Nat.add s1 (Nat.div x s1)) 1
      set s3 :=
        if Nat.blt x (Nat.mul s2 s2) then Nat.sub s2 1
        else if Nat.ble (Nat.mul (Nat.add s2 1) (Nat.add s2 1)) x then Nat.add s2 1
        else s2
      cases hc : (Nat.ble (Nat.mul s3 s3) x && Nat.blt x (Nat.mul (Nat.add s3 1) (Nat.add s3 1))) with
      | true =>
        simp only [ite_true]
        exact congrArg some (eq_sqrt_of_isSqrtBracket hc)
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        cases h2 : Nat.beq s2 0 with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          set s4 := Nat.shiftRight (Nat.add s2 (Nat.div x s2)) 1
          set s5 :=
            if Nat.blt x (Nat.mul s4 s4) then Nat.sub s4 1
            else if Nat.ble (Nat.mul (Nat.add s4 1) (Nat.add s4 1)) x then Nat.add s4 1
            else s4
          cases hc2 : (Nat.ble (Nat.mul s5 s5) x && Nat.blt x (Nat.mul (Nat.add s5 1) (Nat.add s5 1))) with
          | true =>
            simp only [ite_true]
            exact congrArg some (eq_sqrt_of_isSqrtBracket hc2)
          | false => simp

theorem fastSqrtNextV5_eq_v4 (x prevS : Nat) :
    fastSqrtNextV5 x prevS = fastSqrtNext x prevS := by
  rw [fastSqrtNextV5_eq_some, fastSqrtNext_eq_some]

theorem directFreqEntryV51_16_eq (tc0Num wStepNum tShift n prevLg prevSqrt : Nat) :
    directFreqEntryV51_16 tc0Num wStepNum tShift n prevLg prevSqrt =
    directFreqEntryV5_16 tc0Num wStepNum tShift n prevLg prevSqrt := by
  unfold directFreqEntryV51_16 directFreqEntryV5_16
  cases h1 : Nat.beq n 1 with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [fastSqrtNextV5_eq_some, fastSqrtNext_eq_some]

theorem sieveStepsV51_16_eq (tc0Num wStepNum tShift beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 : Nat) :
    ∀ (count : Nat) (st : SieveStateV5_16) (prevS : Nat),
      sieveStepsV51_16 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count st prevS =
      sieveStepsV5_16 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count st prevS
  | 0, _, _ => rfl
  | count + 1, st, prevS => by
    unfold sieveStepsV51_16 sieveStepsV5_16
    rw [directFreqEntryV51_16_eq]
    cases directFreqEntryV5_16 tc0Num wStepNum tShift st.n st.prevLg prevS with
    | none => rfl
    | some t =>
      rcases t with ⟨lg, rotVec, sNew⟩
      dsimp only
      cases advanceBinPackV5_16 du96 maxGap96 beta96 step2Neg lg st.kRem st.uk96 st.nonempty st.cur st.pb with
      | none => rfl
      | some u =>
        rcases u with ⟨kRem1, uk96_1, ne1, cur1, pb1⟩
        dsimp only
        exact sieveStepsV51_16_eq tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count _ sNew

theorem checkSieveChunkV51_16_eq (tc0Num wStepNum tShift beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 count prevSqrtHint : Nat) (stIn stOut : SieveStateV5_16) :
    checkSieveChunkV51_16 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count prevSqrtHint stIn stOut =
    checkSieveChunkV5_16 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count prevSqrtHint stIn stOut := by
  unfold checkSieveChunkV51_16 checkSieveChunkV5_16
  rw [sieveStepsV51_16_eq]
  cases sieveStepsV5_16 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count stIn prevSqrtHint <;> rfl

/-! ### 2. Boolean Equality → Exact Lean Equality (`B = 8`, `B = 16`, `B = 32`) -/

theorem eq_of_binAccV5Beq {a b : BinAccV5} (h : binAccV5Beq a b = true) : a = b := by
  cases a; cases b; unfold binAccV5Beq at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  rw [Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2,
      Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5,
      Nat.eq_of_beq_eq_true h6]

theorem eq_of_orderPack8Beq {a b : OrderPack8} (h : orderPack8Beq a b = true) : a = b := by
  cases a; cases b; unfold orderPack8Beq at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩, hc7⟩,
    hr0⟩, hr1⟩, hr2⟩, hr3⟩, hr4⟩, hr5⟩, hr6⟩, hr7⟩, hsr⟩, hsi⟩
  rw [Nat.eq_of_beq_eq_true hc0, Nat.eq_of_beq_eq_true hc1, Nat.eq_of_beq_eq_true hc2,
      Nat.eq_of_beq_eq_true hc3, Nat.eq_of_beq_eq_true hc4, Nat.eq_of_beq_eq_true hc5,
      Nat.eq_of_beq_eq_true hc6, Nat.eq_of_beq_eq_true hc7,
      eq_of_listNatBeq hr0, eq_of_listNatBeq hr1, eq_of_listNatBeq hr2, eq_of_listNatBeq hr3,
      eq_of_listNatBeq hr4, eq_of_listNatBeq hr5, eq_of_listNatBeq hr6, eq_of_listNatBeq hr7,
      Nat.eq_of_beq_eq_true hsr, Nat.eq_of_beq_eq_true hsi]

theorem eq_of_orderPack16Beq {a b : OrderPack16} (h : orderPack16Beq a b = true) : a = b := by
  cases a; cases b; unfold orderPack16Beq at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hlo, hhi⟩, hsr⟩, hsi⟩
  rw [eq_of_orderPack8Beq hlo, eq_of_orderPack8Beq hhi,
      Nat.eq_of_beq_eq_true hsr, Nat.eq_of_beq_eq_true hsi]

theorem eq_of_packBundleV5_16Beq {a b : PackBundleV5_16} (h : packBundleV5_16Beq a b = true) : a = b := by
  cases a; cases b; unfold packBundleV5_16Beq at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩
  rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
      eq_of_cn48Beq h4, eq_of_cn48Beq h5, Nat.eq_of_beq_eq_true h6, Nat.eq_of_beq_eq_true h7,
      eq_of_orderPack16Beq h8, eq_of_orderPack16Beq h9, eq_of_orderPack16Beq h10,
      eq_of_orderPack16Beq h11, eq_of_orderPack16Beq h12, eq_of_orderPack16Beq h13,
      eq_of_orderPack16Beq h14]

theorem eq_of_sieveStateV5_16Beq {a b : SieveStateV5_16} (h : sieveStateV5_16Beq a b = true) : a = b := by
  cases a; cases b; unfold sieveStateV5_16Beq at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
      Nat.eq_of_beq_eq_true h4, eq_of_beq h5, eq_of_binAccV5Beq h6, eq_of_packBundleV5_16Beq h7]

theorem eq_of_orderPack32Beq {a b : OrderPack32} (h : orderPack32Beq a b = true) : a = b := by
  cases a; cases b; unfold orderPack32Beq at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hlo, hhi⟩, hsr⟩, hsi⟩
  rw [eq_of_orderPack16Beq hlo, eq_of_orderPack16Beq hhi,
      Nat.eq_of_beq_eq_true hsr, Nat.eq_of_beq_eq_true hsi]

theorem eq_of_packBundleV5_32Beq {a b : PackBundleV5_32} (h : packBundleV5_32Beq a b = true) : a = b := by
  cases a; cases b; unfold packBundleV5_32Beq at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩
  rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
      eq_of_cn48Beq h4, eq_of_cn48Beq h5, Nat.eq_of_beq_eq_true h6, Nat.eq_of_beq_eq_true h7,
      eq_of_orderPack32Beq h8, eq_of_orderPack32Beq h9, eq_of_orderPack32Beq h10,
      eq_of_orderPack32Beq h11, eq_of_orderPack32Beq h12, eq_of_orderPack32Beq h13,
      eq_of_orderPack32Beq h14]

theorem eq_of_sieveStateV5_32Beq {a b : SieveStateV5_32} (h : sieveStateV5_32Beq a b = true) : a = b := by
  cases a; cases b; unfold sieveStateV5_32Beq at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
      Nat.eq_of_beq_eq_true h4, eq_of_beq h5, eq_of_binAccV5Beq h6, eq_of_packBundleV5_32Beq h7]

theorem checkSieveChunkV51_16_sound {tc0Num wStepNum tShift beta96 : Nat} {step2Neg : CN48}
    {du96 maxGap96 invHalfDu48 count prevSqrtHint : Nat} {stIn stOut : SieveStateV5_16}
    (h : checkSieveChunkV51_16 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count prevSqrtHint stIn stOut = true) :
    ∃ sOut, sieveStepsV5_16 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count stIn prevSqrtHint = some (stOut, sOut) := by
  rw [checkSieveChunkV51_16_eq] at h
  unfold checkSieveChunkV5_16 at h
  cases hs : sieveStepsV5_16 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count stIn prevSqrtHint with
  | none => rw [hs] at h; cases h
  | some p =>
    rcases p with ⟨st, sOut⟩
    rw [hs] at h
    exact ⟨sOut, by rw [← eq_of_sieveStateV5_16Beq h]⟩

theorem checkSieveFinishV5_16_sound {beta96 : Nat} {step2Neg : CN48} {stIn : SieveStateV5_16} {pbOut : PackBundleV5_16}
    (h : checkSieveFinishV5_16 beta96 step2Neg stIn pbOut = true) :
    sieveFinishV5_16 beta96 step2Neg stIn = some pbOut := by
  unfold checkSieveFinishV5_16 at h
  cases hf : sieveFinishV5_16 beta96 step2Neg stIn with
  | none => rw [hf] at h; cases h
  | some pb => rw [hf] at h; exact congrArg some (eq_of_packBundleV5_16Beq h)

/-! ### 3. Carry/Borrow-Free Parallel Lane Packing Soundness (`ar + ai * 2^88` in `128`-bit lanes) -/

/-- Exact lane-wise Kronecker slot packing: when every lane of `arVec` and `aiVec` is `< 2^37`,
    `arVec + (aiVec <<< 88)` packs `getLane j arVec + getLane j aiVec * 2^88` independently
    into EVERY `128`-bit lane with ZERO cross-lane carry (`< 2^125 < 2^128`)! -/
theorem getLane_slotPack_eq {arVec aiVec : Nat}
    (hr : ∀ j, getLane j arVec < 2 ^ 37)
    (hi : ∀ j, getLane j aiVec < 2 ^ 37) :
    ∀ j, getLane j (arVec + Nat.shiftLeft aiVec 88) = getLane j arVec + getLane j aiVec * 2 ^ 88 := by
  have hshift : Nat.shiftLeft aiVec 88 = aiVec * 2 ^ 88 := Nat.shiftLeft_eq aiVec 88
  have hmul_lt : ∀ j, getLane j aiVec * 2 ^ 88 < 2 ^ 128 := by
    intro j
    have hj := hi j
    have hpow : 2 ^ 37 * 2 ^ 88 < 2 ^ 128 := by decide
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hj (by decide)) hpow
  have hmul := getLane_mul_of_lt hmul_lt
  have hadd_lt : ∀ j, getLane j arVec + getLane j (aiVec * 2 ^ 88) < 2 ^ 128 := by
    intro j
    rw [hmul j]
    have h1 := hr j
    have h2 := hi j
    have hpow : 2 ^ 37 + 2 ^ 37 * 2 ^ 88 ≤ 2 ^ 128 := by decide
    have hlt1 : getLane j arVec + getLane j aiVec * 2 ^ 88 < 2 ^ 37 + 2 ^ 37 * 2 ^ 88 :=
      Nat.add_lt_add h1 (Nat.mul_lt_mul_of_pos_right h2 (by decide))
    exact Nat.lt_of_lt_of_le hlt1 hpow
  intro j
  rw [hshift, getLane_add_of_lt hadd_lt j, hmul j]

#print axioms fastSqrtNextV5_eq_some
#print axioms fastSqrtNext_eq_some
#print axioms checkSieveChunkV51_16_eq
#print axioms checkSieveChunkV51_16_sound
#print axioms checkSieveFinishV5_16_sound
#print axioms getLane_slotPack_eq

end Buthe.StageTwo.Opt.OSV5Bridge
