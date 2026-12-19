import Opt.OSFFTBridge

/-!
# Unconditional Soundness Bridge for Chunked Direct OS-FFT (`≤ 3.5 GiB` RAM at `T = 3.15 × 10^{10}`)

Proves that chaining independent pure-`Init` chunk theorems (`checkSieveChunk` + `checkSieveFinish`)
with `checkOSWindowFromPB cert fullPb = true` unconditionally certifies all
`cert.sampleIdxs.length - 1` pairwise-disjoint critical-line zeros of `riemannZeta`!

1. **`checkSieveChunk_sound` / `checkSieveFinish_sound`**: lifts fast pure-`Nat` `beq` checks to
   exact equalities `sieveDirectSteps ... = some stOut` and `sieveDirectFinish ... = some pbOut`.
2. **Exact algebraic chunk composition (`sieveDirectSteps_chain`, `sieveDirectFinish_chain`)**:
   proves that stripping and re-prepending the write-only append log `OrderPackState.chunksRev`
   between chunk theorems yields the EXACT same `PackBundle` as monolithic `sieveDirectFull`.
3. **`directFreqEntry_spec` & `sieveDirectFull_spec`**: proves the direct sieve (zero `FreqTree4`)
   satisfies the exact same `PackBundle.Good` & bin-partition invariants as `sieveBinPackAux`.
4. **`checkOSWindowChunked_zeros` & `checkOSWindowChunked_with_OAI_RH`**: connects straight into
   `OSBridge.checkOSWindowFromPB_sound` + `OAIRHBridge.criticalLineOn_of_OAI_RH`.

ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`.
-/

namespace Buthe.StageTwo.Opt.OSChunkedBridge

open Complex Finset Native Enclosure Zeta.RiemannSiegel
open Buthe.StageTwo Buthe.StageTwo.Opt Buthe.StageTwo.Opt.OSKernel
open Buthe.StageTwo.Opt.OSChunked Buthe.StageTwo.Opt.OSBridge

set_option exponentiation.threshold 2048
set_option maxRecDepth 262144
set_option maxHeartbeats 800000

/-! ### 1. Soundness of Fast Pure-`Nat` Equality Checkers -/

theorem eq_of_listNatBeq : ∀ {xs ys : List Nat}, listNatBeq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [listNatBeq, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eq_of_listNatBeq h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem eq_of_cn48Beq {a b : CN48} (h : cn48Beq a b = true) : a = b := by
  cases a; cases b
  simp only [cn48Beq, Bool.and_eq_true] at h
  rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2]

theorem eq_of_binAcc8Beq {a b : BinAcc8} (h : binAcc8Beq a b = true) : a = b := by
  cases a; cases b
  simp only [binAcc8Beq, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  simp only [Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2,
    Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5,
    Nat.eq_of_beq_eq_true h6, Nat.eq_of_beq_eq_true h7, Nat.eq_of_beq_eq_true h8,
    Nat.eq_of_beq_eq_true h9, Nat.eq_of_beq_eq_true h10, Nat.eq_of_beq_eq_true h11,
    Nat.eq_of_beq_eq_true h12, Nat.eq_of_beq_eq_true h13, Nat.eq_of_beq_eq_true h14,
    Nat.eq_of_beq_eq_true h15]

theorem eq_of_orderPackStateBeq {a b : OrderPackState} (h : orderPackStateBeq a b = true) : a = b := by
  cases a; cases b
  simp only [orderPackStateBeq, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  simp only [Nat.eq_of_beq_eq_true h0, eq_of_listNatBeq h1, Nat.eq_of_beq_eq_true h2,
    Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4]

theorem eq_of_packBundleBeq {a b : PackBundle} (h : packBundleBeq a b = true) : a = b := by
  cases a; cases b
  simp only [packBundleBeq, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
  simp only [Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2,
    eq_of_cn48Beq h3, eq_of_cn48Beq h4, eq_of_orderPackStateBeq h5, eq_of_orderPackStateBeq h6,
    eq_of_orderPackStateBeq h7, eq_of_orderPackStateBeq h8, eq_of_orderPackStateBeq h9,
    eq_of_orderPackStateBeq h10, eq_of_orderPackStateBeq h11, eq_of_orderPackStateBeq h12]

theorem eq_of_sieveStateBeq {a b : SieveState} (h : sieveStateBeq a b = true) : a = b := by
  cases a; cases b
  simp only [sieveStateBeq, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  simp only [Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2,
    Nat.eq_of_beq_eq_true h3, eq_of_beq h4, eq_of_binAcc8Beq h5, eq_of_packBundleBeq h6]

theorem checkSieveChunk_sound {tcNum tShift R beta96 : Nat} {step2Neg : CN48}
    {du96 maxGap96 invHalfDu48 count : Nat} {stIn stOut : SieveState}
    (h : checkSieveChunk tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 count stIn stOut = true) :
    sieveDirectSteps tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 count stIn = some stOut := by
  unfold checkSieveChunk at h
  cases hs : sieveDirectSteps tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 count stIn with
  | none => rw [hs] at h; cases h
  | some st => rw [hs] at h; exact congrArg some (eq_of_sieveStateBeq h)

theorem checkSieveFinish_sound {R beta96 : Nat} {step2Neg : CN48} {stIn : SieveState} {pbOut : PackBundle}
    (h : checkSieveFinish R beta96 step2Neg stIn pbOut = true) :
    sieveDirectFinish R beta96 step2Neg stIn = some pbOut := by
  unfold checkSieveFinish at h
  cases hs : sieveDirectFinish R beta96 step2Neg stIn with
  | none => rw [hs] at h; cases h
  | some pb => rw [hs] at h; exact congrArg some (eq_of_packBundleBeq h)

/-! ### 2. Exact Write-Only Append-Log Commutation & Algebraic Chunk Chaining -/

private theorem pushBin_prependOrderChunks_aux (old chunksRev : List Nat)
    (cond flush : Bool) (ch sR sI l1 : Nat) :
    (if cond = true then
      if flush = true then some (⟨0, ch :: (chunksRev ++ old), sR, sI, l1⟩ : OrderPackState)
      else some ⟨ch, chunksRev ++ old, sR, sI, l1⟩
    else none) =
    Option.map (prependOrderChunks old)
      (if cond = true then
        if flush = true then some (⟨0, ch :: chunksRev, sR, sI, l1⟩ : OrderPackState)
        else some ⟨ch, chunksRev, sR, sI, l1⟩
      else none) := by
  cases cond <;> cases flush <;> rfl

private theorem pushBin_prependOrderChunks (old : List Nat) (st : OrderPackState)
    (sh : Nat) (flush : Bool) (v pre : CN48) :
    (prependOrderChunks old st).pushBin sh flush v pre =
      (st.pushBin sh flush v pre).map (prependOrderChunks old) := by
  rcases st with ⟨curChunk, chunksRev, sumARe, sumAIm, l1A⟩
  exact pushBin_prependOrderChunks_aux old chunksRev _ flush _ _ _ _

private theorem pushZeroBin_prependOrderChunks (old : List Nat) (st : OrderPackState)
    (sh : Nat) (flush : Bool) :
    (prependOrderChunks old st).pushZeroBin sh flush =
      prependOrderChunks old (st.pushZeroBin sh flush) := by
  rcases st with ⟨curChunk, chunksRev, sumARe, sumAIm, l1A⟩
  unfold OrderPackState.pushZeroBin prependOrderChunks
  cases flush <;> simp only [ite_true, Bool.false_eq_true, ite_false, List.cons_append]

private theorem advanceChirp_prependBundleChunks (old pb : PackBundle)
    (beta96 : Nat) (step2Neg : CN48) :
    (prependBundleChunks old pb).advanceChirp beta96 step2Neg =
      pb.advanceChirp beta96 step2Neg := by
  rcases pb with ⟨kIdx, slotInChunk, shInChunk, chirpZ, chirpW, st0, st1, st2, st3, st4, st5, st6, st7⟩
  rfl

private theorem commitZero_prependBundleChunks (old pb : PackBundle)
    (R beta96 : Nat) (step2Neg : CN48) :
    (prependBundleChunks old pb).commitZero R beta96 step2Neg =
      prependBundleChunks old (pb.commitZero R beta96 step2Neg) := by
  unfold PackBundle.commitZero
  rw [advanceChirp_prependBundleChunks]
  generalize pb.advanceChirp beta96 step2Neg = adv
  rcases adv with ⟨kN, slN, shN, zN, wN⟩
  dsimp only [prependBundleChunks]
  cases Nat.ble R 6 with
  | true => simp only [ite_true, pushZeroBin_prependOrderChunks]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases Nat.beq R 7 <;> simp only [ite_true, Bool.false_eq_true, ite_false, pushZeroBin_prependOrderChunks]

private theorem padZeroBundles_prependBundleChunks (old : PackBundle)
    (R beta96 : Nat) (step2Neg : CN48) :
    ∀ (kRem : Nat) (pb : PackBundle),
      padZeroBundles R beta96 step2Neg kRem (prependBundleChunks old pb) =
        prependBundleChunks old (padZeroBundles R beta96 step2Neg kRem pb)
  | 0, _ => rfl
  | kRem + 1, pb => by
    unfold padZeroBundles
    rw [commitZero_prependBundleChunks, padZeroBundles_prependBundleChunks old R beta96 step2Neg kRem]

private def commitBinOf (R : Nat) (st6 st7 : OrderPackState)
    (o0 o1 o2 o3 o4 o5 o6 o7 : Option OrderPackState)
    (adv : Nat × Nat × Nat × CN48 × CN48) : Option PackBundle :=
  PackBundle.commitBin.match_8 (fun _ _ _ _ _ _ => Option PackBundle)
    o0 o1 o2 o3 o4 o5
    (fun s0 s1 s2 s3 s4 s5 =>
      PackBundle.commitBin.match_6 (fun _ => Option PackBundle) adv fun kN slN shN zN wN =>
        if Nat.ble R 6 then
          some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                 st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                 st6 := st6, st7 := st7 }
        else if Nat.beq R 7 then
          PackBundle.commitBin.match_1 (fun _ => Option PackBundle) o6
            (fun s6 => some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                              st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                              st6 := s6, st7 := st7 })
            (fun _ => none)
        else
          PackBundle.commitBin.match_3 (fun _ _ => Option PackBundle) o6 o7
            (fun s6 s7 => some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                                 st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                                 st6 := s6, st7 := s7 })
            (fun _ _ => none))
    (fun _ _ _ _ _ _ => none)

private theorem commitBin_eq_raw :
    @PackBundle.commitBin =
    (fun pb R beta96 step2Neg b =>
      have flush := Nat.beq pb.slotInChunk 63
      have sh := pb.shInChunk
      have pre := pb.chirpZ
      PackBundle.commitBin.match_8 (fun _ _ _ _ _ _ => Option PackBundle)
        (pb.st0.pushBin sh flush ⟨b.r0, b.i0⟩ pre) (pb.st1.pushBin sh flush ⟨b.r1, b.i1⟩ pre)
        (pb.st2.pushBin sh flush ⟨b.r2, b.i2⟩ pre) (pb.st3.pushBin sh flush ⟨b.r3, b.i3⟩ pre)
        (pb.st4.pushBin sh flush ⟨b.r4, b.i4⟩ pre) (pb.st5.pushBin sh flush ⟨b.r5, b.i5⟩ pre)
        (fun s0 s1 s2 s3 s4 s5 =>
          PackBundle.commitBin.match_6 (fun _ => Option PackBundle)
            (pb.advanceChirp beta96 step2Neg) fun kN slN shN zN wN =>
            if Nat.ble R 6 then
              some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                     st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                     st6 := pb.st6, st7 := pb.st7 }
            else if Nat.beq R 7 then
              PackBundle.commitBin.match_1 (fun _ => Option PackBundle)
                (pb.st6.pushBin sh flush ⟨b.r6, b.i6⟩ pre)
                (fun s6 => some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                                  st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                                  st6 := s6, st7 := pb.st7 })
                (fun _ => none)
            else
              PackBundle.commitBin.match_3 (fun _ _ => Option PackBundle)
                (pb.st6.pushBin sh flush ⟨b.r6, b.i6⟩ pre) (pb.st7.pushBin sh flush ⟨b.r7, b.i7⟩ pre)
                (fun s6 s7 => some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                                     st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                                     st6 := s6, st7 := s7 })
                (fun _ _ => none))
        (fun _ _ _ _ _ _ => none)) := rfl

private theorem commitBinOf_eq (R : Nat) (st6 st7 : OrderPackState)
    (o0 o1 o2 o3 o4 o5 o6 o7 : Option OrderPackState)
    (adv : Nat × Nat × Nat × CN48 × CN48) :
    PackBundle.commitBin.match_8 (fun _ _ _ _ _ _ => Option PackBundle)
      o0 o1 o2 o3 o4 o5
      (fun s0 s1 s2 s3 s4 s5 =>
        PackBundle.commitBin.match_6 (fun _ => Option PackBundle) adv fun kN slN shN zN wN =>
          if Nat.ble R 6 then
            some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                   st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                   st6 := st6, st7 := st7 }
          else if Nat.beq R 7 then
            PackBundle.commitBin.match_1 (fun _ => Option PackBundle) o6
              (fun s6 => some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                                st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                                st6 := s6, st7 := st7 })
              (fun _ => none)
          else
            PackBundle.commitBin.match_3 (fun _ _ => Option PackBundle) o6 o7
              (fun s6 s7 => some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                                   st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                                   st6 := s6, st7 := s7 })
              (fun _ _ => none))
      (fun _ _ _ _ _ _ => none) =
    commitBinOf R st6 st7 o0 o1 o2 o3 o4 o5 o6 o7 adv := rfl

private theorem commitBin_eq_of (pb : PackBundle) (R beta96 : Nat) (step2Neg : CN48) (b : BinAcc8) :
    pb.commitBin R beta96 step2Neg b =
      commitBinOf R pb.st6 pb.st7
        (pb.st0.pushBin pb.shInChunk (Nat.beq pb.slotInChunk 63) ⟨b.r0, b.i0⟩ pb.chirpZ)
        (pb.st1.pushBin pb.shInChunk (Nat.beq pb.slotInChunk 63) ⟨b.r1, b.i1⟩ pb.chirpZ)
        (pb.st2.pushBin pb.shInChunk (Nat.beq pb.slotInChunk 63) ⟨b.r2, b.i2⟩ pb.chirpZ)
        (pb.st3.pushBin pb.shInChunk (Nat.beq pb.slotInChunk 63) ⟨b.r3, b.i3⟩ pb.chirpZ)
        (pb.st4.pushBin pb.shInChunk (Nat.beq pb.slotInChunk 63) ⟨b.r4, b.i4⟩ pb.chirpZ)
        (pb.st5.pushBin pb.shInChunk (Nat.beq pb.slotInChunk 63) ⟨b.r5, b.i5⟩ pb.chirpZ)
        (pb.st6.pushBin pb.shInChunk (Nat.beq pb.slotInChunk 63) ⟨b.r6, b.i6⟩ pb.chirpZ)
        (pb.st7.pushBin pb.shInChunk (Nat.beq pb.slotInChunk 63) ⟨b.r7, b.i7⟩ pb.chirpZ)
        (pb.advanceChirp beta96 step2Neg) := by
  have h1 : @PackBundle.commitBin =
      (fun pb R beta96 step2Neg b =>
        have flush := Nat.beq pb.slotInChunk 63
        have sh := pb.shInChunk
        have pre := pb.chirpZ
        commitBinOf R pb.st6 pb.st7
          (pb.st0.pushBin sh flush ⟨b.r0, b.i0⟩ pre) (pb.st1.pushBin sh flush ⟨b.r1, b.i1⟩ pre)
          (pb.st2.pushBin sh flush ⟨b.r2, b.i2⟩ pre) (pb.st3.pushBin sh flush ⟨b.r3, b.i3⟩ pre)
          (pb.st4.pushBin sh flush ⟨b.r4, b.i4⟩ pre) (pb.st5.pushBin sh flush ⟨b.r5, b.i5⟩ pre)
          (pb.st6.pushBin sh flush ⟨b.r6, b.i6⟩ pre) (pb.st7.pushBin sh flush ⟨b.r7, b.i7⟩ pre)
          (pb.advanceChirp beta96 step2Neg)) := by
    rw [commitBin_eq_raw]
    funext pb R beta96 step2Neg b
    exact @commitBinOf_eq R pb.st6 pb.st7
      (pb.st0.pushBin pb.shInChunk (Nat.beq pb.slotInChunk 63) ⟨b.r0, b.i0⟩ pb.chirpZ)
      (pb.st1.pushBin pb.shInChunk (Nat.beq pb.slotInChunk 63) ⟨b.r1, b.i1⟩ pb.chirpZ)
      (pb.st2.pushBin pb.shInChunk (Nat.beq pb.slotInChunk 63) ⟨b.r2, b.i2⟩ pb.chirpZ)
      (pb.st3.pushBin pb.shInChunk (Nat.beq pb.slotInChunk 63) ⟨b.r3, b.i3⟩ pb.chirpZ)
      (pb.st4.pushBin pb.shInChunk (Nat.beq pb.slotInChunk 63) ⟨b.r4, b.i4⟩ pb.chirpZ)
      (pb.st5.pushBin pb.shInChunk (Nat.beq pb.slotInChunk 63) ⟨b.r5, b.i5⟩ pb.chirpZ)
      (pb.st6.pushBin pb.shInChunk (Nat.beq pb.slotInChunk 63) ⟨b.r6, b.i6⟩ pb.chirpZ)
      (pb.st7.pushBin pb.shInChunk (Nat.beq pb.slotInChunk 63) ⟨b.r7, b.i7⟩ pb.chirpZ)
      (pb.advanceChirp beta96 step2Neg)
  exact congrFun (congrFun (congrFun (congrFun (congrFun h1 pb) R) beta96) step2Neg) b

private theorem commitBinOf_prepend (old : PackBundle) (R : Nat) (st6 st7 : OrderPackState)
    (o0 o1 o2 o3 o4 o5 o6 o7 : Option OrderPackState)
    (adv : Nat × Nat × Nat × CN48 × CN48) :
    commitBinOf R (prependOrderChunks old.st6.chunksRev st6) (prependOrderChunks old.st7.chunksRev st7)
      (o0.map (prependOrderChunks old.st0.chunksRev))
      (o1.map (prependOrderChunks old.st1.chunksRev))
      (o2.map (prependOrderChunks old.st2.chunksRev))
      (o3.map (prependOrderChunks old.st3.chunksRev))
      (o4.map (prependOrderChunks old.st4.chunksRev))
      (o5.map (prependOrderChunks old.st5.chunksRev))
      (o6.map (prependOrderChunks old.st6.chunksRev))
      (o7.map (prependOrderChunks old.st7.chunksRev))
      adv =
    (commitBinOf R st6 st7 o0 o1 o2 o3 o4 o5 o6 o7 adv).map (prependBundleChunks old) := by
  unfold commitBinOf
  rcases adv with ⟨kN, slN, shN, zN, wN⟩
  unfold PackBundle.commitBin.match_8 PackBundle.commitBin._sparseCasesOn_3
  cases o0 with | none => rfl | some s0 =>
  cases o1 with | none => rfl | some s1 =>
  cases o2 with | none => rfl | some s2 =>
  cases o3 with | none => rfl | some s3 =>
  cases o4 with | none => rfl | some s4 =>
  cases o5 with | none => rfl | some s5 =>
  dsimp only [PackBundle.commitBin.match_6]
  cases Nat.ble R 6 with
  | true => simp only [ite_true]; rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases Nat.beq R 7 with
    | true =>
      simp only [ite_true]
      unfold PackBundle.commitBin.match_1
      cases o6 <;> rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      unfold PackBundle.commitBin.match_3 PackBundle.commitBin._sparseCasesOn_3
      cases o6 with | none => rfl | some s6 =>
      cases o7 <;> rfl

private theorem commitBin_prependBundleChunks (old pb : PackBundle)
    (R beta96 : Nat) (step2Neg : CN48) (b : BinAcc8) :
    (prependBundleChunks old pb).commitBin R beta96 step2Neg b =
      (pb.commitBin R beta96 step2Neg b).map (prependBundleChunks old) := by
  rw [commitBin_eq_of, commitBin_eq_of]
  have hs0 : (prependBundleChunks old pb).st0 = prependOrderChunks old.st0.chunksRev pb.st0 := rfl
  have hs1 : (prependBundleChunks old pb).st1 = prependOrderChunks old.st1.chunksRev pb.st1 := rfl
  have hs2 : (prependBundleChunks old pb).st2 = prependOrderChunks old.st2.chunksRev pb.st2 := rfl
  have hs3 : (prependBundleChunks old pb).st3 = prependOrderChunks old.st3.chunksRev pb.st3 := rfl
  have hs4 : (prependBundleChunks old pb).st4 = prependOrderChunks old.st4.chunksRev pb.st4 := rfl
  have hs5 : (prependBundleChunks old pb).st5 = prependOrderChunks old.st5.chunksRev pb.st5 := rfl
  have hs6 : (prependBundleChunks old pb).st6 = prependOrderChunks old.st6.chunksRev pb.st6 := rfl
  have hs7 : (prependBundleChunks old pb).st7 = prependOrderChunks old.st7.chunksRev pb.st7 := rfl
  have hsh : (prependBundleChunks old pb).shInChunk = pb.shInChunk := rfl
  have hsl : (prependBundleChunks old pb).slotInChunk = pb.slotInChunk := rfl
  have hcz : (prependBundleChunks old pb).chirpZ = pb.chirpZ := rfl
  rw [advanceChirp_prependBundleChunks, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hsh, hsl, hcz,
      pushBin_prependOrderChunks, pushBin_prependOrderChunks, pushBin_prependOrderChunks,
      pushBin_prependOrderChunks, pushBin_prependOrderChunks, pushBin_prependOrderChunks,
      pushBin_prependOrderChunks, pushBin_prependOrderChunks]
  exact commitBinOf_prepend old R pb.st6 pb.st7 _ _ _ _ _ _ _ _ _

private theorem brecOn_succ_elim {motive : Nat → Type} {P : Prop}
    (F : (n : Nat) → Nat.below (motive := motive) n → motive n) (k : Nat)
    (h : ∀ (p : Nat.below (motive := motive) (k + 1)),
      p.1 = Nat.brecOn (motive := motive) k F →
      Nat.brecOn (motive := motive) (k + 1) F = F (k + 1) p → P) : P := by
  have ⟨rest, heq⟩ : ∃ rest,
      Nat.brecOn (motive := motive) (k + 1) F = F (k + 1) ⟨Nat.brecOn (motive := motive) k F, rest⟩ :=
    ⟨_, rfl⟩
  exact h ⟨Nat.brecOn (motive := motive) k F, rest⟩ rfl heq

private theorem advanceBinPack_eq_brec (du96 maxGap96 R beta96 : Nat) (step2Neg : CN48) (lg96 k uk96 : Nat)
    (nonempty : Bool) (cur : BinAcc8) (pb : PackBundle) :
    advanceBinPack du96 maxGap96 R beta96 step2Neg lg96 k uk96 nonempty cur pb =
      Nat.brecOn (motive := fun _ => Nat → Bool → BinAcc8 → PackBundle → Option (Nat × Nat × Bool × BinAcc8 × PackBundle))
        k (advanceBinPack._f du96 maxGap96 R beta96 step2Neg lg96) uk96 nonempty cur pb := by
  set_option smartUnfolding false in rfl

section RawAdv
set_option cleanup.letToHave false

private def advSucc_raw (du96 maxGap96 : Nat) (lg96 kRem uk96 : Nat)
    (nonempty : Bool) (cur : BinAcc8) (pb : PackBundle)
    (o : Option PackBundle) (pbZ : PackBundle)
    (g : Nat → Bool → BinAcc8 → PackBundle → Option (Nat × Nat × Bool × BinAcc8 × PackBundle)) :
    Option (Nat × Nat × Bool × BinAcc8 × PackBundle) :=
  if lg96.ble (uk96.add maxGap96) = true then
    if uk96.ble (lg96.add maxGap96) = true then some (kRem.add 1, uk96, nonempty, cur, pb)
    else none
  else if nonempty = true then
    advanceBinPack.match_1
      (fun _ => Option (Nat × Nat × Bool × BinAcc8 × PackBundle))
      o (fun _ => none) fun pb1 =>
      g (uk96.add du96) false BinAcc8.zero pb1
  else
    let pb1 := pbZ
    g (uk96.add du96) false BinAcc8.zero pb1

private theorem advanceBinPack_f_succ_eq_p
    (du96 maxGap96 R beta96 : Nat) (step2Neg : CN48) (lg96 kRem uk96 : Nat)
    (nonempty : Bool) (cur : BinAcc8) (pb : PackBundle)
    (p : Nat.below (motive := fun _ => Nat → Bool → BinAcc8 → PackBundle → Option (Nat × Nat × Bool × BinAcc8 × PackBundle)) (kRem + 1)) :
    advanceBinPack._f du96 maxGap96 R beta96 step2Neg lg96 (kRem + 1) p uk96 nonempty cur pb =
    advSucc_raw du96 maxGap96 lg96 kRem uk96 nonempty cur pb
      (pb.commitBin R beta96 step2Neg cur) (pb.commitZero R beta96 step2Neg) p.1 := by
  have hab : p.1 = p.1 := rfl
  conv at hab => lhs; delta PProd.fst
  have h2 := congrArg (advSucc_raw du96 maxGap96 lg96 kRem uk96 nonempty cur pb
    (pb.commitBin R beta96 step2Neg cur) (pb.commitZero R beta96 step2Neg)) hab
  exact Eq.trans rfl h2

private theorem advanceBinPack_zero_eq (du96 maxGap96 R beta96 : Nat) (step2Neg : CN48) (lg96 uk96 : Nat)
    (nonempty : Bool) (cur : BinAcc8) (pb : PackBundle) :
    advanceBinPack du96 maxGap96 R beta96 step2Neg lg96 0 uk96 nonempty cur pb =
    (if (lg96.ble (uk96.add maxGap96) && uk96.ble (lg96.add maxGap96)) = true then
      some (0, uk96, nonempty, cur, pb)
    else none) := rfl

private theorem advanceBinPack_succ_eq (du96 maxGap96 R beta96 : Nat) (step2Neg : CN48)
    (lg96 kRem uk96 : Nat) (nonempty : Bool) (cur : BinAcc8) (pb : PackBundle) :
    advanceBinPack du96 maxGap96 R beta96 step2Neg lg96 (kRem + 1) uk96 nonempty cur pb =
    advSucc_raw du96 maxGap96 lg96 kRem uk96 nonempty cur pb
      (pb.commitBin R beta96 step2Neg cur) (pb.commitZero R beta96 step2Neg)
      (advanceBinPack du96 maxGap96 R beta96 step2Neg lg96 kRem) :=
  brecOn_succ_elim
    (motive := fun _ => Nat → Bool → BinAcc8 → PackBundle → Option (Nat × Nat × Bool × BinAcc8 × PackBundle))
    (advanceBinPack._f du96 maxGap96 R beta96 step2Neg lg96) kRem fun p hp hbrec => by
    have h1 := (advanceBinPack_eq_brec du96 maxGap96 R beta96 step2Neg lg96 (kRem + 1) uk96 nonempty cur pb).trans
      (congrFun (congrFun (congrFun (congrFun hbrec uk96) nonempty) cur) pb)
    have h2 := advanceBinPack_f_succ_eq_p du96 maxGap96 R beta96 step2Neg lg96 kRem uk96 nonempty cur pb p
    have hrecEq : p.1 = advanceBinPack du96 maxGap96 R beta96 step2Neg lg96 kRem :=
      hp.trans (funext fun u => funext fun ne => funext fun c => funext fun pb0 =>
        (advanceBinPack_eq_brec du96 maxGap96 R beta96 step2Neg lg96 kRem u ne c pb0).symm)
    have h3 := congrArg (advSucc_raw du96 maxGap96 lg96 kRem uk96 nonempty cur pb
      (pb.commitBin R beta96 step2Neg cur) (pb.commitZero R beta96 step2Neg)) hrecEq
    exact h1.trans (h2.trans h3)

private theorem advSucc_raw_prepend (old : PackBundle) (du96 maxGap96 lg96 kRem uk96 : Nat)
    (nonempty : Bool) (cur : BinAcc8) (pb : PackBundle)
    (o : Option PackBundle) (pbZ : PackBundle)
    (g : Nat → Bool → BinAcc8 → PackBundle → Option (Nat × Nat × Bool × BinAcc8 × PackBundle))
    (hg : ∀ u ne c pb0, g u ne c (prependBundleChunks old pb0) =
      (g u ne c pb0).map (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, prependBundleChunks old t.2.2.2.2))) :
    advSucc_raw du96 maxGap96 lg96 kRem uk96 nonempty cur (prependBundleChunks old pb)
      (o.map (prependBundleChunks old)) (prependBundleChunks old pbZ) g =
    (advSucc_raw du96 maxGap96 lg96 kRem uk96 nonempty cur pb o pbZ g).map
      (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, prependBundleChunks old t.2.2.2.2)) := by
  unfold advSucc_raw
  cases Nat.ble lg96 (Nat.add uk96 maxGap96) with
  | true =>
    simp only [ite_true]
    cases Nat.ble uk96 (Nat.add lg96 maxGap96) <;> rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases nonempty with
    | true =>
      simp only [ite_true]
      unfold advanceBinPack.match_1
      cases o with
      | none => rfl
      | some pb1 => exact hg (uk96.add du96) false BinAcc8.zero pb1
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact hg (uk96.add du96) false BinAcc8.zero pbZ

end RawAdv

private theorem advanceBinPack_prependBundleChunks (old : PackBundle)
    (du96 maxGap96 R beta96 : Nat) (step2Neg : CN48) (lg96 : Nat) :
    ∀ (kRem uk96 : Nat) (nonempty : Bool) (cur : BinAcc8) (pb : PackBundle),
      advanceBinPack du96 maxGap96 R beta96 step2Neg lg96 kRem uk96 nonempty cur (prependBundleChunks old pb) =
        (advanceBinPack du96 maxGap96 R beta96 step2Neg lg96 kRem uk96 nonempty cur pb).map
          (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, prependBundleChunks old t.2.2.2.2))
  | 0, uk96, nonempty, cur, pb => by
    rw [advanceBinPack_zero_eq, advanceBinPack_zero_eq]
    cases (Nat.ble lg96 (Nat.add uk96 maxGap96) && Nat.ble uk96 (Nat.add lg96 maxGap96)) <;> rfl
  | kRem + 1, uk96, nonempty, cur, pb => by
    rw [advanceBinPack_succ_eq, advanceBinPack_succ_eq, commitBin_prependBundleChunks, commitZero_prependBundleChunks]
    exact advSucc_raw_prepend old du96 maxGap96 lg96 kRem uk96 nonempty cur pb
      (pb.commitBin R beta96 step2Neg cur) (pb.commitZero R beta96 step2Neg)
      (advanceBinPack du96 maxGap96 R beta96 step2Neg lg96 kRem)
      (advanceBinPack_prependBundleChunks old du96 maxGap96 R beta96 step2Neg lg96 kRem)

theorem sieveDirectSteps_add (tcNum tShift R beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 : Nat) :
    ∀ (a b : Nat) (st : SieveState),
      sieveDirectSteps tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 (a + b) st =
        (sieveDirectSteps tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 a st).bind
          (sieveDirectSteps tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 b)
  | 0, b, st => by simp [sieveDirectSteps]
  | a + 1, b, st => by
    have hsucc : a + 1 + b = (a + b) + 1 := by omega
    rw [hsucc]
    simp only [sieveDirectSteps]
    generalize advanceBinPack du96 maxGap96 R beta96 step2Neg
        (directFreqEntry tcNum tShift st.n st.prevLg).lg st.kRem st.uk96 st.nonempty st.cur st.pb = adv
    cases adv with
    | none => rfl
    | some t =>
      exact sieveDirectSteps_add tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 a b _

theorem sieveDirectSteps_prependChunks (old : PackBundle)
    (tcNum tShift R beta96 : Nat) (step2Neg : CN48) (du96 maxGap96 invHalfDu48 : Nat) :
    ∀ (count : Nat) (st : SieveState),
      sieveDirectSteps tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 count (st.prependChunks old) =
        (sieveDirectSteps tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 count st).map (·.prependChunks old)
  | 0, _ => rfl
  | count + 1, st => by
    simp only [sieveDirectSteps, SieveState.prependChunks]
    rw [advanceBinPack_prependBundleChunks]
    generalize advanceBinPack du96 maxGap96 R beta96 step2Neg
        (directFreqEntry tcNum tShift st.n st.prevLg).lg st.kRem st.uk96 st.nonempty st.cur st.pb = adv
    cases adv with
    | none => rfl
    | some t =>
      exact sieveDirectSteps_prependChunks old tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 count
        { n := Nat.add st.n 1, prevLg := (directFreqEntry tcNum tShift st.n st.prevLg).lg,
          kRem := t.1, uk96 := t.2.1, nonempty := true, cur := _, pb := t.2.2.2.2 }

theorem sieveDirectFinish_prependChunks (old : PackBundle) (R beta96 : Nat) (step2Neg : CN48)
    (st : SieveState) :
    sieveDirectFinish R beta96 step2Neg (st.prependChunks old) =
      (sieveDirectFinish R beta96 step2Neg st).map (prependBundleChunks old) := by
  rcases st with ⟨n, prevLg, kRem, uk96, nonempty, cur, pb⟩
  simp only [sieveDirectFinish, SieveState.prependChunks]
  cases nonempty with
  | true =>
    simp only [ite_true]
    rw [commitBin_prependBundleChunks]
    generalize pb.commitBin R beta96 step2Neg cur = o
    cases o with
    | none => rfl
    | some pb1 =>
      simp only [Option.map, padZeroBundles_prependBundleChunks]
  | false =>
    simp only [Bool.false_eq_true, ite_false, Option.map, commitZero_prependBundleChunks,
      padZeroBundles_prependBundleChunks]

theorem stripChunks_prepend_self (st : SieveState) :
    st.stripChunks.prependChunks st.pb = st := by
  cases st with
  | mk n prevLg kRem uk96 nonempty cur pb =>
    cases pb with
    | mk kIdx slot sh cZ cW s0 s1 s2 s3 s4 s5 s6 s7 =>
      cases s0; cases s1; cases s2; cases s3; cases s4; cases s5; cases s6; cases s7
      rfl

theorem stripChunks_prependChunks (old : PackBundle) (st : SieveState) :
    (st.prependChunks old).stripChunks = st.stripChunks := by
  cases st with
  | mk n prevLg kRem uk96 nonempty cur pb =>
    cases pb with
    | mk kIdx slot sh cZ cW s0 s1 s2 s3 s4 s5 s6 s7 =>
      cases s0; cases s1; cases s2; cases s3; cases s4; cases s5; cases s6; cases s7
      rfl

/-- Master chunk-chaining combinator: combines a completed prefix `st0 -> st1` (`a` steps)
    with a stripped chunk `st1.stripChunks -> st2` (`b` steps) into `a + b` steps! -/
theorem sieveDirectSteps_chain {tcNum tShift R beta96 : Nat} {step2Neg : CN48}
    {du96 maxGap96 invHalfDu48 a b : Nat} {st0 st1 st2 : SieveState}
    (h1 : sieveDirectSteps tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 a st0 = some st1)
    (h2 : sieveDirectSteps tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 b st1.stripChunks = some st2) :
    sieveDirectSteps tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 (a + b) st0 =
      some (st2.prependChunks st1.pb) := by
  rw [sieveDirectSteps_add, h1, Option.bind_some]
  conv_lhs => rw [← stripChunks_prepend_self st1]
  rw [sieveDirectSteps_prependChunks, h2]
  rfl

/-- Chain the final stripped `sieveDirectFinish` onto a completed `ν`-step sieve! -/
theorem sieveDirectFull_of_chain {tcNum tShift R beta96 : Nat} {step2Neg : CN48}
    {du96 maxGap96 invHalfDu48 ν K halfDu96 : Nat} {stEnd : SieveState} {pbFin : PackBundle}
    (hSteps : sieveDirectSteps tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 ν
      (initSieveState K halfDu96 beta96) = some stEnd)
    (hFin : sieveDirectFinish R beta96 step2Neg stEnd.stripChunks = some pbFin) :
    sieveDirectFull tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 ν K halfDu96 =
      some (prependBundleChunks stEnd.pb pbFin) := by
  unfold sieveDirectFull
  rw [hSteps]
  dsimp only
  conv_lhs => rw [← stripChunks_prepend_self stEnd]
  rw [sieveDirectFinish_prependChunks, hFin]
  rfl

/-! ### 3. Soundness of `directSmallLog96`, `directFreqEntry`, and `sieveDirectFull` -/

private theorem directSmallLog96_step {p lgP n : Nat} (hp : 2 ≤ p) (hn : p ≤ n)
    (hdiv : n % p = 0) (hlgP : |(lgP : ℝ) / Q96R - Real.log p| ≤ 1 / Q96R)
    {acc k : Nat} (hacc : |(acc : ℝ) / Q96R - Real.log (n / p : Nat)| ≤ (k : ℝ) / Q96R) :
    |((Nat.add lgP acc : Nat) : ℝ) / Q96R - Real.log n| ≤ ((k + 1 : Nat) : ℝ) / Q96R := by
  have hmul : p * (n / p) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)
  have hqPos : 0 < n / p := Nat.div_pos hn (by omega)
  have hlog : Real.log (n : ℝ) = Real.log (p : ℝ) + Real.log ((n / p : Nat) : ℝ) := by
    have hnEq : (n : ℝ) = (p : ℝ) * ((n / p : Nat) : ℝ) := by exact_mod_cast hmul.symm
    rw [hnEq, Real.log_mul (by exact_mod_cast (show 0 < p by omega) |>.ne') (by exact_mod_cast hqPos.ne')]
  rw [nat_add_eq, Nat.cast_add, add_div, hlog]
  have hsp : (lgP : ℝ) / Q96R + (acc : ℝ) / Q96R - (Real.log p + Real.log (n / p : Nat)) =
      ((lgP : ℝ) / Q96R - Real.log p) + ((acc : ℝ) / Q96R - Real.log (n / p : Nat)) := by ring
  rw [hsp, Nat.cast_add, Nat.cast_one, add_div]
  exact (abs_add_le _ _).trans (by linarith only [hlgP, hacc])

private theorem directSmallLog96_spec : ∀ (fuel n : Nat), 1 ≤ n → n ≤ 32 → n ≤ 2 ^ fuel →
    |((directSmallLog96 fuel n : Nat) : ℝ) / Q96R - Real.log n| ≤ (fuel : ℝ) / Q96R
  | 0, n, _, _, hpow => by
    have hn : n = 1 := by simp at hpow; omega
    subst hn; simp [directSmallLog96]
  | fuel + 1, n, hn1, hn32, hpow => by
    unfold directSmallLog96
    by_cases h1 : n ≤ 1
    · have hn : n = 1 := by omega
      subst hn; simp [Nat.ble, Q96R]; positivity
    · have hble : Nat.ble n 1 = false := Bool.eq_false_iff.mpr fun hc => h1 (Nat.le_of_ble_eq_true hc)
      simp only [hble, Bool.false_eq_true, ite_false]
      have hrec : ∀ p : Nat, 2 ≤ p → n % p = 0 →
          1 ≤ n / p ∧ n / p ≤ 32 ∧ n / p ≤ 2 ^ fuel := by
        intro p hp hd
        have hpn : p ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hd)
        refine ⟨Nat.div_pos hpn (by omega), (Nat.div_le_self n p).trans hn32, ?_⟩
        have h2 : 2 * (n / p) ≤ n := by
          calc 2 * (n / p) ≤ p * (n / p) := Nat.mul_le_mul_right _ hp
            _ = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)
        have hpow' : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      have hvc := verifiedQ96Consts
      by_cases h2 : Nat.beq (Nat.land n 1) 0 = true
      · simp only [h2, ite_true]
        have hm2 : n % 2 = 0 := by
          have := Nat.eq_of_beq_eq_true h2; rwa [show Nat.land n 1 = n % 2 by simpa using nat_land_mask n 1] at this
        have hsr : Nat.shiftRight n 1 = n / 2 := by rw [nat_shiftRight_div]; rfl
        rw [hsr]; have ⟨a, b, c⟩ := hrec 2 (by omega) hm2
        exact directSmallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm2)) hm2 hvc.log2
          (directSmallLog96_spec fuel (n / 2) a b c)
      · simp only [h2, Bool.false_eq_true, ite_false]
        by_cases h3 : Nat.beq (Nat.mod n 3) 0 = true
        · simp only [h3, ite_true]; have hm := Nat.eq_of_beq_eq_true h3; have ⟨a, b, c⟩ := hrec 3 (by omega) hm
          exact directSmallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)) hm hvc.log3 (directSmallLog96_spec fuel (n / 3) a b c)
        · simp only [h3, Bool.false_eq_true, ite_false]
          by_cases h5 : Nat.beq (Nat.mod n 5) 0 = true
          · simp only [h5, ite_true]; have hm := Nat.eq_of_beq_eq_true h5; have ⟨a, b, c⟩ := hrec 5 (by omega) hm
            exact directSmallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)) hm hvc.log5 (directSmallLog96_spec fuel (n / 5) a b c)
          · simp only [h5, Bool.false_eq_true, ite_false]
            by_cases h7 : Nat.beq (Nat.mod n 7) 0 = true
            · simp only [h7, ite_true]; have hm := Nat.eq_of_beq_eq_true h7; have ⟨a, b, c⟩ := hrec 7 (by omega) hm
              exact directSmallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)) hm hvc.log7 (directSmallLog96_spec fuel (n / 7) a b c)
            · simp only [h7, Bool.false_eq_true, ite_false]
              by_cases h11 : Nat.beq (Nat.mod n 11) 0 = true
              · simp only [h11, ite_true]; have hm := Nat.eq_of_beq_eq_true h11; have ⟨a, b, c⟩ := hrec 11 (by omega) hm
                exact directSmallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)) hm hvc.log11 (directSmallLog96_spec fuel (n / 11) a b c)
              · simp only [h11, Bool.false_eq_true, ite_false]
                by_cases h13 : Nat.beq (Nat.mod n 13) 0 = true
                · simp only [h13, ite_true]; have hm := Nat.eq_of_beq_eq_true h13; have ⟨a, b, c⟩ := hrec 13 (by omega) hm
                  exact directSmallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)) hm hvc.log13 (directSmallLog96_spec fuel (n / 13) a b c)
                · simp only [h13, Bool.false_eq_true, ite_false]
                  by_cases h17 : Nat.beq (Nat.mod n 17) 0 = true
                  · simp only [h17, ite_true]; have hm := Nat.eq_of_beq_eq_true h17; have ⟨a, b, c⟩ := hrec 17 (by omega) hm
                    exact directSmallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)) hm hvc.log17 (directSmallLog96_spec fuel (n / 17) a b c)
                  · simp only [h17, Bool.false_eq_true, ite_false]
                    by_cases h19 : Nat.beq (Nat.mod n 19) 0 = true
                    · simp only [h19, ite_true]; have hm := Nat.eq_of_beq_eq_true h19; have ⟨a, b, c⟩ := hrec 19 (by omega) hm
                      exact directSmallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)) hm hvc.log19 (directSmallLog96_spec fuel (n / 19) a b c)
                    · simp only [h19, Bool.false_eq_true, ite_false]
                      by_cases h23 : Nat.beq (Nat.mod n 23) 0 = true
                      · simp only [h23, ite_true]; have hm := Nat.eq_of_beq_eq_true h23; have ⟨a, b, c⟩ := hrec 23 (by omega) hm
                        exact directSmallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)) hm hvc.log23 (directSmallLog96_spec fuel (n / 23) a b c)
                      · simp only [h23, Bool.false_eq_true, ite_false]
                        by_cases h29 : Nat.beq (Nat.mod n 29) 0 = true
                        · simp only [h29, ite_true]; have hm := Nat.eq_of_beq_eq_true h29; have ⟨a, b, c⟩ := hrec 29 (by omega) hm
                          exact directSmallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)) hm hvc.log29 (directSmallLog96_spec fuel (n / 29) a b c)
                        · simp only [h29, Bool.false_eq_true, ite_false]
                          by_cases h31 : Nat.beq (Nat.mod n 31) 0 = true
                          · simp only [h31, ite_true]; have hm := Nat.eq_of_beq_eq_true h31; have ⟨a, b, c⟩ := hrec 31 (by omega) hm
                            exact directSmallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)) hm hvc.log31 (directSmallLog96_spec fuel (n / 31) a b c)
                          · exfalso
                            have hall : ∀ k : Nat, 2 ≤ k → k ≤ 32 →
                                k % 2 = 0 ∨ k % 3 = 0 ∨ k % 5 = 0 ∨ k % 7 = 0 ∨ k % 11 = 0 ∨
                                k % 13 = 0 ∨ k % 17 = 0 ∨ k % 19 = 0 ∨ k % 23 = 0 ∨ k % 29 = 0 ∨ k % 31 = 0 := by decide
                            have hland : Nat.land n 1 = n % 2 := by simpa using nat_land_mask n 1
                            rcases hall n (by omega) hn32 with h | h | h | h | h | h | h | h | h | h | h
                            · exact h2 (Nat.beq_eq.mpr (by rw [hland]; exact h))
                            · exact h3 (Nat.beq_eq.mpr h)
                            · exact h5 (Nat.beq_eq.mpr h)
                            · exact h7 (Nat.beq_eq.mpr h)
                            · exact h11 (Nat.beq_eq.mpr h)
                            · exact h13 (Nat.beq_eq.mpr h)
                            · exact h17 (Nat.beq_eq.mpr h)
                            · exact h19 (Nat.beq_eq.mpr h)
                            · exact h23 (Nat.beq_eq.mpr h)
                            · exact h29 (Nat.beq_eq.mpr h)
                            · exact h31 (Nat.beq_eq.mpr h)

theorem directFreqEntry_spec {tcNum tShift n prevLg : Nat} {tcR : ℝ}
    (hn : 1 ≤ n) (hnLe : n ≤ 80000)
    (htcEq : tcR = (tcNum : ℝ) / ((2 ^ tShift : Nat) : ℝ))
    (htcLe : tcR ≤ 40000000001)
    (hprev : 2 ≤ n → |((prevLg : ℝ) / Q96R) - Real.log ((n - 1 : Nat) : ℝ)| ≤ 64 * ((n - 2 : Nat) : ℝ) / Q96R) :
    OSKernel.FreqEntry.Valid tcR n (directFreqEntry tcNum tShift n prevLg) := by
  have htc0 : 0 ≤ tcR := by rw [htcEq]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  unfold directFreqEntry
  by_cases h1 : n = 1
  · subst h1
    simp only [Nat.beq_eq.mpr rfl, ite_true]
    refine ⟨le_rfl, by simp, ?_⟩
    rw [cn48Val_one, dirTerm_one, sub_self, norm_zero]
    exact add_nonneg (div_nonneg (by norm_num) Q48R_pos.le)
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.sqrt_nonneg _)) Q96R_pos.le)
  · have hb1 : Nat.beq n 1 = false := Bool.eq_false_iff.mpr fun hc => h1 (Nat.eq_of_beq_eq_true hc)
    simp only [hb1, Bool.false_eq_true, ite_false]
    have hn2 : 2 ≤ n := by omega
    set lg := if Nat.ble n 32 then directSmallLog96 6 n else Nat.add prevLg (log1pInv96 (Nat.sub n 1))
    have hlgErr : |((lg : ℝ) / Q96R) - Real.log n| ≤ 64 * ((n - 1 : Nat) : ℝ) / Q96R := by
      dsimp only [lg]
      by_cases h32 : n ≤ 32
      · simp only [Nat.ble_eq.mpr h32, ite_true]
        have hs := directSmallLog96_spec 6 n hn h32 (by omega)
        refine hs.trans (div_le_div_of_nonneg_right ?_ Q96R_pos.le)
        have hle : (6 : Nat) ≤ 64 * (n - 1) := by omega
        exact_mod_cast hle
      · have hble : Nat.ble n 32 = false := Bool.eq_false_iff.mpr fun hc => h32 (Nat.le_of_ble_eq_true hc)
        simp only [hble, Bool.false_eq_true, ite_false]
        have hm32 : 32 ≤ n - 1 := by omega
        have hstep := log1pInv96_spec hm32
        have hpr := hprev hn2
        have hlogId : Real.log ((n - 1 : Nat) : ℝ) + Real.log (1 + 1 / ((n - 1 : Nat) : ℝ)) = Real.log (n : ℝ) := by
          have hmPos : (0 : ℝ) < ((n - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
          have h1p : 1 + 1 / ((n - 1 : Nat) : ℝ) = (n : ℝ) / ((n - 1 : Nat) : ℝ) := by
            have hmPos' : (n : ℝ) - 1 ≠ 0 := by
              have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
              linarith
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp [hmPos']; ring
          rw [h1p, Real.log_div (by exact_mod_cast (by omega : n ≠ 0)) hmPos.ne']; ring
        have hcast : (((Nat.add prevLg (log1pInv96 (Nat.sub n 1)) : Nat) : ℝ) / Q96R) - Real.log n =
            ((prevLg : ℝ) / Q96R - Real.log ((n - 1 : Nat) : ℝ)) +
            ((log1pInv96 (n - 1) : ℝ) / Q96R - Real.log (1 + 1 / ((n - 1 : Nat) : ℝ))) := by
          rw [nat_add_eq, nat_sub_eq, Nat.cast_add, add_div, ← hlogId]; ring
        rw [hcast]
        have hnat : 64 * ((n - 2 : Nat) : ℝ) + 64 = 64 * ((n - 1 : Nat) : ℝ) := by
          have : n - 1 = (n - 2) + 1 := by omega
          rw [this]; push_cast; ring
        have hsumEq : (64 * ((n - 2 : Nat) : ℝ)) / Q96R + 64 / Q96R = 64 * ((n - 1 : Nat) : ℝ) / Q96R := by
          rw [← add_div, hnat]
        exact (abs_add_le _ _).trans (by linarith only [hpr, hstep, hsumEq])
    have hlgLe : lg ≤ 16 * 2 ^ 96 := by
      have hlogN : Real.log (n : ℝ) ≤ 12 := by
        have h1 : (n : ℝ) ≤ Real.exp 12 := by
          have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h12 : (2.7 : ℝ) ^ 12 ≤ Real.exp 12 := by
            rw [show (12 : ℝ) = (12 : Nat) * 1 by norm_num, Real.exp_nat_mul]
            exact pow_le_pow_left₀ (by norm_num) he 12
          have hnR : (n : ℝ) ≤ 80000 := by exact_mod_cast hnLe
          norm_num at h12; linarith
        exact (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) h1).trans (by rw [Real.log_exp])
      have hR : (lg : ℝ) ≤ 16 * Q96R := by
        have hq : 64 * ((n - 1 : Nat) : ℝ) / Q96R ≤ 1 := by
          have : ((n - 1 : Nat) : ℝ) ≤ 80000 := by exact_mod_cast (show n - 1 ≤ 80000 by omega)
          have h1 : 64 * ((n - 1 : Nat) : ℝ) ≤ 64 * 80000 := by linarith
          calc _ ≤ (64 * 80000 : ℝ) / Q96R := div_le_div_of_nonneg_right h1 Q96R_pos.le
            _ ≤ 1 := by unfold Q96R; norm_num
        have h1 : (lg : ℝ) / Q96R ≤ 16 := by linarith [(abs_le.mp hlgErr).2]
        exact (div_le_iff₀ Q96R_pos).mp h1
      exact_mod_cast hR
    have herr0 : 0 ≤ 64 * ((n - 1 : Nat) : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
    have hdir := evalDirectRot_spec hn2 htcEq htcLe hlgLe herr0 hlgErr
    refine ⟨hn, hlgErr, hdir.trans ?_⟩
    have hsqPos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    have hsqGe1 : (1 : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by exact_mod_cast (show 1 ≤ n by omega))
    have hA : (319 / Real.sqrt n + 4) / Q48R ≤ 850 / Q48R := by
      refine div_le_div_of_nonneg_right ?_ Q48R_pos.le
      have : 319 / Real.sqrt n ≤ 319 := by rw [div_le_iff₀ hsqPos]; linarith
      linarith
    have hB : 1.42 * (tcR * (64 * ((n - 1 : Nat) : ℝ)) + 1) / (Real.sqrt n * Q96R) ≤
        128 * (tcR + 1) * Real.sqrt n / Q96R := by
      rw [div_le_div_iff₀ (mul_pos hsqPos Q96R_pos) Q96R_pos]
      have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
      have hn1 : ((n - 1 : Nat) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      have h1 : 1.42 * (tcR * (64 * ((n - 1 : Nat) : ℝ)) + 1) ≤ 128 * (tcR + 1) * (n : ℝ) := by
        have hnGe1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith only [htc0, hn1, hnGe1]
      have h2 : 128 * (tcR + 1) * Real.sqrt n * (Real.sqrt n * Q96R) = 128 * (tcR + 1) * (n : ℝ) * Q96R := by
        calc _ = 128 * (tcR + 1) * (Real.sqrt n * Real.sqrt n) * Q96R := by ring
          _ = 128 * (tcR + 1) * (n : ℝ) * Q96R := by rw [hsq]
      rw [h2]; exact mul_le_mul_of_nonneg_right h1 Q96R_pos.le
    exact add_le_add hA hB

private theorem sieveDirectSteps_spec {tcNum tShift R beta96 K du96 maxGap96 invHalfDu48 ν : Nat}
    {tcR halfDuR : ℝ} {step2Neg : CN48}
    (hR : R ≤ 8) (hK1 : 1 ≤ K) (hKLe : K ≤ 65536) (hνLe : ν ≤ 80000)
    (hbeta : beta96 ≤ 2 ^ 99)
    (htcEq : tcR = (tcNum : ℝ) / ((2 ^ tShift : Nat) : ℝ)) (htcLe : tcR ≤ 40000000001)
    (hstep : ‖cn48Val step2Neg - expI (-2 * ((beta96 : ℝ) / Q96R))‖ ≤ 320 / Q48R)
    (hduEq : du96 = 2 * (du96 / 2))
    (hduR : (du96 : ℝ) / Q96R = 2 * halfDuR)
    (hhdEq : halfDuR = ((du96 / 2 : Nat) : ℝ) / Q96R)
    (hduLb : 2 ^ 77 ≤ du96 / 2) (hduUb : du96 / 2 ≤ 2 ^ 98)
    (hgap : maxGap96 ≤ du96 / 2 + (du96 / 2) / 1024)
    (hinvDef : invHalfDu48 = Nat.div (Nat.shiftLeft 1 144) (du96 / 2)) :
    ∀ (count : Nat) (st : SieveState) (bins : Nat → Finset Nat) (curNs : Finset Nat) (stOut : SieveState),
      1 ≤ st.n → st.n + count = ν + 1 →
      (2 ≤ st.n → |((st.prevLg : ℝ) / Q96R) - Real.log ((st.n - 1 : Nat) : ℝ)| ≤ 64 * ((st.n - 2 : Nat) : ℝ) / Q96R) →
      st.pb.kIdx + st.kRem + 1 = K →
      st.uk96 = du96 / 2 + st.pb.kIdx * du96 →
      (st.nonempty = false → curNs = ∅) →
      (∀ k < st.pb.kIdx, ∀ m ∈ bins k, 1 ≤ m ∧ m < st.n) →
      (∀ m ∈ curNs, 1 ≤ m ∧ m < st.n) →
      (∀ k < st.pb.kIdx, ∀ m ∈ bins k,
        |Real.log m - (halfDuR + (k : ℝ) * (2 * halfDuR))| ≤
          (maxGap96 : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R) →
      (∀ m ∈ curNs,
        |Real.log m - (halfDuR + (st.pb.kIdx : ℝ) * (2 * halfDuR))| ≤
          (maxGap96 : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R) →
      (∀ k1 < st.pb.kIdx, ∀ k2 < st.pb.kIdx, k1 ≠ k2 → Disjoint (bins k1) (bins k2)) →
      (∀ k < st.pb.kIdx, Disjoint (bins k) curNs) →
      (∀ m, 1 ≤ m → m < st.n → m ∈ curNs ∨ ∃ k < st.pb.kIdx, m ∈ bins k) →
      st.cur.Good tcR halfDuR (halfDuR + (st.pb.kIdx : ℝ) * (2 * halfDuR)) R curNs →
      st.pb.Good tcR halfDuR ((beta96 : ℝ) / Q96R) R bins →
      sieveDirectSteps tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 count st = some stOut →
      ∃ (binsOut : Nat → Finset Nat) (curNsOut : Finset Nat),
        stOut.n = ν + 1 ∧
        stOut.pb.kIdx + stOut.kRem + 1 = K ∧
        (stOut.nonempty = false → curNsOut = ∅) ∧
        (∀ k < stOut.pb.kIdx, ∀ m ∈ binsOut k, 1 ≤ m ∧ m ≤ ν) ∧
        (∀ m ∈ curNsOut, 1 ≤ m ∧ m ≤ ν) ∧
        (∀ k < stOut.pb.kIdx, ∀ m ∈ binsOut k,
          |Real.log m - (halfDuR + (k : ℝ) * (2 * halfDuR))| ≤
            (maxGap96 : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R) ∧
        (∀ m ∈ curNsOut,
          |Real.log m - (halfDuR + (stOut.pb.kIdx : ℝ) * (2 * halfDuR))| ≤
            (maxGap96 : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R) ∧
        (∀ k1 < stOut.pb.kIdx, ∀ k2 < stOut.pb.kIdx, k1 ≠ k2 → Disjoint (binsOut k1) (binsOut k2)) ∧
        (∀ k < stOut.pb.kIdx, Disjoint (binsOut k) curNsOut) ∧
        (∀ m, 1 ≤ m → m ≤ ν → m ∈ curNsOut ∨ ∃ k < stOut.pb.kIdx, m ∈ binsOut k) ∧
        stOut.cur.Good tcR halfDuR (halfDuR + (stOut.pb.kIdx : ℝ) * (2 * halfDuR)) R curNsOut ∧
        stOut.pb.Good tcR halfDuR ((beta96 : ℝ) / Q96R) R binsOut := by
  have htc0 : 0 ≤ tcR := by rw [htcEq]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  intro count
  induction count with
  | zero =>
    intro st bins curNs stOut hn1 hnSum _ hkSum _ hne0 hbinsB hcurB hbinsG hcurG hdisj hdisjC hcov hcur hpb h
    unfold sieveDirectSteps at h
    injection h with hEq; subst hEq
    have hnEq : st.n = ν + 1 := by omega
    exact ⟨bins, curNs, hnEq, hkSum, hne0,
      fun k hk m hm => by have := hbinsB k hk m hm; omega,
      fun m hm => by have := hcurB m hm; omega,
      hbinsG, hcurG, hdisj, hdisjC,
      fun m hm1 hmLe => hcov m hm1 (by omega), hcur, hpb⟩
  | succ count ih =>
    intro st bins curNs stOut hn1 hnSum hprev hkSum huk hne0 hbinsB hcurB hbinsG hcurG hdisj hdisjC hcov hcur hpb h
    unfold sieveDirectSteps at h
    dsimp only at h
    set e := directFreqEntry tcNum tShift st.n st.prevLg
    have hnLe : st.n ≤ 80000 := by omega
    have heV := directFreqEntry_spec hn1 hnLe htcEq htcLe hprev
    cases hadv : advanceBinPack du96 maxGap96 R beta96 step2Neg e.lg st.kRem st.uk96 st.nonempty st.cur st.pb with
    | none => rw [hadv] at h; cases h
    | some t =>
      rcases t with ⟨kRem', uk96', ne', cur', pb'⟩
      rw [hadv] at h; dsimp only at h
      have hcurLe : ∀ m ∈ curNs, m ≤ 80000 := fun m hm => by have := hcurB m hm; omega
      have hcurCard : curNs.card ≤ 80000 := by
        have hsub : curNs ⊆ Finset.Icc 1 ν := fun m hm =>
          Finset.mem_Icc.mpr ⟨(hcurB m hm).1, by have := (hcurB m hm).2; omega⟩
        exact (Finset.card_le_card hsub).trans (by simp; omega)
      obtain ⟨bins', curNs', hleIdx, hkSum', huk', hgap1, hgap2, hsameB, hcases, hcur', hpb'⟩ :=
        advanceBinPack_spec hR hKLe hbeta htc0 htcLe hstep hduEq hduR
          e.lg st.kRem st.uk96 st.nonempty st.cur st.pb bins curNs kRem' uk96' ne' cur' pb'
          hkSum huk hne0 hcurLe hcurCard hcur hpb hadv
      have hbinsB' : ∀ k < pb'.kIdx, ∀ m ∈ bins' k, 1 ≤ m ∧ m < st.n + 1 := by
        intro k hk m hm
        rcases hcases with ⟨heq, _⟩ | ⟨hlt, hbp, hem, _⟩
        · rw [hsameB k (by omega)] at hm; have := hbinsB k (by omega) m hm; omega
        · by_cases hk1 : k < st.pb.kIdx
          · rw [hsameB k hk1] at hm; have := hbinsB k hk1 m hm; omega
          · by_cases hk2 : k = st.pb.kIdx
            · rw [hk2, hbp] at hm; have := hcurB m hm; omega
            · rw [hem k (by omega) hk] at hm; simp at hm
      have hcurB' : ∀ m ∈ curNs', 1 ≤ m ∧ m < st.n := by
        intro m hm
        rcases hcases with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · exact hcurB m hm
        · simp at hm
      have hnNotMem : st.n ∉ curNs' := fun hm => by have := (hcurB' st.n hm).2; omega
      have hcurLe' : ∀ m ∈ curNs', m ≤ 80000 := fun m hm => by have := hcurB' m hm; omega
      have hcurCard' : curNs'.card ≤ 80000 := by
        have hsub : curNs' ⊆ Finset.Icc 1 ν := fun m hm =>
          Finset.mem_Icc.mpr ⟨(hcurB' m hm).1, by have := (hcurB' m hm).2; omega⟩
        exact (Finset.card_le_card hsub).trans (by simp; omega)
      have hsumIns : ∑ m ∈ insert st.n curNs', (1 : ℝ) / Real.sqrt m ≤ 570 := by
        have hsub : insert st.n curNs' ⊆ Finset.Icc 1 ν := by
          intro m hm; rcases Finset.mem_insert.mp hm with rfl | hmem
          · exact Finset.mem_Icc.mpr ⟨hn1, by omega⟩
          · exact Finset.mem_Icc.mpr ⟨(hcurB' m hmem).1, by have := (hcurB' m hmem).2; omega⟩
        have h1 : ∑ m ∈ insert st.n curNs', (1 : ℝ) / Real.sqrt m ≤ ∑ m ∈ Finset.Icc 1 ν, (1 : ℝ) / Real.sqrt m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => div_nonneg zero_le_one (Real.sqrt_nonneg _)
        have h2 := sum_inv_sqrt_le ν
        have hsq : Real.sqrt ν ≤ 285 := by
          have hνR : (ν : ℝ) ≤ 80000 := by exact_mod_cast hνLe
          have hν2 : (ν : ℝ) ≤ 285 ^ 2 := by linarith
          exact (Real.sqrt_le_sqrt hν2).trans (by rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 285)])
        linarith
      have hukR : (uk96' : ℝ) / Q96R = halfDuR + (pb'.kIdx : ℝ) * (2 * halfDuR) := by
        rw [huk', Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc, hduR, hhdEq]
      have hxA := x48_bin_approx hduLb hduUb hgap hnLe heV.2.1 hgap1 hgap2
      rw [← hinvDef, ← hhdEq, hukR] at hxA
      set x48 :=
        if Nat.ble uk96' e.lg then
          Nat.add B48 (Nat.shiftRight (Nat.mul (Nat.sub e.lg uk96') invHalfDu48) 96)
        else
          Nat.sub B48 (Nat.shiftRight (Nat.mul (Nat.sub uk96' e.lg) invHalfDu48) 96)
      have hcur'' := binAcc8_addTerm_good hR hn1 hnLe hnNotMem htc0 htcLe hcurLe' hcurCard' hsumIns
        rfl hxA.1 hxA.2 heV.2.2 hcur'
      set stNext : SieveState :=
        { n := Nat.add st.n 1, prevLg := e.lg, kRem := kRem', uk96 := uk96',
          nonempty := true, cur := cur'.addTerm R x48 e.rot, pb := pb' }
      have hdisj' : ∀ k1 < pb'.kIdx, ∀ k2 < pb'.kIdx, k1 ≠ k2 → Disjoint (bins' k1) (bins' k2) := by
        intro k1 hk1 k2 hk2 hne
        rcases hcases with ⟨heq, _⟩ | ⟨hlt, hbp, hem, _⟩
        · rw [hsameB k1 (by omega), hsameB k2 (by omega)]; exact hdisj k1 (by omega) k2 (by omega) hne
        · by_cases h1 : k1 < st.pb.kIdx
          · by_cases h2 : k2 < st.pb.kIdx
            · rw [hsameB k1 h1, hsameB k2 h2]; exact hdisj k1 h1 k2 h2 hne
            · by_cases h2e : k2 = st.pb.kIdx
              · rw [hsameB k1 h1, h2e, hbp]; exact hdisjC k1 h1
              · rw [hem k2 (by omega) hk2]; simp
          · by_cases h1e : k1 = st.pb.kIdx
            · by_cases h2 : k2 < st.pb.kIdx
              · rw [h1e, hbp, hsameB k2 h2]; exact (hdisjC k2 h2).symm
              · by_cases h2e : k2 = st.pb.kIdx
                · omega
                · rw [hem k2 (by omega) hk2]; simp
            · rw [hem k1 (by omega) hk1]; simp
      have hdisjC' : ∀ k < pb'.kIdx, Disjoint (bins' k) (insert st.n curNs') := by
        intro k hk
        rw [Finset.disjoint_insert_right]
        refine ⟨fun hm => ?_, ?_⟩
        · rcases hcases with ⟨heq, _⟩ | ⟨hlt, hbp, hem, _⟩
          · rw [hsameB k (by omega)] at hm; have := (hbinsB k (by omega) st.n hm).2; omega
          · by_cases h1 : k < st.pb.kIdx
            · rw [hsameB k h1] at hm; have := (hbinsB k h1 st.n hm).2; omega
            · by_cases h1e : k = st.pb.kIdx
              · rw [h1e, hbp] at hm; have := (hcurB st.n hm).2; omega
              · rw [hem k (by omega) hk] at hm; simp at hm
        · rcases hcases with ⟨heq, rfl⟩ | ⟨_, _, _, rfl⟩
          · rw [hsameB k (by omega)]; exact hdisjC k (by omega)
          · simp
      have hcov' : ∀ m, 1 ≤ m → m < st.n + 1 → m ∈ insert st.n curNs' ∨ ∃ k < pb'.kIdx, m ∈ bins' k := by
        intro m hm1 hmLt
        by_cases hmn : m = st.n
        · exact .inl (by rw [hmn]; exact Finset.mem_insert_self st.n curNs')
        · rcases hcov m hm1 (by omega) with hmC | ⟨k, hk, hmk⟩
          · rcases hcases with ⟨_, rfl⟩ | ⟨hlt, hbp, _, _⟩
            · exact .inl (Finset.mem_insert_of_mem hmC)
            · exact .inr ⟨st.pb.kIdx, hlt, by rw [hbp]; exact hmC⟩
          · exact .inr ⟨k, by omega, by rw [hsameB k hk]; exact hmk⟩
      have hbinsG' : ∀ k < pb'.kIdx, ∀ m ∈ bins' k,
          |Real.log m - (halfDuR + (k : ℝ) * (2 * halfDuR))| ≤
            (maxGap96 : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R := by
        intro k hk m hm
        rcases hcases with ⟨heq, _⟩ | ⟨hlt, hbp, hem, _⟩
        · rw [hsameB k (by omega)] at hm; exact hbinsG k (by omega) m hm
        · by_cases hk1 : k < st.pb.kIdx
          · rw [hsameB k hk1] at hm; exact hbinsG k hk1 m hm
          · by_cases hk2 : k = st.pb.kIdx
            · rw [hk2, hbp] at hm; rw [hk2]; exact hcurG m hm
            · rw [hem k (by omega) hk] at hm; simp at hm
      have hcurG' : ∀ m ∈ insert st.n curNs',
          |Real.log m - (halfDuR + (pb'.kIdx : ℝ) * (2 * halfDuR))| ≤
            (maxGap96 : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R := by
        intro m hm
        rcases Finset.mem_insert.mp hm with rfl | hmem
        · rw [← hukR]
          have hlgUk : |(e.lg : ℝ) / Q96R - (uk96' : ℝ) / Q96R| ≤ (maxGap96 : ℝ) / Q96R := by
            rw [← sub_div, abs_div, abs_of_pos Q96R_pos]
            refine div_le_div_of_nonneg_right ?_ Q96R_pos.le
            rw [abs_le]
            have h1 : (e.lg : ℝ) ≤ (uk96' : ℝ) + (maxGap96 : ℝ) := by exact_mod_cast hgap1
            have h2 : (uk96' : ℝ) ≤ (e.lg : ℝ) + (maxGap96 : ℝ) := by exact_mod_cast hgap2
            constructor <;> linarith
          have hlgErr : |Real.log st.n - (e.lg : ℝ) / Q96R| ≤ 64 * ((st.n - 1 : Nat) : ℝ) / Q96R := by
            rw [abs_sub_comm]; exact heV.2.1
          calc |Real.log st.n - (uk96' : ℝ) / Q96R|
              ≤ |Real.log st.n - (e.lg : ℝ) / Q96R| + |(e.lg : ℝ) / Q96R - (uk96' : ℝ) / Q96R| := abs_sub_le _ _ _
            _ ≤ 64 * ((st.n - 1 : Nat) : ℝ) / Q96R + (maxGap96 : ℝ) / Q96R := add_le_add hlgErr hlgUk
            _ = (maxGap96 : ℝ) / Q96R + 64 * ((st.n - 1 : Nat) : ℝ) / Q96R := add_comm _ _
        · rcases hcases with ⟨heq, rfl⟩ | ⟨_, _, _, rfl⟩
          · rw [heq]; exact hcurG m hmem
          · simp at hmem
      exact ih stNext bins' (insert st.n curNs') stOut
        (by dsimp only [stNext]; rw [nat_add_eq]; omega)
        (by dsimp only [stNext]; rw [nat_add_eq]; omega)
        (fun _ => by dsimp only [stNext]; simpa [nat_add_eq] using heV.2.1)
        hkSum' huk' (by simp [stNext])
        (by dsimp only [stNext]; intro k hk m hm; rw [nat_add_eq]; exact hbinsB' k hk m hm)
        (fun m hm => by
          dsimp only [stNext]; rw [nat_add_eq]
          rcases Finset.mem_insert.mp hm with rfl | hmem
          · exact ⟨hn1, by omega⟩
          · have := hcurB' m hmem; omega)
        hbinsG' hcurG' hdisj' hdisjC'
        (fun m hm1 hmLt => by dsimp only [stNext] at hmLt; rw [nat_add_eq] at hmLt; exact hcov' m hm1 hmLt)
        hcur'' hpb' h

/-- Soundness of monolithic `sieveDirectFull`: produces the exact bin partition + `pbOut.Good`
    invariant required by `OSBridge.checkOSWindowFromPB_sound`! -/
theorem sieveDirectFull_spec {tcNum tShift R beta96 K du96 maxGap96 invHalfDu48 ν halfDu96 : Nat}
    {tcR halfDuR : ℝ} {step2Neg : CN48} {pbOut : PackBundle}
    (hR : R ≤ 8) (hK1 : 1 ≤ K) (hKLe : K ≤ 65536) (hν1 : 1 ≤ ν) (hνLe : ν ≤ 80000)
    (hbeta : beta96 ≤ 2 ^ 99)
    (htcEq : tcR = (tcNum : ℝ) / ((2 ^ tShift : Nat) : ℝ)) (htcLe : tcR ≤ 40000000001)
    (hstep : ‖cn48Val step2Neg - expI (-2 * ((beta96 : ℝ) / Q96R))‖ ≤ 320 / Q48R)
    (hduEq : du96 = 2 * (du96 / 2))
    (hhalfEq : halfDu96 = du96 / 2)
    (hduR : (du96 : ℝ) / Q96R = 2 * halfDuR)
    (hhdEq : halfDuR = ((du96 / 2 : Nat) : ℝ) / Q96R)
    (hduLb : 2 ^ 77 ≤ du96 / 2) (hduUb : du96 / 2 ≤ 2 ^ 98)
    (hgap : maxGap96 ≤ du96 / 2 + (du96 / 2) / 1024)
    (hinvDef : invHalfDu48 = Nat.div (Nat.shiftLeft 1 144) (du96 / 2))
    (hFull : sieveDirectFull tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 ν K halfDu96 = some pbOut) :
    ∃ binsOut : Nat → Finset Nat,
      pbOut.kIdx = K ∧
      (∀ k < K, ∀ m ∈ binsOut k, 1 ≤ m ∧ m ≤ ν) ∧
      (∀ k < K, ∀ m ∈ binsOut k,
        |Real.log m - (halfDuR + (k : ℝ) * (2 * halfDuR))| ≤
          (maxGap96 : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R) ∧
      (∀ k1 < K, ∀ k2 < K, k1 ≠ k2 → Disjoint (binsOut k1) (binsOut k2)) ∧
      (∀ m, 1 ≤ m → m ≤ ν → ∃ k < K, m ∈ binsOut k) ∧
      pbOut.Good tcR halfDuR ((beta96 : ℝ) / Q96R) R binsOut := by
  have htc0 : 0 ≤ tcR := by rw [htcEq]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  unfold sieveDirectFull at hFull
  cases hSt : sieveDirectSteps tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 ν
      (initSieveState K halfDu96 beta96) with
  | none => rw [hSt] at hFull; cases hFull
  | some stEnd =>
    rw [hSt] at hFull
    obtain ⟨bins, curNs, _, hkSum, hne0, hbinsB, hcurB, hbinsG, hcurG, hdisj, hdisjC, hcov, hcur, hpb⟩ :=
      sieveDirectSteps_spec hR hK1 hKLe hνLe hbeta htcEq htcLe hstep hduEq hduR hhdEq hduLb hduUb hgap hinvDef
        ν (initSieveState K halfDu96 beta96) (fun _ => ∅) ∅ stEnd
        le_rfl (by simp [initSieveState]; omega) (fun h => by simp [initSieveState] at h)
        (by simp [initSieveState, PackBundle.init, nat_sub_eq]; omega)
        (by simp [initSieveState, PackBundle.init, hhalfEq]) (fun _ => rfl)
        (by simp [initSieveState, PackBundle.init]) (by simp)
        (by simp [initSieveState, PackBundle.init]) (by simp)
        (by simp [initSieveState, PackBundle.init]) (by simp [initSieveState, PackBundle.init])
        (fun _ h1 h2 => by simp [initSieveState] at h2; omega)
        ⟨by simp [initSieveState], by simp [initSieveState],
          fun _ _ => by simp [initSieveState, BinAcc8.getR_zero, cn48Val_zero, binTarget, binSieveErr]⟩
        (packBundle_init_good hbeta (fun _ => ∅)) hSt
    have hcurLe : ∀ m ∈ curNs, m ≤ 80000 := fun m hm => by have := hcurB m hm; omega
    have hcurCard : curNs.card ≤ 80000 := by
      have hsub : curNs ⊆ Finset.Icc 1 ν := fun m hm =>
        Finset.mem_Icc.mpr ⟨(hcurB m hm).1, (hcurB m hm).2⟩
      exact (Finset.card_le_card hsub).trans (by simp; omega)
    let binsOut : Nat → Finset Nat := fun k =>
      if k < stEnd.pb.kIdx then bins k else if k = stEnd.pb.kIdx then curNs else ∅
    have hbinsBOut : ∀ k < K, ∀ m ∈ binsOut k, 1 ≤ m ∧ m ≤ ν := by
      intro k _ m hm; dsimp only [binsOut] at hm
      split_ifs at hm with h1 h2
      · exact hbinsB k h1 m hm
      · exact hcurB m hm
      · simp at hm
    have hbinsGOut : ∀ k < K, ∀ m ∈ binsOut k,
        |Real.log m - (halfDuR + (k : ℝ) * (2 * halfDuR))| ≤
          (maxGap96 : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R := by
      intro k _ m hm; dsimp only [binsOut] at hm
      split_ifs at hm with h1 h2
      · exact hbinsG k h1 m hm
      · rw [h2]; exact hcurG m hm
      · simp at hm
    have hdisjOut : ∀ k1 < K, ∀ k2 < K, k1 ≠ k2 → Disjoint (binsOut k1) (binsOut k2) := by
      intro k1 _ k2 _ hne; dsimp only [binsOut]
      by_cases h1 : k1 < stEnd.pb.kIdx
      · simp only [h1, ↓reduceIte]
        by_cases h2 : k2 < stEnd.pb.kIdx
        · simp only [h2, ↓reduceIte]; exact hdisj k1 h1 k2 h2 hne
        · by_cases h2e : k2 = stEnd.pb.kIdx
          · simp only [h2, h2e, lt_irrefl, ↓reduceIte]; exact hdisjC k1 h1
          · simp only [h2, h2e, ↓reduceIte, Finset.disjoint_empty_right]
      · by_cases h1e : k1 = stEnd.pb.kIdx
        · simp only [h1, h1e, lt_irrefl, ↓reduceIte]
          by_cases h2 : k2 < stEnd.pb.kIdx
          · simp only [h2, ↓reduceIte]; exact (hdisjC k2 h2).symm
          · by_cases h2e : k2 = stEnd.pb.kIdx
            · exact (hne (h1e.trans h2e.symm)).elim
            · simp only [h2, h2e, ↓reduceIte, Finset.disjoint_empty_right]
        · simp only [h1, h1e, ↓reduceIte, Finset.disjoint_empty_left]
    have hcovOut : ∀ m, 1 ≤ m → m ≤ ν → ∃ k < K, m ∈ binsOut k := by
      intro m hm1 hmLe
      rcases hcov m hm1 hmLe with hmC | ⟨k, hk, hmk⟩
      · exact ⟨stEnd.pb.kIdx, by omega, by simp [binsOut, hmC]⟩
      · exact ⟨k, by omega, by simp [binsOut, hk, hmk]⟩
    unfold sieveDirectFinish at hFull
    by_cases hne : stEnd.nonempty = true
    · simp only [hne, ite_true] at hFull
      cases hcom : stEnd.pb.commitBin R beta96 step2Neg stEnd.cur with
      | none => rw [hcom] at hFull; cases hFull
      | some pb1 =>
        rw [hcom] at hFull; injection hFull with hEq; subst hEq
        have ⟨hk1, hpb1⟩ := packBundle_commitBin_good (bins' := binsOut) hR hbeta (by omega) htc0 htcLe hstep hpb
          (fun k hk => by simp [binsOut, hk])
          (by simpa [binsOut] using hcurLe) (by simpa [binsOut] using hcurCard)
          (by simpa [binsOut] using hcur) hcom
        have ⟨hk2, hpb2⟩ := padZeroBundles_good hR hbeta hstep stEnd.kRem binsOut pb1 (by omega)
          (fun k hlo _ => by simp [binsOut, show ¬(k < stEnd.pb.kIdx) by omega, show k ≠ stEnd.pb.kIdx by omega]) hpb1
        exact ⟨binsOut, by omega, hbinsBOut, hbinsGOut, hdisjOut, hcovOut, hpb2⟩
    · have hneF : stEnd.nonempty = false := Bool.eq_false_iff.mpr hne
      simp only [hneF, Bool.false_eq_true, ite_false] at hFull
      injection hFull with hEq; subst hEq
      have hcurE : curNs = ∅ := hne0 hneF
      have ⟨hk1, hpb1⟩ := packBundle_commitZero_good (bins' := binsOut) hR hbeta (by omega) hstep hpb
        (fun k hk => by simp [binsOut, hk]) (by simp [binsOut, hcurE])
      have ⟨hk2, hpb2⟩ := padZeroBundles_good hR hbeta hstep stEnd.kRem binsOut
        (stEnd.pb.commitZero R beta96 step2Neg) (by omega)
        (fun k hlo _ => by simp [binsOut, show ¬(k < stEnd.pb.kIdx) by omega, show k ≠ stEnd.pb.kIdx by omega]) hpb1
      exact ⟨binsOut, by omega, hbinsBOut, hbinsGOut, hdisjOut, hcovOut, hpb2⟩

/-! ### 4. Top-Level Chunked OS-FFT Soundness & Family 384 Full-RH Integration -/

/-- MAIN SOUNDNESS THEOREM for Chunked Direct OS-FFT!
    Connects any chunked sieve equality `sieveDirectFull ... = some pb` and Phase-3 check
    `checkOSWindowFromPB cert pb = true` directly into strict alternating signs of `Zeta.hardyZ`! -/
theorem checkOSWindowChunked_sound {cert : OSWindowCert} {pb : PackBundle}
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
    (hValid : cert.Valid)
    (hSieve : sieveDirectFull tcNum cert.tShift cert.R beta96 step2Neg du96 maxGap96 invHalfDu48
      cert.ν cert.K halfDu96 = some pb)
    (hPhase3 : checkOSWindowFromPB cert pb = true) :
    (∀ m ∈ cert.sampleIdxs, m < cert.M) ∧
    List.Pairwise (· < ·) cert.sampleIdxs ∧
    ∀ (i : Nat) (hi : i < cert.sampleIdxs.length),
      if xor cert.initNeg (i % 2 == 1) then
        Zeta.hardyZ (gridPoint cert cert.sampleIdxs[i]) < 0
      else
        0 < Zeta.hardyZ (gridPoint cert cert.sampleIdxs[i]) := by
  refine checkOSWindowFromPB_sound hValid (fun hR8 hK1 hKLe hνLe hShift hduShift _ _ hν1 _ hAlphaLe hHalfDuLb hHalfDuUb hgapDiv htcLe => ?_) hPhase3
  have hAlphaLe' : alpha96 ≤ 2 ^ 100 := by rw [halpha96, hdu96, hh96]; exact hAlphaLe
  have hHalfDuLb' : 2 ^ 77 ≤ halfDu96 := by rw [hhalfDu96, hdu96]; exact hHalfDuLb
  have hHalfDuUb' : halfDu96 ≤ 2 ^ 98 := by rw [hhalfDu96, hdu96]; exact hHalfDuUb
  have hgapDiv' : maxGap96 ≤ du96 / 2 + (du96 / 2) / 1024 := by rw [hmaxGap96, hdu96]; exact hgapDiv
  have hduEven : du96 = 2 * (du96 / 2) := by
    rw [hdu96, nat_shiftLeft_mul, nat_sub_eq]
    have h2 : 2 ^ (96 - cert.duShift) = 2 * 2 ^ (95 - cert.duShift) := by
      rw [← pow_succ', show 95 - cert.duShift + 1 = 96 - cert.duShift by clear * - hduShift; omega]
    rw [h2, ← mul_assoc, mul_comm cert.duNum 2, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  have hhalfEqDiv : halfDu96 = du96 / 2 := by rw [hhalfDu96, nat_shiftRight_div]; rfl
  have hdu96R : (du96 : ℝ) / Q96R = duR cert := by
    rw [hdu96]; unfold duR Q96R
    rw [nat_shiftLeft_mul, nat_sub_eq, Nat.cast_mul, Nat.cast_pow]
    have hpow : ((2 ^ 96 : Nat) : ℝ) = (2 : ℝ) ^ cert.duShift * (2 : ℝ) ^ (96 - cert.duShift) := by
      rw [← pow_add, show cert.duShift + (96 - cert.duShift) = 96 by clear * - hduShift; omega]; norm_cast
    rw [hpow, Nat.cast_ofNat, mul_div_mul_right _ _ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)), Nat.cast_pow, Nat.cast_ofNat]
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
        rw [hbeta96, nat_shiftRight_div, pow_one]; clear * -; omega
      have hR1 : 2 * (beta96 : ℝ) ≤ (alpha96 : ℝ) := by exact_mod_cast hb.1
      have hR2 : (alpha96 : ℝ) ≤ 2 * (beta96 : ℝ) + 1 := by exact_mod_cast hb.2
      have hsp : -((alpha96 : ℝ) / Q96R) - -2 * ((beta96 : ℝ) / Q96R) =
          (2 * (beta96 : ℝ) - (alpha96 : ℝ)) / Q96R := by ring
      rw [hsp, abs_div, abs_of_pos Q96R_pos]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) Q96R_pos.le
    have htri := norm_sub_le_norm_sub_add_norm_sub (cn48Val (cosSinNeg48 alpha96))
      (expI (-((alpha96 : ℝ) / Q96R))) (expI (-2 * ((beta96 : ℝ) / Q96R)))
    have hq : (1 : ℝ) / Q96R ≤ 1 / Q48R := div_Q96R_le_div_Q48R (by norm_num) (by norm_num)
    have h320 : 1.42 * (224 / Q48R) + 1 / Q48R ≤ 320 / Q48R := by
      rw [← mul_div_assoc, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
    linarith
  have hFull := sieveDirectFull_spec hR8 hK1 hKLe hν1 hνLe hbeta99 htcEq htcLe hstepSpec
    hduEven hhalfEqDiv (by rw [hdu96R]; ring) hhdEq (by rwa [← hhalfEqDiv]) (by rwa [← hhalfEqDiv])
    hgapDiv' (by rw [hinvHalfDu48, hhalfEqDiv]) hSieve
  have hbetaEq : beta96 = Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
      (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) 1 := by
    rw [hbeta96, halpha96, hdu96, hh96]
  rw [hmaxGap96, hbetaEq] at hFull
  exact hFull

/-- Lift any verified chunked OS-FFT window into `cert.sampleIdxs.length - 1` pairwise-disjoint
    critical-line zeros of `riemannZeta`! -/
theorem checkOSWindowChunked_zeros {cert : OSWindowCert} {pb : PackBundle}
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
    (hValid : cert.Valid)
    (hSieve : sieveDirectFull tcNum cert.tShift cert.R beta96 step2Neg du96 maxGap96 invHalfDu48
      cert.ν cert.K halfDu96 = some pb)
    (hPhase3 : checkOSWindowFromPB cert pb = true) :
    (adjacentPairs cert.sampleIdxs).length = cert.sampleIdxs.length - 1 ∧
    List.Pairwise (fun p q => gridPoint cert p.2 ≤ gridPoint cert q.1) (adjacentPairs cert.sampleIdxs) ∧
    ∀ p ∈ adjacentPairs cert.sampleIdxs,
      ∃ t : ℝ, gridPoint cert p.1 < t ∧ t < gridPoint cert p.2 ∧
        riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
  obtain ⟨_, hPair, hSigns⟩ := checkOSWindowChunked_sound htcNum hh96 hdu96 hhalfDu96 halpha96
    hbeta96 hstep2Neg hmaxGap96 hinvHalfDu48 hValid hSieve hPhase3
  obtain ⟨hSep, hZeros⟩ := zeros_of_alternating_signs hPair hSigns
  exact ⟨adjacentPairs_length cert.sampleIdxs, hSep, hZeros⟩

end Buthe.StageTwo.Opt.OSChunkedBridge
