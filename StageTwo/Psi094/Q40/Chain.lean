import Psi094.Q40.Kernel
import Opt.OSFFTV4Bridge
import Opt.OSFFTKroneckerQ40

namespace Psi094.Q40
open Complex Finset Native Enclosure Zeta.RiemannSiegel
open Buthe.StageTwo Buthe.StageTwo.Opt Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.StageTwo.Opt.OSKroneckerQ40 (Q40R Q40R_pos Q80R)
set_option exponentiation.threshold 2048
set_option maxRecDepth 262144
set_option maxHeartbeats 0


open Buthe.StageTwo.Opt.OSChunked (directFreqEntry)
open Buthe.StageTwo.Opt.OSV4 (directFreqEntryV4)
open Buthe.StageTwo.Opt.OSV4Bridge (directFreqEntryV4_eq eq_of_bluesteinCoreBeq)
open Buthe.StageTwo.Opt.OSChunkedBridge (directFreqEntry_spec)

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

theorem eq_of_orderPackStateBeq {a b : OrderPackState40} (h : orderPackStateBeq a b = true) : a = b := by
  cases a; cases b
  simp only [orderPackStateBeq, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  simp only [Nat.eq_of_beq_eq_true h0, eq_of_listNatBeq h1, Nat.eq_of_beq_eq_true h2,
    Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4]

theorem eq_of_packBundleBeq {a b : PackBundle40} (h : packBundleBeq a b = true) : a = b := by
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

theorem checkSieveFinish_sound {R beta96 : Nat} {step2Neg : CN48} {stIn : SieveState} {pbOut : PackBundle40}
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
      if flush = true then some (⟨0, ch :: (chunksRev ++ old), sR, sI, l1⟩ : OrderPackState40)
      else some ⟨ch, chunksRev ++ old, sR, sI, l1⟩
    else none) =
    Option.map (prependOrderChunks old)
      (if cond = true then
        if flush = true then some (⟨0, ch :: chunksRev, sR, sI, l1⟩ : OrderPackState40)
        else some ⟨ch, chunksRev, sR, sI, l1⟩
      else none) := by
  cases cond <;> cases flush <;> rfl

private theorem pushBin_prependOrderChunks (old : List Nat) (st : OrderPackState40)
    (sh : Nat) (flush : Bool) (v pre : CN48) :
    (prependOrderChunks old st).pushBin sh flush v pre =
      (st.pushBin sh flush v pre).map (prependOrderChunks old) := by
  rcases st with ⟨curChunk, chunksRev, sumARe, sumAIm, l1A⟩
  exact pushBin_prependOrderChunks_aux old chunksRev _ flush _ _ _ _

private theorem pushZeroBin_prependOrderChunks (old : List Nat) (st : OrderPackState40)
    (sh : Nat) (flush : Bool) :
    (prependOrderChunks old st).pushZeroBin sh flush =
      prependOrderChunks old (st.pushZeroBin sh flush) := by
  rcases st with ⟨curChunk, chunksRev, sumARe, sumAIm, l1A⟩
  unfold OrderPackState40.pushZeroBin prependOrderChunks
  cases flush <;> simp only [ite_true, Bool.false_eq_true, ite_false, List.cons_append]

private theorem advanceChirp_prependBundleChunks (old pb : PackBundle40)
    (beta96 : Nat) (step2Neg : CN48) :
    (prependBundleChunks old pb).advanceChirp beta96 step2Neg =
      pb.advanceChirp beta96 step2Neg := by
  rcases pb with ⟨kIdx, slotInChunk, shInChunk, chirpZ, chirpW, st0, st1, st2, st3, st4, st5, st6, st7⟩
  rfl

private theorem commitZero_prependBundleChunks (old pb : PackBundle40)
    (R beta96 : Nat) (step2Neg : CN48) :
    (prependBundleChunks old pb).commitZero R beta96 step2Neg =
      prependBundleChunks old (pb.commitZero R beta96 step2Neg) := by
  unfold PackBundle40.commitZero
  rw [advanceChirp_prependBundleChunks]
  generalize pb.advanceChirp beta96 step2Neg = adv
  rcases adv with ⟨kN, slN, shN, zN, wN⟩
  dsimp only [prependBundleChunks]
  cases Nat.ble R 6 with
  | true => simp only [ite_true, pushZeroBin_prependOrderChunks]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases Nat.beq R 7 <;> simp only [ite_true, Bool.false_eq_true, ite_false, pushZeroBin_prependOrderChunks]

private theorem padZeroBundles_prependBundleChunks (old : PackBundle40)
    (R beta96 : Nat) (step2Neg : CN48) :
    ∀ (kRem : Nat) (pb : PackBundle40),
      padZeroBundles40 R beta96 step2Neg kRem (prependBundleChunks old pb) =
        prependBundleChunks old (padZeroBundles40 R beta96 step2Neg kRem pb)
  | 0, _ => rfl
  | kRem + 1, pb => by
    unfold padZeroBundles40
    rw [commitZero_prependBundleChunks, padZeroBundles_prependBundleChunks old R beta96 step2Neg kRem]

private def commitBinOf (R : Nat) (st6 st7 : OrderPackState40)
    (o0 o1 o2 o3 o4 o5 o6 o7 : Option OrderPackState40)
    (adv : Nat × Nat × Nat × CN48 × CN48) : Option PackBundle40 :=
  PackBundle40.commitBin.match_8 (fun _ _ _ _ _ _ => Option PackBundle40)
    o0 o1 o2 o3 o4 o5
    (fun s0 s1 s2 s3 s4 s5 =>
      PackBundle40.commitBin.match_6 (fun _ => Option PackBundle40) adv fun kN slN shN zN wN =>
        if Nat.ble R 6 then
          some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                 st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                 st6 := st6, st7 := st7 }
        else if Nat.beq R 7 then
          PackBundle40.commitBin.match_1 (fun _ => Option PackBundle40) o6
            (fun s6 => some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                              st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                              st6 := s6, st7 := st7 })
            (fun _ => none)
        else
          PackBundle40.commitBin.match_3 (fun _ _ => Option PackBundle40) o6 o7
            (fun s6 s7 => some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                                 st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                                 st6 := s6, st7 := s7 })
            (fun _ _ => none))
    (fun _ _ _ _ _ _ => none)

private theorem commitBin_eq_raw :
    @PackBundle40.commitBin =
    (fun pb R beta96 step2Neg b =>
      have flush := Nat.beq pb.slotInChunk 63
      have sh := pb.shInChunk
      have pre := pb.chirpZ
      PackBundle40.commitBin.match_8 (fun _ _ _ _ _ _ => Option PackBundle40)
        (pb.st0.pushBin sh flush ⟨b.r0, b.i0⟩ pre) (pb.st1.pushBin sh flush ⟨b.r1, b.i1⟩ pre)
        (pb.st2.pushBin sh flush ⟨b.r2, b.i2⟩ pre) (pb.st3.pushBin sh flush ⟨b.r3, b.i3⟩ pre)
        (pb.st4.pushBin sh flush ⟨b.r4, b.i4⟩ pre) (pb.st5.pushBin sh flush ⟨b.r5, b.i5⟩ pre)
        (fun s0 s1 s2 s3 s4 s5 =>
          PackBundle40.commitBin.match_6 (fun _ => Option PackBundle40)
            (pb.advanceChirp beta96 step2Neg) fun kN slN shN zN wN =>
            if Nat.ble R 6 then
              some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                     st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                     st6 := pb.st6, st7 := pb.st7 }
            else if Nat.beq R 7 then
              PackBundle40.commitBin.match_1 (fun _ => Option PackBundle40)
                (pb.st6.pushBin sh flush ⟨b.r6, b.i6⟩ pre)
                (fun s6 => some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                                  st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                                  st6 := s6, st7 := pb.st7 })
                (fun _ => none)
            else
              PackBundle40.commitBin.match_3 (fun _ _ => Option PackBundle40)
                (pb.st6.pushBin sh flush ⟨b.r6, b.i6⟩ pre) (pb.st7.pushBin sh flush ⟨b.r7, b.i7⟩ pre)
                (fun s6 s7 => some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                                     st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                                     st6 := s6, st7 := s7 })
                (fun _ _ => none))
        (fun _ _ _ _ _ _ => none)) := rfl

private theorem commitBinOf_eq (R : Nat) (st6 st7 : OrderPackState40)
    (o0 o1 o2 o3 o4 o5 o6 o7 : Option OrderPackState40)
    (adv : Nat × Nat × Nat × CN48 × CN48) :
    PackBundle40.commitBin.match_8 (fun _ _ _ _ _ _ => Option PackBundle40)
      o0 o1 o2 o3 o4 o5
      (fun s0 s1 s2 s3 s4 s5 =>
        PackBundle40.commitBin.match_6 (fun _ => Option PackBundle40) adv fun kN slN shN zN wN =>
          if Nat.ble R 6 then
            some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                   st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                   st6 := st6, st7 := st7 }
          else if Nat.beq R 7 then
            PackBundle40.commitBin.match_1 (fun _ => Option PackBundle40) o6
              (fun s6 => some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                                st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                                st6 := s6, st7 := st7 })
              (fun _ => none)
          else
            PackBundle40.commitBin.match_3 (fun _ _ => Option PackBundle40) o6 o7
              (fun s6 s7 => some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                                   st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                                   st6 := s6, st7 := s7 })
              (fun _ _ => none))
      (fun _ _ _ _ _ _ => none) =
    commitBinOf R st6 st7 o0 o1 o2 o3 o4 o5 o6 o7 adv := rfl

private theorem commitBin_eq_of (pb : PackBundle40) (R beta96 : Nat) (step2Neg : CN48) (b : BinAcc8) :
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
  have h1 : @PackBundle40.commitBin =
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

private theorem commitBinOf_prepend (old : PackBundle40) (R : Nat) (st6 st7 : OrderPackState40)
    (o0 o1 o2 o3 o4 o5 o6 o7 : Option OrderPackState40)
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
  unfold PackBundle40.commitBin.match_8 PackBundle40.commitBin._sparseCasesOn_3
  cases o0 with | none => rfl | some s0 =>
  cases o1 with | none => rfl | some s1 =>
  cases o2 with | none => rfl | some s2 =>
  cases o3 with | none => rfl | some s3 =>
  cases o4 with | none => rfl | some s4 =>
  cases o5 with | none => rfl | some s5 =>
  dsimp only [PackBundle40.commitBin.match_6]
  cases Nat.ble R 6 with
  | true => simp only [ite_true]; rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases Nat.beq R 7 with
    | true =>
      simp only [ite_true]
      unfold PackBundle40.commitBin.match_1
      cases o6 <;> rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      unfold PackBundle40.commitBin.match_3 PackBundle40.commitBin._sparseCasesOn_3
      cases o6 with | none => rfl | some s6 =>
      cases o7 <;> rfl

private theorem commitBin_prependBundleChunks (old pb : PackBundle40)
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
    (nonempty : Bool) (cur : BinAcc8) (pb : PackBundle40) :
    advanceBinPack40 du96 maxGap96 R beta96 step2Neg lg96 k uk96 nonempty cur pb =
      Nat.brecOn (motive := fun _ => Nat → Bool → BinAcc8 → PackBundle40 → Option (Nat × Nat × Bool × BinAcc8 × PackBundle40))
        k (advanceBinPack40._f du96 maxGap96 R beta96 step2Neg lg96) uk96 nonempty cur pb := by
  set_option smartUnfolding false in rfl

section RawAdv
set_option cleanup.letToHave false

private def advSucc_raw (du96 maxGap96 : Nat) (lg96 kRem uk96 : Nat)
    (nonempty : Bool) (cur : BinAcc8) (pb : PackBundle40)
    (o : Option PackBundle40) (pbZ : PackBundle40)
    (g : Nat → Bool → BinAcc8 → PackBundle40 → Option (Nat × Nat × Bool × BinAcc8 × PackBundle40)) :
    Option (Nat × Nat × Bool × BinAcc8 × PackBundle40) :=
  if lg96.ble (uk96.add maxGap96) = true then
    if uk96.ble (lg96.add maxGap96) = true then some (kRem.add 1, uk96, nonempty, cur, pb)
    else none
  else if nonempty = true then
    advanceBinPack40.match_1
      (fun _ => Option (Nat × Nat × Bool × BinAcc8 × PackBundle40))
      o (fun _ => none) fun pb1 =>
      g (uk96.add du96) false BinAcc8.zero pb1
  else
    let pb1 := pbZ
    g (uk96.add du96) false BinAcc8.zero pb1

private theorem advanceBinPack_f_succ_eq_p
    (du96 maxGap96 R beta96 : Nat) (step2Neg : CN48) (lg96 kRem uk96 : Nat)
    (nonempty : Bool) (cur : BinAcc8) (pb : PackBundle40)
    (p : Nat.below (motive := fun _ => Nat → Bool → BinAcc8 → PackBundle40 → Option (Nat × Nat × Bool × BinAcc8 × PackBundle40)) (kRem + 1)) :
    advanceBinPack40._f du96 maxGap96 R beta96 step2Neg lg96 (kRem + 1) p uk96 nonempty cur pb =
    advSucc_raw du96 maxGap96 lg96 kRem uk96 nonempty cur pb
      (pb.commitBin R beta96 step2Neg cur) (pb.commitZero R beta96 step2Neg) p.1 := by
  have hab : p.1 = p.1 := rfl
  conv at hab => lhs; delta PProd.fst
  have h2 := congrArg (advSucc_raw du96 maxGap96 lg96 kRem uk96 nonempty cur pb
    (pb.commitBin R beta96 step2Neg cur) (pb.commitZero R beta96 step2Neg)) hab
  exact Eq.trans rfl h2

private theorem advanceBinPack_zero_eq (du96 maxGap96 R beta96 : Nat) (step2Neg : CN48) (lg96 uk96 : Nat)
    (nonempty : Bool) (cur : BinAcc8) (pb : PackBundle40) :
    advanceBinPack40 du96 maxGap96 R beta96 step2Neg lg96 0 uk96 nonempty cur pb =
    (if (lg96.ble (uk96.add maxGap96) && uk96.ble (lg96.add maxGap96)) = true then
      some (0, uk96, nonempty, cur, pb)
    else none) := rfl

private theorem advanceBinPack_succ_eq (du96 maxGap96 R beta96 : Nat) (step2Neg : CN48)
    (lg96 kRem uk96 : Nat) (nonempty : Bool) (cur : BinAcc8) (pb : PackBundle40) :
    advanceBinPack40 du96 maxGap96 R beta96 step2Neg lg96 (kRem + 1) uk96 nonempty cur pb =
    advSucc_raw du96 maxGap96 lg96 kRem uk96 nonempty cur pb
      (pb.commitBin R beta96 step2Neg cur) (pb.commitZero R beta96 step2Neg)
      (advanceBinPack40 du96 maxGap96 R beta96 step2Neg lg96 kRem) :=
  brecOn_succ_elim
    (motive := fun _ => Nat → Bool → BinAcc8 → PackBundle40 → Option (Nat × Nat × Bool × BinAcc8 × PackBundle40))
    (advanceBinPack40._f du96 maxGap96 R beta96 step2Neg lg96) kRem fun p hp hbrec => by
    have h1 := (advanceBinPack_eq_brec du96 maxGap96 R beta96 step2Neg lg96 (kRem + 1) uk96 nonempty cur pb).trans
      (congrFun (congrFun (congrFun (congrFun hbrec uk96) nonempty) cur) pb)
    have h2 := advanceBinPack_f_succ_eq_p du96 maxGap96 R beta96 step2Neg lg96 kRem uk96 nonempty cur pb p
    have hrecEq : p.1 = advanceBinPack40 du96 maxGap96 R beta96 step2Neg lg96 kRem :=
      hp.trans (funext fun u => funext fun ne => funext fun c => funext fun pb0 =>
        (advanceBinPack_eq_brec du96 maxGap96 R beta96 step2Neg lg96 kRem u ne c pb0).symm)
    have h3 := congrArg (advSucc_raw du96 maxGap96 lg96 kRem uk96 nonempty cur pb
      (pb.commitBin R beta96 step2Neg cur) (pb.commitZero R beta96 step2Neg)) hrecEq
    exact h1.trans (h2.trans h3)

private theorem advSucc_raw_prepend (old : PackBundle40) (du96 maxGap96 lg96 kRem uk96 : Nat)
    (nonempty : Bool) (cur : BinAcc8) (pb : PackBundle40)
    (o : Option PackBundle40) (pbZ : PackBundle40)
    (g : Nat → Bool → BinAcc8 → PackBundle40 → Option (Nat × Nat × Bool × BinAcc8 × PackBundle40))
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
      unfold advanceBinPack40.match_1
      cases o with
      | none => rfl
      | some pb1 => exact hg (uk96.add du96) false BinAcc8.zero pb1
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact hg (uk96.add du96) false BinAcc8.zero pbZ

end RawAdv

private theorem advanceBinPack_prependBundleChunks (old : PackBundle40)
    (du96 maxGap96 R beta96 : Nat) (step2Neg : CN48) (lg96 : Nat) :
    ∀ (kRem uk96 : Nat) (nonempty : Bool) (cur : BinAcc8) (pb : PackBundle40),
      advanceBinPack40 du96 maxGap96 R beta96 step2Neg lg96 kRem uk96 nonempty cur (prependBundleChunks old pb) =
        (advanceBinPack40 du96 maxGap96 R beta96 step2Neg lg96 kRem uk96 nonempty cur pb).map
          (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, prependBundleChunks old t.2.2.2.2))
  | 0, uk96, nonempty, cur, pb => by
    rw [advanceBinPack_zero_eq, advanceBinPack_zero_eq]
    cases (Nat.ble lg96 (Nat.add uk96 maxGap96) && Nat.ble uk96 (Nat.add lg96 maxGap96)) <;> rfl
  | kRem + 1, uk96, nonempty, cur, pb => by
    rw [advanceBinPack_succ_eq, advanceBinPack_succ_eq, commitBin_prependBundleChunks, commitZero_prependBundleChunks]
    exact advSucc_raw_prepend old du96 maxGap96 lg96 kRem uk96 nonempty cur pb
      (pb.commitBin R beta96 step2Neg cur) (pb.commitZero R beta96 step2Neg)
      (advanceBinPack40 du96 maxGap96 R beta96 step2Neg lg96 kRem)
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
    generalize advanceBinPack40 du96 maxGap96 R beta96 step2Neg
        (directFreqEntry tcNum tShift st.n st.prevLg).lg st.kRem st.uk96 st.nonempty st.cur st.pb = adv
    cases adv with
    | none => rfl
    | some t =>
      exact sieveDirectSteps_add tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 a b _

theorem sieveDirectSteps_prependChunks (old : PackBundle40)
    (tcNum tShift R beta96 : Nat) (step2Neg : CN48) (du96 maxGap96 invHalfDu48 : Nat) :
    ∀ (count : Nat) (st : SieveState),
      sieveDirectSteps tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 count (st.prependChunks old) =
        (sieveDirectSteps tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 count st).map (·.prependChunks old)
  | 0, _ => rfl
  | count + 1, st => by
    simp only [sieveDirectSteps, SieveState.prependChunks]
    rw [advanceBinPack_prependBundleChunks]
    generalize advanceBinPack40 du96 maxGap96 R beta96 step2Neg
        (directFreqEntry tcNum tShift st.n st.prevLg).lg st.kRem st.uk96 st.nonempty st.cur st.pb = adv
    cases adv with
    | none => rfl
    | some t =>
      exact sieveDirectSteps_prependChunks old tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 count
        { n := Nat.add st.n 1, prevLg := (directFreqEntry tcNum tShift st.n st.prevLg).lg,
          kRem := t.1, uk96 := t.2.1, nonempty := true, cur := _, pb := t.2.2.2.2 }

theorem sieveDirectFinish_prependChunks (old : PackBundle40) (R beta96 : Nat) (step2Neg : CN48)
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

theorem stripChunks_prependChunks (old : PackBundle40) (st : SieveState) :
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
    {du96 maxGap96 invHalfDu48 ν K halfDu96 : Nat} {stEnd : SieveState} {pbFin : PackBundle40}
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
      cases hadv : advanceBinPack40 du96 maxGap96 R beta96 step2Neg e.lg st.kRem st.uk96 st.nonempty st.cur st.pb with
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

theorem checkBluesteinCore_sound {alpha96 K M cIdx : Nat} {coreOut : BluesteinCore}
    (h : checkBluesteinCore alpha96 K M cIdx coreOut = true) :
    buildBluesteinCore40 alpha96 K M cIdx = some coreOut := by
  unfold checkBluesteinCore at h
  cases hc : buildBluesteinCore40 alpha96 K M cIdx with
  | none => rw [hc] at h; cases h
  | some core => rw [hc] at h; exact congrArg some (eq_of_bluesteinCoreBeq h)

#print axioms checkSieveChunkV4_sound
#print axioms checkBluesteinCore_sound

end Psi094.Q40
