import Opt.OSFFTV4Kernel

/-! Direct chirps and 324-bit Kronecker slots, executable in pure Init.
    The frequency sieve and Q48 arithmetic are shared with Opt.OSFFTV4Kernel.
    This file specializes the packing part of Opt.OSFFTKernel. -/
namespace Psi094.Q40
open Buthe.StageTwo.Opt.OSKernel
open Buthe.StageTwo.Opt.OSChunked (directFreqEntry)
open Buthe.StageTwo.Opt.OSV4 (directFreqEntryV4)

abbrev Q40 : Nat := 1099511627776
abbrev KRON40_SUB : Nat := 108
abbrev KRON40_SLOT : Nat := 324
abbrev KRON40_BA : Nat := 70368744177664
abbrev KRON40_BA2 : Nat := 140737488355328
abbrev KRON40_BC : Nat := 2199023255552
abbrev KRON40_BC2 : Nat := 4398046511104
abbrev KRON40_LO_A : Nat := (4503599627370496) - KRON40_BA
abbrev KRON40_HI_A : Nat := (4503599627370496) + KRON40_BA
abbrev KRON40_LO_C : Nat := (4503599627370496) - KRON40_BC
abbrev KRON40_HI_C : Nat := (4503599627370496) + KRON40_BC
abbrev KRON40_MASK108 : Nat := (324518553658426726783156020576256) - 1
abbrev KRON40_MASK324 : Nat := (34175792574734561318320347298712833833643272357706444319152665725155515612490248800367393390985216) - 1
abbrev B48_Q80 : Nat := B48 <<< 32
@[inline] def quantC40 (x : Nat) : Nat :=
  let q := Nat.shiftRight x 8
  if Nat.blt q KRON40_LO_C then 0
  else if Nat.blt KRON40_HI_C q then KRON40_BC2
  else Nat.sub q KRON40_LO_C

/-- Decode one `324`-bit Q40 Kronecker convolution slot (`Q80`) back into biased `CN48`. -/
@[inline] def decodeSlotQ40 (kBaBc2 sumARe sumAIm wRe wIm raw324 : Nat) : CN48 :=
  let s0 := Nat.land raw324 KRON40_MASK108
  let s1 := Nat.land (Nat.shiftRight raw324 KRON40_SUB) KRON40_MASK108
  let s2 := Nat.shiftRight raw324 (2 * KRON40_SUB)
  let rePos := Nat.add (Nat.add B48_Q80 s0)
    (Nat.add (Nat.mul sumAIm KRON40_BC) (Nat.mul KRON40_BA wIm))
  let reNeg := Nat.add s2 (Nat.add (Nat.mul sumARe KRON40_BC) (Nat.mul KRON40_BA wRe))
  let imPos := Nat.add (Nat.add B48_Q80 s1) kBaBc2
  let imNeg := Nat.add (Nat.mul (Nat.add sumARe sumAIm) KRON40_BC)
    (Nat.mul KRON40_BA (Nat.add wRe wIm))
  ⟨Nat.shiftRight (Nat.sub rePos reNeg) 32, Nat.shiftRight (Nat.sub imPos imNeg) 32⟩

def chirpCoord (beta96 offset j : Nat) : CN48 :=
  let d := if Nat.ble offset j then Nat.sub j offset else Nat.sub offset j
  let z := cosSinPos48 (Nat.mul beta96 (Nat.mul d d))
  ⟨quantC40 z.re, quantC40 z.im⟩

def chirpSlot (beta96 offset j : Nat) : Nat :=
  let z := chirpCoord beta96 offset j
  Nat.add z.re (Nat.shiftLeft z.im KRON40_SUB)

def buildBluesteinCore40 (alpha96 K M cIdx : Nat) : Option BluesteinCore :=
  if Nat.ble 1 K && Nat.ble K 65536 && Nat.ble 1 M && Nat.ble M 65536 &&
       Nat.blt cIdx M && Nat.ble alpha96 (Nat.shiftLeft 1 100) then
    let beta96 := Nat.shiftRight alpha96 1
    let step2Neg := cosSinNeg48 alpha96
    let L := K + M - 1
    let offset := cIdx + K - 1
    let slots := (List.range L).map (chirpSlot beta96 offset)
    let pConv := packBottomUpAux 17 KRON40_SLOT slots
    let onesK := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul K KRON40_SLOT)) 1) KRON40_MASK324
    some ⟨K, M, cIdx, beta96, step2Neg, pConv, Nat.mul onesK pConv⟩
  else none

structure OrderPackState40 where
  curChunk : Nat
  chunksRev : List Nat
  sumARe : Nat
  sumAIm : Nat
  l1A : Nat

def OrderPackState40.empty : OrderPackState40 := ⟨0, [], 0, 0, 0⟩

/-- Pre-shifted zero bin slot `B_A + (B_A <<< 108)` for instant empty-bin packing! -/
abbrev ZERO_A_SLOT40 : Nat := Nat.add KRON40_BA (Nat.shiftLeft KRON40_BA KRON40_SUB)

@[inline] def OrderPackState40.pushBin (st : OrderPackState40) (sh : Nat) (flush : Bool)
    (v : CN48) (pre : CN48) : Option OrderPackState40 :=
  let z := CN48.mul v pre
  let rr := Nat.shiftRight z.re 8
  let ii := Nat.shiftRight z.im 8
  if Nat.ble KRON40_LO_A rr && Nat.ble rr KRON40_HI_A &&
     Nat.ble KRON40_LO_A ii && Nat.ble ii KRON40_HI_A then
    let ar := Nat.sub rr KRON40_LO_A
    let ai := Nat.sub ii KRON40_LO_A
    let absR := if Nat.ble KRON40_BA ar then Nat.sub ar KRON40_BA else Nat.sub KRON40_BA ar
    let absI := if Nat.ble KRON40_BA ai then Nat.sub ai KRON40_BA else Nat.sub KRON40_BA ai
    let slot := Nat.add ar (Nat.shiftLeft ai KRON40_SUB)
    let ch := Nat.add st.curChunk (Nat.shiftLeft slot sh)
    let sR := Nat.add st.sumARe ar
    let sI := Nat.add st.sumAIm ai
    let l1 := Nat.add st.l1A (Nat.add absR absI)
    if flush then some ⟨0, ch :: st.chunksRev, sR, sI, l1⟩
    else some ⟨ch, st.chunksRev, sR, sI, l1⟩
  else none

@[inline] def OrderPackState40.pushZeroBin (st : OrderPackState40) (sh : Nat) (flush : Bool) :
    OrderPackState40 :=
  let ch := Nat.add st.curChunk (Nat.shiftLeft ZERO_A_SLOT40 sh)
  let sR := Nat.add st.sumARe KRON40_BA
  let sI := Nat.add st.sumAIm KRON40_BA
  if flush then ⟨0, ch :: st.chunksRev, sR, sI, st.l1A⟩
  else ⟨ch, st.chunksRev, sR, sI, st.l1A⟩

/-- Packed state across ALL `R` orders + on-the-fly `preChirp` state! -/
structure PackBundle40 where
  kIdx : Nat
  slotInChunk : Nat
  shInChunk : Nat
  chirpZ : CN48
  chirpW : CN48
  st0 : OrderPackState40
  st1 : OrderPackState40
  st2 : OrderPackState40
  st3 : OrderPackState40
  st4 : OrderPackState40
  st5 : OrderPackState40
  st6 : OrderPackState40
  st7 : OrderPackState40

def PackBundle40.init (beta96 : Nat) : PackBundle40 :=
  { kIdx := 0, slotInChunk := 0, shInChunk := 0,
    chirpZ := CN48.one, chirpW := cosSinNeg48 beta96,
    st0 := .empty, st1 := .empty, st2 := .empty, st3 := .empty,
    st4 := .empty, st5 := .empty, st6 := .empty, st7 := .empty }

@[inline] def PackBundle40.advanceChirp (pb : PackBundle40) (beta96 : Nat) (_step2Neg : CN48) :
    Nat × Nat × Nat × CN48 × CN48 :=
  let kNext := Nat.add pb.kIdx 1
  let slotNext := Nat.add pb.slotInChunk 1
  let zRef := cosSinNeg48 (Nat.mul beta96 (Nat.mul kNext kNext))
  let wRef := cosSinNeg48 (Nat.mul beta96 (Nat.add (Nat.mul 2 kNext) 1))
  if Nat.beq slotNext 64 then (kNext, 0, 0, zRef, wRef)
  else (kNext, slotNext, Nat.add pb.shInChunk KRON40_SLOT, zRef, wRef)

/-- Commit a non-empty bin `b` across all `R` orders (multiplying by `pb.chirpZ` on the fly!). -/
def PackBundle40.commitBin (pb : PackBundle40) (R beta96 : Nat) (step2Neg : CN48)
    (b : BinAcc8) : Option PackBundle40 :=
  let flush := Nat.beq pb.slotInChunk 63
  let sh := pb.shInChunk
  let pre := pb.chirpZ
  match pb.st0.pushBin sh flush ⟨b.r0, b.i0⟩ pre,
        pb.st1.pushBin sh flush ⟨b.r1, b.i1⟩ pre,
        pb.st2.pushBin sh flush ⟨b.r2, b.i2⟩ pre,
        pb.st3.pushBin sh flush ⟨b.r3, b.i3⟩ pre,
        pb.st4.pushBin sh flush ⟨b.r4, b.i4⟩ pre,
        pb.st5.pushBin sh flush ⟨b.r5, b.i5⟩ pre with
  | some s0, some s1, some s2, some s3, some s4, some s5 =>
    match pb.advanceChirp beta96 step2Neg with
    | (kN, slN, shN, zN, wN) =>
      if Nat.ble R 6 then
        some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
               st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
               st6 := pb.st6, st7 := pb.st7 }
      else if Nat.beq R 7 then
        match pb.st6.pushBin sh flush ⟨b.r6, b.i6⟩ pre with
        | some s6 =>
          some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                 st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                 st6 := s6, st7 := pb.st7 }
        | none => none
      else
        match pb.st6.pushBin sh flush ⟨b.r6, b.i6⟩ pre,
              pb.st7.pushBin sh flush ⟨b.r7, b.i7⟩ pre with
        | some s6, some s7 =>
          some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                 st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                 st6 := s6, st7 := s7 }
        | _, _ => none
  | _, _, _, _, _, _ => none

/-- Commit an empty bin (`0 * preChirp = 0` -> ZERO complex multiplies!). -/
def PackBundle40.commitZero (pb : PackBundle40) (R beta96 : Nat) (step2Neg : CN48) : PackBundle40 :=
  let flush := Nat.beq pb.slotInChunk 63
  let sh := pb.shInChunk
  match pb.advanceChirp beta96 step2Neg with
  | (kN, slN, shN, zN, wN) =>
    if Nat.ble R 6 then
      { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
        st0 := pb.st0.pushZeroBin sh flush, st1 := pb.st1.pushZeroBin sh flush,
        st2 := pb.st2.pushZeroBin sh flush, st3 := pb.st3.pushZeroBin sh flush,
        st4 := pb.st4.pushZeroBin sh flush, st5 := pb.st5.pushZeroBin sh flush,
        st6 := pb.st6, st7 := pb.st7 }
    else if Nat.beq R 7 then
      { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
        st0 := pb.st0.pushZeroBin sh flush, st1 := pb.st1.pushZeroBin sh flush,
        st2 := pb.st2.pushZeroBin sh flush, st3 := pb.st3.pushZeroBin sh flush,
        st4 := pb.st4.pushZeroBin sh flush, st5 := pb.st5.pushZeroBin sh flush,
        st6 := pb.st6.pushZeroBin sh flush, st7 := pb.st7 }
    else
      { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
        st0 := pb.st0.pushZeroBin sh flush, st1 := pb.st1.pushZeroBin sh flush,
        st2 := pb.st2.pushZeroBin sh flush, st3 := pb.st3.pushZeroBin sh flush,
        st4 := pb.st4.pushZeroBin sh flush, st5 := pb.st5.pushZeroBin sh flush,
        st6 := pb.st6.pushZeroBin sh flush, st7 := pb.st7.pushZeroBin sh flush }

def padZeroBundles40 (R beta96 : Nat) (step2Neg : CN48) : Nat → PackBundle40 → PackBundle40
  | 0, pb => pb
  | rem + 1, pb => padZeroBundles40 R beta96 step2Neg rem (pb.commitZero R beta96 step2Neg)

/-- Advance bins until `|lg - uk| ≤ maxGap`, committing finished bins directly to `PackBundle40`! -/
def advanceBinPack40 (du96 maxGap96 R beta96 : Nat) (step2Neg : CN48) (lg96 : Nat) :
    Nat → Nat → Bool → BinAcc8 → PackBundle40 → Option (Nat × Nat × Bool × BinAcc8 × PackBundle40)
  | 0, uk96, nonempty, cur, pb =>
    if Nat.ble lg96 (Nat.add uk96 maxGap96) && Nat.ble uk96 (Nat.add lg96 maxGap96) then
      some (0, uk96, nonempty, cur, pb)
    else none
  | kRem + 1, uk96, nonempty, cur, pb =>
    if Nat.ble lg96 (Nat.add uk96 maxGap96) then
      if Nat.ble uk96 (Nat.add lg96 maxGap96) then
        some (Nat.add kRem 1, uk96, nonempty, cur, pb)
      else none
    else if nonempty then
      match pb.commitBin R beta96 step2Neg cur with
      | none => none
      | some pb' =>
        advanceBinPack40 du96 maxGap96 R beta96 step2Neg lg96 kRem (Nat.add uk96 du96) false BinAcc8.zero pb'
    else
      let pb' := pb.commitZero R beta96 step2Neg
      advanceBinPack40 du96 maxGap96 R beta96 step2Neg lg96 kRem (Nat.add uk96 du96) false BinAcc8.zero pb'
/-- Finalize one `OrderPackState40` into `(pkA, sumARe, sumAIm, l1A)` via `packBottomUpAux` on `≤ 256` chunks! -/
def OrderPackState40.finish (st : OrderPackState40) (hasPartial : Bool) :
    Nat × Nat × Nat × Nat :=
  let chunks := if hasPartial then (st.curChunk :: st.chunksRev).reverse else st.chunksRev.reverse
  let pk := packBottomUpAux 16 (Nat.mul 64 KRON40_SLOT) chunks
  (pk, st.sumARe, st.sumAIm, st.l1A)

/-- One order's completed 1-mul Kronecker convolution product + unbias constants! -/
structure ConvOrderProd40 where
  bigProd : Nat   -- `Nat.mul pkA core.pConv`
  sumARe : Nat
  sumAIm : Nat
  l1A : Nat
  convErr48 : Nat

def finalizeOrder40 (K pConv : Nat) (hasPartial : Bool) (st : OrderPackState40) : ConvOrderProd40 :=
  match st.finish hasPartial with
  | (pkA, sR, sI, l1) =>
    let big := Nat.mul pkA pConv
    -- Unconditional `Q40` (`2^{-40}`) + direct chirp error bound in `Q48`:
    let err48 := Nat.add (Nat.add (Nat.mul 4 (Nat.shiftRight l1 32)) (Nat.mul (Nat.mul 2 K) (Nat.shiftLeft 1 8))) 1024
    ⟨big, sR, sI, l1, err48⟩
/-- Fused extract + decode + Taylor-combine across all `R` orders DIRECTLY from leaf chunks
    (ZERO intermediate `List CN48`, ZERO `zipWithSums`, ZERO `chunks'` threading!)! -/
def extractCombineOrders40 (shBits kBaBc2 wRe wIm : Nat) (zNeg : Bool) (zMag48 : Nat) :
    Nat → Bool → Nat → Nat → Nat → List Nat → List (Nat × Nat) → CN48
  | _, _, _, accRe, accIm, [], _ => ⟨accRe, accIm⟩
  | _, _, _, accRe, accIm, _, [] => ⟨accRe, accIm⟩
  | r, sNeg, sMag, accRe, accIm, ch :: chs, (sR, sI) :: ss =>
    let raw := Nat.land (Nat.shiftRight ch shBits) KRON40_MASK324
    let c := decodeSlotQ40 kBaBc2 sR sI wRe wIm raw
    let sB := if sNeg then Nat.sub B48 sMag else Nat.add B48 sMag
    let dRe :=
      match Nat.land r 3 with
      | 0 => n48Mul sB c.re
      | 1 => n48Mul sB c.im
      | 2 => n48Neg (n48Mul sB c.re)
      | _ => n48Neg (n48Mul sB c.im)
    let dIm :=
      match Nat.land r 3 with
      | 0 => n48Mul sB c.im
      | 1 => n48Neg (n48Mul sB c.re)
      | 2 => n48Neg (n48Mul sB c.im)
      | _ => n48Mul sB c.re
    let sMagNext := Nat.div (Nat.shiftRight (Nat.mul sMag zMag48) 48) (Nat.add r 1)
    let sNegNext := sNeg != zNeg
    extractCombineOrders40 shBits kBaBc2 wRe wIm zNeg zMag48
      (Nat.add r 1) sNegNext sMagNext (n48Add accRe dRe) (n48Add accIm dIm) chs ss

def collectConvOrders40 (R K pConv : Nat) (hasPartial : Bool) (pb : PackBundle40) :
    List ConvOrderProd40 :=
  let all := [pb.st0, pb.st1, pb.st2, pb.st3, pb.st4, pb.st5, pb.st6, pb.st7].take R
  all.map (finalizeOrder40 K pConv hasPartial)

def maxL1Aux40 : List ConvOrderProd40 → Nat → Nat
  | [], acc => acc
  | o :: rest, acc => maxL1Aux40 rest (if Nat.ble acc o.l1A then o.l1A else acc)

def maxConvErrAux40 : List ConvOrderProd40 → Nat → Nat
  | [], acc => acc
  | o :: rest, acc => maxConvErrAux40 rest (if Nat.ble acc o.convErr48 then o.convErr48 else acc)

def extractBigs40 : List ConvOrderProd40 → List Nat
  | [] => []
  | o :: rest => o.bigProd :: extractBigs40 rest

def extractSums40 : List ConvOrderProd40 → List (Nat × Nat)
  | [] => []
  | o :: rest => (o.sumARe, o.sumAIm) :: extractSums40 rest
structure SieveState where
  n : Nat
  prevLg : Nat
  kRem : Nat
  uk96 : Nat
  nonempty : Bool
  cur : BinAcc8
  pb : PackBundle40

@[inline] def stripOrderChunks (st : OrderPackState40) : OrderPackState40 :=
  ⟨st.curChunk, [], st.sumARe, st.sumAIm, st.l1A⟩

@[inline] def prependOrderChunks (old : List Nat) (st : OrderPackState40) : OrderPackState40 :=
  ⟨st.curChunk, st.chunksRev ++ old, st.sumARe, st.sumAIm, st.l1A⟩

def stripBundleChunks (pb : PackBundle40) : PackBundle40 :=
  { pb with
    st0 := stripOrderChunks pb.st0, st1 := stripOrderChunks pb.st1,
    st2 := stripOrderChunks pb.st2, st3 := stripOrderChunks pb.st3,
    st4 := stripOrderChunks pb.st4, st5 := stripOrderChunks pb.st5,
    st6 := stripOrderChunks pb.st6, st7 := stripOrderChunks pb.st7 }

def prependBundleChunks (old pb : PackBundle40) : PackBundle40 :=
  { pb with
    st0 := prependOrderChunks old.st0.chunksRev pb.st0,
    st1 := prependOrderChunks old.st1.chunksRev pb.st1,
    st2 := prependOrderChunks old.st2.chunksRev pb.st2,
    st3 := prependOrderChunks old.st3.chunksRev pb.st3,
    st4 := prependOrderChunks old.st4.chunksRev pb.st4,
    st5 := prependOrderChunks old.st5.chunksRev pb.st5,
    st6 := prependOrderChunks old.st6.chunksRev pb.st6,
    st7 := prependOrderChunks old.st7.chunksRev pb.st7 }

@[inline] def SieveState.stripChunks (st : SieveState) : SieveState :=
  { st with pb := stripBundleChunks st.pb }

@[inline] def SieveState.prependChunks (old : PackBundle40) (st : SieveState) : SieveState :=
  { st with pb := prependBundleChunks old st.pb }

/-- Initial state before term `n = 1` for certificate `cert` and `beta96 = halfAlpha96`. -/
def initSieveState (K halfDu96 beta96 : Nat) : SieveState :=
  { n := 1, prevLg := 0, kRem := Nat.sub K 1, uk96 := halfDu96,
    nonempty := false, cur := BinAcc8.zero, pb := PackBundle40.init beta96 }

/-- Run `count` terms of direct sieve + centered binning + on-the-fly `preChirp` + 64-slot packing. -/
def sieveDirectSteps (tcNum tShift R beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 : Nat) : Nat → SieveState → Option SieveState
  | 0, st => some st
  | count + 1, st =>
    let e := directFreqEntry tcNum tShift st.n st.prevLg
    match advanceBinPack40 du96 maxGap96 R beta96 step2Neg e.lg st.kRem st.uk96 st.nonempty st.cur st.pb with
    | none => none
    | some (kRem', uk96', _, cur', pb') =>
      let x48 :=
        if Nat.ble uk96' e.lg then
          Nat.add B48 (Nat.shiftRight (Nat.mul (Nat.sub e.lg uk96') invHalfDu48) 96)
        else
          Nat.sub B48 (Nat.shiftRight (Nat.mul (Nat.sub uk96' e.lg) invHalfDu48) 96)
      let cur'' := cur'.addTerm R x48 e.rot
      sieveDirectSteps tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 count
        { n := Nat.add st.n 1, prevLg := e.lg, kRem := kRem', uk96 := uk96',
          nonempty := true, cur := cur'', pb := pb' }

/-- Commit final bin and pad remaining zero bins after term `ν`. -/
def sieveDirectFinish (R beta96 : Nat) (step2Neg : CN48) (st : SieveState) : Option PackBundle40 :=
  let pb1? := if st.nonempty then st.pb.commitBin R beta96 step2Neg st.cur
              else some (st.pb.commitZero R beta96 step2Neg)
  match pb1? with
  | none => none
  | some pb1 => some (padZeroBundles40 R beta96 step2Neg st.kRem pb1)

/-- Monolithic mathematical definition of the full direct sieve (`n = 1..ν` + finalize).
    Proved equal to the chunked execution via `sieveDirectSteps_add` + `sieveDirectSteps_prependChunks`! -/
def sieveDirectFull (tcNum tShift R beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 ν K halfDu96 : Nat) : Option PackBundle40 :=
  match sieveDirectSteps tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 ν
          (initSieveState K halfDu96 beta96) with
  | none => none
  | some st => sieveDirectFinish R beta96 step2Neg st

/-! ### 3. Fast Pure-`Nat` Boolean Equality Checkers (Zero `Decidable` Proof-Term Overhead) -/

def listNatBeq : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && listNatBeq xs ys
  | _, _ => false

@[inline] def cn48Beq (a b : CN48) : Bool :=
  Nat.beq a.re b.re && Nat.beq a.im b.im

def binAcc8Beq (a b : BinAcc8) : Bool :=
  Nat.beq a.r0 b.r0 && Nat.beq a.i0 b.i0 &&
  Nat.beq a.r1 b.r1 && Nat.beq a.i1 b.i1 &&
  Nat.beq a.r2 b.r2 && Nat.beq a.i2 b.i2 &&
  Nat.beq a.r3 b.r3 && Nat.beq a.i3 b.i3 &&
  Nat.beq a.r4 b.r4 && Nat.beq a.i4 b.i4 &&
  Nat.beq a.r5 b.r5 && Nat.beq a.i5 b.i5 &&
  Nat.beq a.r6 b.r6 && Nat.beq a.i6 b.i6 &&
  Nat.beq a.r7 b.r7 && Nat.beq a.i7 b.i7

def orderPackStateBeq (a b : OrderPackState40) : Bool :=
  Nat.beq a.curChunk b.curChunk &&
  listNatBeq a.chunksRev b.chunksRev &&
  Nat.beq a.sumARe b.sumARe &&
  Nat.beq a.sumAIm b.sumAIm &&
  Nat.beq a.l1A b.l1A

def packBundleBeq (a b : PackBundle40) : Bool :=
  Nat.beq a.kIdx b.kIdx &&
  Nat.beq a.slotInChunk b.slotInChunk &&
  Nat.beq a.shInChunk b.shInChunk &&
  cn48Beq a.chirpZ b.chirpZ &&
  cn48Beq a.chirpW b.chirpW &&
  orderPackStateBeq a.st0 b.st0 &&
  orderPackStateBeq a.st1 b.st1 &&
  orderPackStateBeq a.st2 b.st2 &&
  orderPackStateBeq a.st3 b.st3 &&
  orderPackStateBeq a.st4 b.st4 &&
  orderPackStateBeq a.st5 b.st5 &&
  orderPackStateBeq a.st6 b.st6 &&
  orderPackStateBeq a.st7 b.st7

def sieveStateBeq (a b : SieveState) : Bool :=
  Nat.beq a.n b.n &&
  Nat.beq a.prevLg b.prevLg &&
  Nat.beq a.kRem b.kRem &&
  Nat.beq a.uk96 b.uk96 &&
  (a.nonempty == b.nonempty) &&
  binAcc8Beq a.cur b.cur &&
  packBundleBeq a.pb b.pb

def checkSieveChunk (tcNum tShift R beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 count : Nat) (stIn stOut : SieveState) : Bool :=
  match sieveDirectSteps tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 count stIn with
  | none => false
  | some st => sieveStateBeq st stOut

def checkSieveFinish (R beta96 : Nat) (step2Neg : CN48) (stIn : SieveState) (pbOut : PackBundle40) : Bool :=
  match sieveDirectFinish R beta96 step2Neg stIn with
  | none => false
  | some pb => packBundleBeq pb pbOut
/-- Fast chunked sieve stepping `count` terms while threading `prevSqrt` (`2×–3×` faster, `-1.1 GiB` RAM). -/
def sieveDirectStepsV4 (tcNum tShift R beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 : Nat) : Nat → SieveState → Nat → Option (SieveState × Nat)
  | 0, st, prevS => some (st, prevS)
  | count + 1, st, prevS =>
    match directFreqEntryV4 tcNum tShift st.n st.prevLg prevS with
    | none => none
    | some (e, sNew) =>
      match advanceBinPack40 du96 maxGap96 R beta96 step2Neg e.lg st.kRem st.uk96 st.nonempty st.cur st.pb with
      | none => none
      | some (kRem1, uk96_1, _, cur1, pb1) =>
        let x48 :=
          if Nat.ble uk96_1 e.lg then
            Nat.add B48 (Nat.shiftRight (Nat.mul (Nat.sub e.lg uk96_1) invHalfDu48) 96)
          else
            Nat.sub B48 (Nat.shiftRight (Nat.mul (Nat.sub uk96_1 e.lg) invHalfDu48) 96)
        let cur2 := cur1.addTerm R x48 e.rot
        let st1 : SieveState :=
          { n := Nat.add st.n 1, prevLg := e.lg, kRem := kRem1, uk96 := uk96_1,
            nonempty := true, cur := cur2, pb := pb1 }
        sieveDirectStepsV4 tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 count st1 sNew

/-- Pure-`Init` `v4` sieve chunk checker (seed `prevSqrt` is an untrusted hint verified by `fastSqrtNext`). -/
def checkSieveChunkV4 (tcNum tShift R beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 count prevSqrtHint : Nat) (stIn stOut : SieveState) : Bool :=
  match sieveDirectStepsV4 tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 count stIn prevSqrtHint with
  | none => false
  | some (st, _) => sieveStateBeq st stOut

def checkBluesteinCore (alpha96 K M cIdx : Nat) (coreOut : BluesteinCore) : Bool :=
  match buildBluesteinCore40 alpha96 K M cIdx with
  | none => false
  | some core => Buthe.StageTwo.Opt.OSV4.bluesteinCoreBeq core coreOut

end Psi094.Q40
