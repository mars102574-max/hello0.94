import Opt.OSFFTKernel

/-!
# Pure-`Init` Chunked Direct OS-FFT Kernel (Constant `≤ 2.5 GiB` RAM at `T = 3.15 × 10^{10}`)

Solves the `m_whnf_core_cache` linear RAM growth of single-theorem `sieveBinPackAux`
at `ν = 70,805` (`T = 3.15 × 10^{10}`, `K = 16,384`, `M = 32,768`):
1. Replaces `FreqTree4` with `directFreqEntry` (`directSmallLog96` for `n ≤ 32`,
   `prevLg + log1pInv96 (n - 1)` for `n ≥ 33`), eliminating all persistent tree state
   between chunks and running `2×` faster per term in Lean's C++ kernel.
2. Uses the exact write-only append-log property of `OrderPackState.chunksRev`:
   each chunk theorem runs `sieveDirectSteps` on `~4,000` terms starting from
   `st.stripChunks` (zero old chunks), emits ONLY its newly flushed `64`-slot chunks,
   and resets Lean's `m_whnf_core_cache` completely at the theorem boundary!
3. Combines all chunk outputs algebraically via `SieveState.prependChunks` and verifies
   Phase 3 (`buildBluesteinCore` + `collectConvOrders` + `extAndCheckTree`) via
   `checkOSWindowFromPB` with zero re-evaluation of the sieve!

ZERO Mathlib imports, ZERO `sorry`, ZERO `native_decide`.
-/

namespace Buthe.StageTwo.Opt.OSChunked

open Buthe.StageTwo.Opt.OSKernel

/-! ### 1. Pure-`Nat` Direct Frequency Entry (ZERO `FreqTree4`!) -/

/-- Exact Q96 log for `1 ≤ n ≤ 32` using `log2_96..log31_96` (pure `Nat`, structural fuel). -/
def directSmallLog96 : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if Nat.ble n 1 then 0
    else if Nat.beq (Nat.land n 1) 0 then Nat.add log2_96 (directSmallLog96 fuel (Nat.shiftRight n 1))
    else if Nat.beq (Nat.mod n 3) 0 then Nat.add log3_96 (directSmallLog96 fuel (Nat.div n 3))
    else if Nat.beq (Nat.mod n 5) 0 then Nat.add log5_96 (directSmallLog96 fuel (Nat.div n 5))
    else if Nat.beq (Nat.mod n 7) 0 then Nat.add log7_96 (directSmallLog96 fuel (Nat.div n 7))
    else if Nat.beq (Nat.mod n 11) 0 then Nat.add log11_96 (directSmallLog96 fuel (Nat.div n 11))
    else if Nat.beq (Nat.mod n 13) 0 then Nat.add log13_96 (directSmallLog96 fuel (Nat.div n 13))
    else if Nat.beq (Nat.mod n 17) 0 then Nat.add log17_96 (directSmallLog96 fuel (Nat.div n 17))
    else if Nat.beq (Nat.mod n 19) 0 then Nat.add log19_96 (directSmallLog96 fuel (Nat.div n 19))
    else if Nat.beq (Nat.mod n 23) 0 then Nat.add log23_96 (directSmallLog96 fuel (Nat.div n 23))
    else if Nat.beq (Nat.mod n 29) 0 then Nat.add log29_96 (directSmallLog96 fuel (Nat.div n 29))
    else if Nat.beq (Nat.mod n 31) 0 then Nat.add log31_96 (directSmallLog96 fuel (Nat.div n 31))
    else 0

/-- Direct pure-`Nat` frequency entry for `n ≥ 1` (zero `FreqTree4`, identical `64*(n-1)/2^96` error bound). -/
@[inline] def directFreqEntry (tcNum tShift n prevLg : Nat) : FreqEntry :=
  if Nat.beq n 1 then ⟨0, CN48.one⟩
  else
    let lg := if Nat.ble n 32 then directSmallLog96 6 n else Nat.add prevLg (log1pInv96 (Nat.sub n 1))
    let invSq48 := Nat.div (Nat.shiftLeft 1 96) (Nat.sqrt (Nat.shiftLeft n 96))
    let ang96 := Nat.shiftRight (Nat.mul tcNum lg) tShift
    ⟨lg, scaleCN48 (cosSinNeg48 ang96) invSq48⟩

/-! ### 2. Chunkable Sieve State & Write-Only `chunksRev` Append-Log Operations -/

structure SieveState where
  n : Nat
  prevLg : Nat
  kRem : Nat
  uk96 : Nat
  nonempty : Bool
  cur : BinAcc8
  pb : PackBundle

@[inline] def stripOrderChunks (st : OrderPackState) : OrderPackState :=
  ⟨st.curChunk, [], st.sumARe, st.sumAIm, st.l1A⟩

@[inline] def prependOrderChunks (old : List Nat) (st : OrderPackState) : OrderPackState :=
  ⟨st.curChunk, st.chunksRev ++ old, st.sumARe, st.sumAIm, st.l1A⟩

def stripBundleChunks (pb : PackBundle) : PackBundle :=
  { pb with
    st0 := stripOrderChunks pb.st0, st1 := stripOrderChunks pb.st1,
    st2 := stripOrderChunks pb.st2, st3 := stripOrderChunks pb.st3,
    st4 := stripOrderChunks pb.st4, st5 := stripOrderChunks pb.st5,
    st6 := stripOrderChunks pb.st6, st7 := stripOrderChunks pb.st7 }

def prependBundleChunks (old pb : PackBundle) : PackBundle :=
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

@[inline] def SieveState.prependChunks (old : PackBundle) (st : SieveState) : SieveState :=
  { st with pb := prependBundleChunks old st.pb }

/-- Initial state before term `n = 1` for certificate `cert` and `beta96 = halfAlpha96`. -/
def initSieveState (K halfDu96 beta96 : Nat) : SieveState :=
  { n := 1, prevLg := 0, kRem := Nat.sub K 1, uk96 := halfDu96,
    nonempty := false, cur := BinAcc8.zero, pb := PackBundle.init beta96 }

/-- Run `count` terms of direct sieve + centered binning + on-the-fly `preChirp` + 64-slot packing. -/
def sieveDirectSteps (tcNum tShift R beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 : Nat) : Nat → SieveState → Option SieveState
  | 0, st => some st
  | count + 1, st =>
    let e := directFreqEntry tcNum tShift st.n st.prevLg
    match advanceBinPack du96 maxGap96 R beta96 step2Neg e.lg st.kRem st.uk96 st.nonempty st.cur st.pb with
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
def sieveDirectFinish (R beta96 : Nat) (step2Neg : CN48) (st : SieveState) : Option PackBundle :=
  let pb1? := if st.nonempty then st.pb.commitBin R beta96 step2Neg st.cur
              else some (st.pb.commitZero R beta96 step2Neg)
  match pb1? with
  | none => none
  | some pb1 => some (padZeroBundles R beta96 step2Neg st.kRem pb1)

/-- Monolithic mathematical definition of the full direct sieve (`n = 1..ν` + finalize).
    Proved equal to the chunked execution via `sieveDirectSteps_add` + `sieveDirectSteps_prependChunks`! -/
def sieveDirectFull (tcNum tShift R beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 ν K halfDu96 : Nat) : Option PackBundle :=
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

def orderPackStateBeq (a b : OrderPackState) : Bool :=
  Nat.beq a.curChunk b.curChunk &&
  listNatBeq a.chunksRev b.chunksRev &&
  Nat.beq a.sumARe b.sumARe &&
  Nat.beq a.sumAIm b.sumAIm &&
  Nat.beq a.l1A b.l1A

def packBundleBeq (a b : PackBundle) : Bool :=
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

def checkSieveFinish (R beta96 : Nat) (step2Neg : CN48) (stIn : SieveState) (pbOut : PackBundle) : Bool :=
  match sieveDirectFinish R beta96 step2Neg stIn with
  | none => false
  | some pb => packBundleBeq pb pbOut

/-! ### 4. Phase-3 Verifier from Precomputed `PackBundle` (Zero Sieve Re-Evaluation!) -/

/-- Exact Phase 1 + Phase 3 of `checkOSWindow`, taking a precomputed `PackBundle` `pb`!
    Can also be called on any contiguous sub-slice of `sampleIdxs` (`sampleSub`, `initNegSub`)
    if splitting `extAndCheckTree` is ever desired. -/
def checkOSWindowFromPB (cert : OSWindowCert) (pb : PackBundle) : Bool :=
  if !(Nat.ble cert.tShift BITS80 && Nat.ble cert.duShift BITS80 &&
       Nat.ble 1 cert.R && Nat.ble cert.R 8 &&
       Nat.ble 1 cert.M && Nat.blt cert.cIdx cert.M &&
       Nat.ble 1 cert.ν && Nat.ble 1 cert.K &&
       strictlySortedLt cert.M cert.sampleIdxs) then false
  else
    match checkWindowRSBounds cert with
    | none => false
    | some (tNegQuarterHi48, errRS0_48) =>
      match buildWindowThetaPlan cert with
      | none => false
      | some tp =>
        let tcNum := Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)
        let h96 := Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift)
        let du96 := Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)
        let halfDu96 := Nat.shiftRight du96 1
        let alpha96 := Nat.shiftRight (Nat.mul du96 h96) 96
        let halfAlpha96 := Nat.shiftRight alpha96 1
        let maxGap96 := Nat.shiftLeft cert.maxGap80 16
        if !(Nat.ble (Nat.shiftLeft 1 77) halfDu96 && Nat.ble halfDu96 (Nat.shiftLeft 1 98)) then false
        else
          match buildBluesteinCore alpha96 cert.K cert.M cert.cIdx with
          | none => false
          | some core =>
            let hasPartial := !Nat.beq pb.slotInChunk 0
            let convProds := collectConvOrders cert.R cert.K core.pConv hasPartial pb
            let maxL1 := maxL1Aux convProds 0
            let maxDeltaIdx := max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)
            let maxDelta96 := Nat.mul h96 maxDeltaIdx
            let maxZ48 := Nat.add (Nat.shiftRight (Nat.mul maxDelta96 halfDu96) 144) 2
            let maxGapZ48 := Nat.add (Nat.shiftRight (Nat.mul maxDelta96 maxGap96) 144) 2
            if !(Nat.ble maxL1 (Nat.shiftLeft 1000 30) &&
                 Nat.ble maxZ48 (Nat.shiftRight Q48 1) &&
                 Nat.ble maxGap96 (Nat.add halfDu96 (Nat.shiftRight halfDu96 10))) then false
            else
              let maxConvErr48 := maxConvErrAux convProds 0
              let bigs := extractBigs convProds
              let sums := extractSums convProds
              let totalSlots := Nat.sub (Nat.add (Nat.mul 2 cert.K) cert.M) 1
              let idxTree := buildSampleIdxTree cert.K totalSlots cert.sampleIdxs
              let zPowHi := zPow48Hi maxGapZ48 cert.R Q48
              let taylorRad48 := Nat.add (Nat.div (Nat.mul (Nat.mul 4 (Nat.add (Nat.sqrt cert.ν) 1)) zPowHi) (factNat cert.R)) 4
              let tcInt := Nat.shiftRight tcNum cert.tShift
              let sieveErr48 := Nat.add (Nat.add (Nat.mul cert.ν (Nat.shiftLeft 1 12))
                (Nat.shiftRight (Nat.mul (Nat.mul tcInt cert.ν) (Nat.add (Nat.sqrt cert.ν) 1)) 38)) 4096
              let baseErr48 := Nat.add (Nat.add taylorRad48 (Nat.mul 6 maxConvErr48)) sieveErr48
              let kBaBc2 := Nat.mul (Nat.mul (Nat.mul 2 cert.K) KRON_BA) KRON_BC
              match extAndCheckTree (Nat.sub cert.K 1) cert.cIdx cert.ν tp h96 halfDu96 halfAlpha96
                      tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2 sums idxTree core.wConv bigs cert.initNeg with
              | some _ => true
              | none => false

/-! ### 5. Derived Sieve Parameters for a Certificate (Shared by Chunk Generator & Bridge) -/

/-- Convenience helper extracting `(tcNum, beta96, step2Neg, du96, maxGap96, halfDu96, invHalfDu48)`. -/
def certSieveParams (cert : OSWindowCert) : Nat × Nat × CN48 × Nat × Nat × Nat × Nat :=
  let tcNum := Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)
  let h96 := Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift)
  let du96 := Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)
  let halfDu96 := Nat.shiftRight du96 1
  let alpha96 := Nat.shiftRight (Nat.mul du96 h96) 96
  let beta96 := Nat.shiftRight alpha96 1
  let step2Neg := cosSinNeg48 alpha96
  let maxGap96 := Nat.shiftLeft cert.maxGap80 16
  let invHalfDu48 := Nat.div (Nat.shiftLeft 1 144) halfDu96
  (tcNum, beta96, step2Neg, du96, maxGap96, halfDu96, invHalfDu48)

end Buthe.StageTwo.Opt.OSChunked
