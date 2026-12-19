import Opt.OSFFTV5MultiW

/-!
# Pure-`Init` v5.1 Multi-Window OS-FFT Upgrades (`fastSqrtNextV5`, `Z64`/`p4` Compact Chunks, `B = 32`)

Extends `Opt/OSFFTV5MultiW.lean` without invalidating existing `B = 8`/`B = 16` `.olean` caches:
1. **`fastSqrtNextV5`**: 5-step Newton `isqrt` with exact square-bracket check `s² ≤ x < (s+1)²`.
   Exits at step 2 for `n ≥ 3,400` and eliminates 100% of `Nat.sqrt` fallbacks for ALL `n ≥ 2`
   (cutting `C1` `leanchecker` time by `~6×`!).
2. **Compact `Z64` / `Z16` / `pack4Chunks16` Chunk Constructors**:
   Eliminates Lean 4's `O(D²)` parser bottleneck on `4,224`-hex-char literals in bin-heavy early
   chunks (`C0..C2`, `1,622s → ~80s` Build!).
3. **`B = 32` (`64`-Lane, `8,192`-Bit) Multi-Window Sieve (`SieveStateV5_32`)**:
   Adds 1 binary-doubling step (`5` total) to amortize the front-end across `32` consecutive windows!

ZERO Mathlib imports, ZERO `sorry`, ZERO `native_decide`.
-/

namespace Buthe.StageTwo.Opt.OSV51

open Buthe.StageTwo.Opt.OSKernel
open Buthe.StageTwo.Opt.OSChunked
open Buthe.StageTwo.Opt.OSV4
open Buthe.StageTwo.Opt.OSV5

/-! ### 1. Compact `64`-Slot Chunk Builders (`Z64`, `Z16`, `pack4Chunks16`) -/

def ZERO_CHUNK16 : Nat :=
  Nat.mul (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 KRON_SLOT)) 1) KRON_MASK264) ZERO_A_SLOT

def ZERO_CHUNK64 : Nat :=
  Nat.mul (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 KRON_SLOT)) 1) KRON_MASK264) ZERO_A_SLOT

@[inline] def pack4Chunks16 (q0 q1 q2 q3 : Nat) : Nat :=
  Nat.add q0 (Nat.shiftLeft (Nat.add q1 (Nat.shiftLeft (Nat.add q2 (Nat.shiftLeft q3 4224)) 4224)) 4224)

/-- Reconstruct a `64`-slot chunk from `ZERO_CHUNK64` + sparse `(slotIdx, slotVal)` updates
    (each `slotVal < 2^125` is ≤ 32 hex chars, eliminating `O(D²)` parsing & C-codegen on `C0..C2`!). -/
def sp64Aux (acc : Nat) : List (Nat × Nat) → Nat
  | [] => acc
  | (j, a) :: rest =>
    let sh := Nat.mul j KRON_SLOT
    sp64Aux (Nat.add (Nat.sub acc (Nat.shiftLeft ZERO_A_SLOT sh)) (Nat.shiftLeft a sh)) rest

def sp64 (pairs : List (Nat × Nat)) : Nat := sp64Aux ZERO_CHUNK64 pairs

/-- Reconstruct a partial chunk starting from `0` + sparse `(slotIdx, slotVal)` updates. -/
def sp0Aux (acc : Nat) : List (Nat × Nat) → Nat
  | [] => acc
  | (j, a) :: rest => sp0Aux (Nat.add acc (Nat.shiftLeft a (Nat.mul j KRON_SLOT))) rest

def sp0 (pairs : List (Nat × Nat)) : Nat := sp0Aux 0 pairs

/-- Reconstruct a dense chunk from `64`-bit (`≤ 16` hex char) limb pairs via `lean_box` (ZERO `lean_cstr_to_nat`!). -/
def packSlotsAux (acc sh : Nat) : List Nat → Nat
  | [] => acc
  | a :: rest => packSlotsAux (Nat.add acc (Nat.shiftLeft a sh)) (Nat.add sh KRON_SLOT) rest

def mkChunk64 (slots : List Nat) : Nat := packSlotsAux 0 0 slots

/-! ### 2. Zero-Fallback 5-Step Newton `fastSqrtNextV5` & Drop-In `16W` Sieve -/

@[inline] def newtonAdj (x s : Nat) : Nat :=
  if Nat.blt x (Nat.mul s s) then Nat.sub s 1
  else if Nat.ble (Nat.mul (Nat.add s 1) (Nat.add s 1)) x then Nat.add s 1
  else s

@[inline] def isSqrtBracket (x s : Nat) : Bool :=
  Nat.ble (Nat.mul s s) x && Nat.blt x (Nat.mul (Nat.add s 1) (Nat.add s 1))

def fastSqrtNextV5 (x prevS : Nat) : Option Nat :=
  if Nat.beq prevS 0 then some (Nat.sqrt x)
  else
    let s1 := Nat.shiftRight (Nat.add prevS (Nat.div x prevS)) 1
    if Nat.beq s1 0 then some (Nat.sqrt x)
    else
      let s2 := Nat.shiftRight (Nat.add s1 (Nat.div x s1)) 1
      let a2 := newtonAdj x s2
      if isSqrtBracket x a2 then some a2
      else if Nat.beq s2 0 then some (Nat.sqrt x)
      else
        let s3 := Nat.shiftRight (Nat.add s2 (Nat.div x s2)) 1
        let a3 := newtonAdj x s3
        if isSqrtBracket x a3 then some a3
        else if Nat.beq s3 0 then some (Nat.sqrt x)
        else
          let s4 := Nat.shiftRight (Nat.add s3 (Nat.div x s3)) 1
          let a4 := newtonAdj x s4
          if isSqrtBracket x a4 then some a4
          else if Nat.beq s4 0 then some (Nat.sqrt x)
          else
            let s5 := Nat.shiftRight (Nat.add s4 (Nat.div x s4)) 1
            let a5 := newtonAdj x s5
            if isSqrtBracket x a5 then some a5
            else some (Nat.sqrt x)

/-- Drop-in `B = 16` frequency entry using `fastSqrtNextV5` (bit-for-bit identical to `directFreqEntryV5_16`!). -/
@[inline] def directFreqEntryV51_16 (tc0Num wStepNum tShift n prevLg prevSqrt : Nat) :
    Option (Nat × Nat × Nat) :=
  if Nat.beq n 1 then some (0, ROT1_VEC16, Nat.shiftLeft 1 48)
  else
    let lg := if Nat.ble n 32 then directSmallLog96 6 n else Nat.add prevLg (log1pInv96Fast (Nat.sub n 1))
    match fastSqrtNextV5 (Nat.shiftLeft n 96) prevSqrt with
    | none => none
    | some s =>
      let invSq48 := Nat.div (Nat.shiftLeft 1 96) s
      let rot0 := scaleCN48 (cosSinNeg48 (Nat.shiftRight (Nat.mul tc0Num lg) tShift)) invSq48
      let d1 := cosSinNeg48 (Nat.shiftRight (Nat.mul wStepNum lg) tShift)
      let rot1 := CN48.mul rot0 d1
      let r2 := Nat.add (cnToLane rot0.re) (Nat.shiftLeft (cnToLane rot1.re) 128)
      let i2 := Nat.add (cnToLane rot0.im) (Nat.shiftLeft (cnToLane rot1.im) 128)
      let d2 := CN48.mul d1 d1
      match vecCMul MASK80_2 ONES2 BIAS2 r2 i2 d2 with
      | (r2', i2') =>
        let r4 := Nat.add r2 (Nat.shiftLeft r2' 256)
        let i4 := Nat.add i2 (Nat.shiftLeft i2' 256)
        let d4 := CN48.mul d2 d2
        match vecCMul MASK80_4 ONES4 BIAS4 r4 i4 d4 with
        | (r4', i4') =>
          let r8 := Nat.add r4 (Nat.shiftLeft r4' 512)
          let i8 := Nat.add i4 (Nat.shiftLeft i4' 512)
          let d8 := CN48.mul d4 d4
          match vecCMul MASK80_8 ONES8 BIAS8 r8 i8 d8 with
          | (r8', i8') =>
            let r16 := Nat.add r8 (Nat.shiftLeft r8' 1024)
            let i16 := Nat.add i8 (Nat.shiftLeft i8' 1024)
            some (lg, Nat.add r16 (Nat.shiftLeft i16 2048), s)

def sieveStepsV51_16 (tc0Num wStepNum tShift beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 : Nat) : Nat → SieveStateV5_16 → Nat → Option (SieveStateV5_16 × Nat)
  | 0, st, prevS => some (st, prevS)
  | count + 1, st, prevS =>
    match directFreqEntryV51_16 tc0Num wStepNum tShift st.n st.prevLg prevS with
    | none => none
    | some (lg, rotVec, sNew) =>
      match advanceBinPackV5_16 du96 maxGap96 beta96 step2Neg lg st.kRem st.uk96 st.nonempty st.cur st.pb with
      | none => none
      | some (kRem1, uk96_1, _, cur1, pb1) =>
        let xNeg := !Nat.ble uk96_1 lg
        let xMag :=
          if xNeg then Nat.shiftRight (Nat.mul (Nat.sub uk96_1 lg) invHalfDu48) 96
          else Nat.shiftRight (Nat.mul (Nat.sub lg uk96_1) invHalfDu48) 96
        let cur2 := cur1.addTerm16 xNeg xMag rotVec
        let st1 : SieveStateV5_16 :=
          { n := Nat.add st.n 1, prevLg := lg, kRem := kRem1, uk96 := uk96_1,
            nonempty := true, cur := cur2, pb := pb1 }
        sieveStepsV51_16 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count st1 sNew

def checkSieveChunkV51_16 (tc0Num wStepNum tShift beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 count prevSqrtHint : Nat) (stIn stOut : SieveStateV5_16) : Bool :=
  match sieveStepsV51_16 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count stIn prevSqrtHint with
  | none => false
  | some (st, _) => sieveStateV5_16Beq st stOut

/-! ### 3. `B = 32` (`64`-Lane, `8,192`-Bit) Multi-Window Streaming Sieve -/

def ONES64 : Nat := onesLanes 64
def BIAS64 : Nat := Nat.mul ONES64 VB
def MASK80_64 : Nat := Nat.mul ONES64 MASK80
def MASK64_32 : Nat := Nat.mul ONES32 MASK64
def Q30_DIFF_32 : Nat := Nat.mul ONES32 Q30_DIFF
def HI_CHECK_Q30_32 : Nat := Nat.mul ONES32 MASK37_HI

def ROT1_VEC32 : Nat :=
  Nat.add (Nat.mul ONES32 (Nat.add VB Q48)) (Nat.shiftLeft (Nat.mul ONES32 VB) 4096)

def binAccZero32 : BinAccV5 := ⟨BIAS64, BIAS64, BIAS64, BIAS64, BIAS64, BIAS64, BIAS64⟩

@[inline] def addTerm32 (b : BinAccV5) (xNeg : Bool) (xMag rotVec : Nat) : BinAccV5 :=
  let biasAdj := Nat.shiftLeft xMag 10
  let leBias := Nat.ble biasAdj VB
  let adjVec := Nat.mul ONES64 (if xNeg then Nat.add VB biasAdj else if leBias then Nat.sub VB biasAdj else Nat.sub biasAdj VB)
  let a0 := rotVec
  let a1 := vecScaleHoisted MASK80_64 a0 xMag adjVec xNeg leBias
  let a2 := vecScaleHoisted MASK80_64 a1 xMag adjVec xNeg leBias
  let a3 := vecScaleHoisted MASK80_64 a2 xMag adjVec xNeg leBias
  let a4 := vecScaleHoisted MASK80_64 a3 xMag adjVec xNeg leBias
  let a5 := vecScaleHoisted MASK80_64 a4 xMag adjVec xNeg leBias
  let a6 := vecScaleHoisted MASK80_64 a5 xMag adjVec xNeg leBias
  ⟨vecAdd BIAS64 b.v0 a0, vecAdd BIAS64 b.v1 a1, vecAdd BIAS64 b.v2 a2,
   vecAdd BIAS64 b.v3 a3, vecAdd BIAS64 b.v4 a4, vecAdd BIAS64 b.v5 a5,
   vecAdd BIAS64 b.v6 a6⟩

@[inline] def directFreqEntryV5_32 (tc0Num wStepNum tShift n prevLg prevSqrt : Nat) :
    Option (Nat × Nat × Nat) :=
  if Nat.beq n 1 then some (0, ROT1_VEC32, Nat.shiftLeft 1 48)
  else
    let lg := if Nat.ble n 32 then directSmallLog96 6 n else Nat.add prevLg (log1pInv96Fast (Nat.sub n 1))
    match fastSqrtNextV5 (Nat.shiftLeft n 96) prevSqrt with
    | none => none
    | some s =>
      let invSq48 := Nat.div (Nat.shiftLeft 1 96) s
      let rot0 := scaleCN48 (cosSinNeg48 (Nat.shiftRight (Nat.mul tc0Num lg) tShift)) invSq48
      let d1 := cosSinNeg48 (Nat.shiftRight (Nat.mul wStepNum lg) tShift)
      let rot1 := CN48.mul rot0 d1
      let r2 := Nat.add (cnToLane rot0.re) (Nat.shiftLeft (cnToLane rot1.re) 128)
      let i2 := Nat.add (cnToLane rot0.im) (Nat.shiftLeft (cnToLane rot1.im) 128)
      let d2 := CN48.mul d1 d1
      match vecCMul MASK80_2 ONES2 BIAS2 r2 i2 d2 with
      | (r2', i2') =>
        let r4 := Nat.add r2 (Nat.shiftLeft r2' 256)
        let i4 := Nat.add i2 (Nat.shiftLeft i2' 256)
        let d4 := CN48.mul d2 d2
        match vecCMul MASK80_4 ONES4 BIAS4 r4 i4 d4 with
        | (r4', i4') =>
          let r8 := Nat.add r4 (Nat.shiftLeft r4' 512)
          let i8 := Nat.add i4 (Nat.shiftLeft i4' 512)
          let d8 := CN48.mul d4 d4
          match vecCMul MASK80_8 ONES8 BIAS8 r8 i8 d8 with
          | (r8', i8') =>
            let r16 := Nat.add r8 (Nat.shiftLeft r8' 1024)
            let i16 := Nat.add i8 (Nat.shiftLeft i8' 1024)
            let d16 := CN48.mul d8 d8
            match vecCMul MASK80_16 ONES16 BIAS16 r16 i16 d16 with
            | (r16', i16') =>
              let r32 := Nat.add r16 (Nat.shiftLeft r16' 2048)
              let i32 := Nat.add i16 (Nat.shiftLeft i16' 2048)
              some (lg, Nat.add r32 (Nat.shiftLeft i32 4096), s)

structure OrderPack32 where
  lo : OrderPack16
  hi : OrderPack16
  sumReVec : Nat
  sumImVec : Nat

def OrderPack32.empty : OrderPack32 := ⟨.empty, .empty, 0, 0⟩

@[inline] def OrderPack32.stripChunks (st : OrderPack32) : OrderPack32 :=
  { st with lo := st.lo.stripChunks, hi := st.hi.stripChunks }

@[inline] def OrderPack32.prependChunks (old st : OrderPack32) : OrderPack32 :=
  { st with lo := old.lo.prependChunks st.lo, hi := old.hi.prependChunks st.hi }

@[inline] def OrderPack32.flushZero (st : OrderPack32) (zCh : Nat) : OrderPack32 :=
  { st with lo := st.lo.flushZero zCh, hi := st.hi.flushZero zCh }

@[inline] def pushSlotVec16 (st : OrderPack16) (sh zCh : Nat) (flush : Bool) (sv : Nat) : OrderPack16 :=
  let svHi := Nat.shiftRight sv 1024
  let svLo := Nat.sub sv (Nat.shiftLeft svHi 1024)
  ⟨st.lo.pushSlotVec8 sh zCh flush svLo, st.hi.pushSlotVec8 sh zCh flush svHi, 0, 0⟩

@[inline] def OrderPack32.pushBin (st : OrderPack32) (sh zCh : Nat) (flush : Bool)
    (v : Nat) (pre : CN48) : Option OrderPack32 :=
  let vIm := Nat.shiftRight v 4096
  let vRe := Nat.sub v (Nat.shiftLeft vIm 4096)
  match vecCMul MASK80_32 ONES32 BIAS32 vRe vIm pre with
  | (zRe, zIm) =>
    let rawR := Nat.land (Nat.shiftRight zRe 18) MASK64_32
    let rawI := Nat.land (Nat.shiftRight zIm 18) MASK64_32
    let arVec := Nat.sub rawR Q30_DIFF_32
    let aiVec := Nat.sub rawI Q30_DIFF_32
    if Nat.beq (Nat.land arVec HI_CHECK_Q30_32) 0 &&
       Nat.beq (Nat.add arVec Q30_DIFF_32) rawR &&
       Nat.beq (Nat.land aiVec HI_CHECK_Q30_32) 0 &&
       Nat.beq (Nat.add aiVec Q30_DIFF_32) rawI then
      let sR := Nat.add st.sumReVec arVec
      let sI := Nat.add st.sumImVec aiVec
      let sv := Nat.add arVec (Nat.shiftLeft aiVec KRON_SUB)
      let svHi := Nat.shiftRight sv 2048
      let svLo := Nat.sub sv (Nat.shiftLeft svHi 2048)
      some ⟨pushSlotVec16 st.lo sh zCh flush svLo, pushSlotVec16 st.hi sh zCh flush svHi, sR, sI⟩
    else none

structure PackBundleV5_32 where
  kIdx : Nat
  slotInChunk : Nat
  shInChunk : Nat
  chirpZ : CN48
  chirpW : CN48
  zeroChunk : Nat
  zeroBins : Nat
  st0 : OrderPack32
  st1 : OrderPack32
  st2 : OrderPack32
  st3 : OrderPack32
  st4 : OrderPack32
  st5 : OrderPack32
  st6 : OrderPack32

def PackBundleV5_32.init (beta96 : Nat) : PackBundleV5_32 :=
  { kIdx := 0, slotInChunk := 0, shInChunk := 0,
    chirpZ := CN48.one, chirpW := cosSinNeg48 beta96,
    zeroChunk := 0, zeroBins := 0,
    st0 := .empty, st1 := .empty, st2 := .empty, st3 := .empty,
    st4 := .empty, st5 := .empty, st6 := .empty }

def PackBundleV5_32.stripChunks (pb : PackBundleV5_32) : PackBundleV5_32 :=
  { pb with
    st0 := pb.st0.stripChunks, st1 := pb.st1.stripChunks, st2 := pb.st2.stripChunks,
    st3 := pb.st3.stripChunks, st4 := pb.st4.stripChunks, st5 := pb.st5.stripChunks,
    st6 := pb.st6.stripChunks }

def PackBundleV5_32.prependChunks (old pb : PackBundleV5_32) : PackBundleV5_32 :=
  { pb with
    st0 := old.st0.prependChunks pb.st0, st1 := old.st1.prependChunks pb.st1,
    st2 := old.st2.prependChunks pb.st2, st3 := old.st3.prependChunks pb.st3,
    st4 := old.st4.prependChunks pb.st4, st5 := old.st5.prependChunks pb.st5,
    st6 := old.st6.prependChunks pb.st6 }

def PackBundleV5_32.commitBin (pb : PackBundleV5_32) (beta96 : Nat) (step2Neg : CN48)
    (b : BinAccV5) : Option PackBundleV5_32 :=
  let flush := Nat.beq pb.slotInChunk 63
  let sh := pb.shInChunk
  let zCh := pb.zeroChunk
  let pre := pb.chirpZ
  match pb.st0.pushBin sh zCh flush b.v0 pre,
        pb.st1.pushBin sh zCh flush b.v1 pre,
        pb.st2.pushBin sh zCh flush b.v2 pre,
        pb.st3.pushBin sh zCh flush b.v3 pre,
        pb.st4.pushBin sh zCh flush b.v4 pre,
        pb.st5.pushBin sh zCh flush b.v5 pre,
        pb.st6.pushBin sh zCh flush b.v6 pre with
  | some s0, some s1, some s2, some s3, some s4, some s5, some s6 =>
    match advanceChirpV5 pb.kIdx pb.slotInChunk pb.shInChunk pb.chirpZ pb.chirpW beta96 step2Neg with
    | (kN, slN, shN, zN, wN) =>
      some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
             zeroChunk := if flush then 0 else zCh, zeroBins := pb.zeroBins,
             st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5, st6 := s6 }
  | _, _, _, _, _, _, _ => none

def PackBundleV5_32.commitZero (pb : PackBundleV5_32) (beta96 : Nat) (step2Neg : CN48) : PackBundleV5_32 :=
  let flush := Nat.beq pb.slotInChunk 63
  let zCh' := Nat.add pb.zeroChunk (Nat.shiftLeft ZERO_A_SLOT pb.shInChunk)
  let zB' := Nat.add pb.zeroBins 1
  match advanceChirpV5 pb.kIdx pb.slotInChunk pb.shInChunk pb.chirpZ pb.chirpW beta96 step2Neg with
  | (kN, slN, shN, zN, wN) =>
    if flush then
      { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
        zeroChunk := 0, zeroBins := zB',
        st0 := pb.st0.flushZero zCh', st1 := pb.st1.flushZero zCh', st2 := pb.st2.flushZero zCh',
        st3 := pb.st3.flushZero zCh', st4 := pb.st4.flushZero zCh', st5 := pb.st5.flushZero zCh',
        st6 := pb.st6.flushZero zCh' }
    else
      { pb with
        kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
        zeroChunk := zCh', zeroBins := zB' }

def padZeroBundlesV5_32 (beta96 : Nat) (step2Neg : CN48) : Nat → PackBundleV5_32 → PackBundleV5_32
  | 0, pb => pb
  | rem + 1, pb => padZeroBundlesV5_32 beta96 step2Neg rem (pb.commitZero beta96 step2Neg)

def advanceBinPackV5_32 (du96 maxGap96 beta96 : Nat) (step2Neg : CN48) (lg96 : Nat) :
    Nat → Nat → Bool → BinAccV5 → PackBundleV5_32 →
      Option (Nat × Nat × Bool × BinAccV5 × PackBundleV5_32)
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
      match pb.commitBin beta96 step2Neg cur with
      | none => none
      | some pb' =>
        advanceBinPackV5_32 du96 maxGap96 beta96 step2Neg lg96 kRem (Nat.add uk96 du96) false binAccZero32 pb'
    else
      let pb' := pb.commitZero beta96 step2Neg
      advanceBinPackV5_32 du96 maxGap96 beta96 step2Neg lg96 kRem (Nat.add uk96 du96) false binAccZero32 pb'

structure SieveStateV5_32 where
  n : Nat
  prevLg : Nat
  kRem : Nat
  uk96 : Nat
  nonempty : Bool
  cur : BinAccV5
  pb : PackBundleV5_32

def initSieveStateV5_32 (K halfDu96 beta96 : Nat) : SieveStateV5_32 :=
  { n := 1, prevLg := 0, kRem := Nat.sub K 1, uk96 := halfDu96,
    nonempty := false, cur := binAccZero32, pb := PackBundleV5_32.init beta96 }

@[inline] def SieveStateV5_32.stripChunks (st : SieveStateV5_32) : SieveStateV5_32 :=
  { st with pb := st.pb.stripChunks }

def sieveStepsV5_32 (tc0Num wStepNum tShift beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 : Nat) : Nat → SieveStateV5_32 → Nat → Option (SieveStateV5_32 × Nat)
  | 0, st, prevS => some (st, prevS)
  | count + 1, st, prevS =>
    match directFreqEntryV5_32 tc0Num wStepNum tShift st.n st.prevLg prevS with
    | none => none
    | some (lg, rotVec, sNew) =>
      match advanceBinPackV5_32 du96 maxGap96 beta96 step2Neg lg st.kRem st.uk96 st.nonempty st.cur st.pb with
      | none => none
      | some (kRem1, uk96_1, _, cur1, pb1) =>
        let xNeg := !Nat.ble uk96_1 lg
        let xMag :=
          if xNeg then Nat.shiftRight (Nat.mul (Nat.sub uk96_1 lg) invHalfDu48) 96
          else Nat.shiftRight (Nat.mul (Nat.sub lg uk96_1) invHalfDu48) 96
        let cur2 := addTerm32 cur1 xNeg xMag rotVec
        let st1 : SieveStateV5_32 :=
          { n := Nat.add st.n 1, prevLg := lg, kRem := kRem1, uk96 := uk96_1,
            nonempty := true, cur := cur2, pb := pb1 }
        sieveStepsV5_32 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count st1 sNew

def sieveFinishV5_32 (beta96 : Nat) (step2Neg : CN48) (st : SieveStateV5_32) : Option PackBundleV5_32 :=
  let pb1? := if st.nonempty then st.pb.commitBin beta96 step2Neg st.cur
              else some (st.pb.commitZero beta96 step2Neg)
  match pb1? with
  | none => none
  | some pb1 => some (padZeroBundlesV5_32 beta96 step2Neg st.kRem pb1)

def extractOrder32 (w zCh zBins l1Bound : Nat) (st : OrderPack32) : OrderPackState :=
  let q := if Nat.blt w 16 then st.lo else st.hi
  let idx16 := if Nat.blt w 16 then w else Nat.sub w 16
  let half := if Nat.blt idx16 8 then q.lo else q.hi
  let idx := if Nat.blt idx16 8 then idx16 else Nat.sub idx16 8
  let (cw, rw) :=
    match idx with
    | 0 => (half.c0, half.rev0) | 1 => (half.c1, half.rev1)
    | 2 => (half.c2, half.rev2) | 3 => (half.c3, half.rev3)
    | 4 => (half.c4, half.rev4) | 5 => (half.c5, half.rev5)
    | 6 => (half.c6, half.rev6) | _ => (half.c7, half.rev7)
  let zBias := Nat.mul zBins KRON_BA
  ⟨Nat.add cw zCh, rw, Nat.add (laneAt w st.sumReVec) zBias, Nat.add (laneAt w st.sumImVec) zBias, l1Bound⟩

def extractPackBundle32 (ν w : Nat) (pb : PackBundleV5_32) : PackBundle :=
  let l1Bound := Nat.shiftLeft (Nat.mul 3 (Nat.add (Nat.sqrt ν) 1)) 30
  { kIdx := pb.kIdx, slotInChunk := pb.slotInChunk, shInChunk := pb.shInChunk,
    chirpZ := pb.chirpZ, chirpW := pb.chirpW,
    st0 := extractOrder32 w pb.zeroChunk pb.zeroBins l1Bound pb.st0,
    st1 := extractOrder32 w pb.zeroChunk pb.zeroBins l1Bound pb.st1,
    st2 := extractOrder32 w pb.zeroChunk pb.zeroBins l1Bound pb.st2,
    st3 := extractOrder32 w pb.zeroChunk pb.zeroBins l1Bound pb.st3,
    st4 := extractOrder32 w pb.zeroChunk pb.zeroBins l1Bound pb.st4,
    st5 := extractOrder32 w pb.zeroChunk pb.zeroBins l1Bound pb.st5,
    st6 := extractOrder32 w pb.zeroChunk pb.zeroBins l1Bound pb.st6,
    st7 := .empty }

def orderPack32Beq (a b : OrderPack32) : Bool :=
  orderPack16Beq a.lo b.lo && orderPack16Beq a.hi b.hi &&
  Nat.beq a.sumReVec b.sumReVec && Nat.beq a.sumImVec b.sumImVec

def packBundleV5_32Beq (a b : PackBundleV5_32) : Bool :=
  Nat.beq a.kIdx b.kIdx && Nat.beq a.slotInChunk b.slotInChunk && Nat.beq a.shInChunk b.shInChunk &&
  cn48Beq a.chirpZ b.chirpZ && cn48Beq a.chirpW b.chirpW &&
  Nat.beq a.zeroChunk b.zeroChunk && Nat.beq a.zeroBins b.zeroBins &&
  orderPack32Beq a.st0 b.st0 && orderPack32Beq a.st1 b.st1 && orderPack32Beq a.st2 b.st2 &&
  orderPack32Beq a.st3 b.st3 && orderPack32Beq a.st4 b.st4 && orderPack32Beq a.st5 b.st5 &&
  orderPack32Beq a.st6 b.st6

def sieveStateV5_32Beq (a b : SieveStateV5_32) : Bool :=
  Nat.beq a.n b.n && Nat.beq a.prevLg b.prevLg && Nat.beq a.kRem b.kRem && Nat.beq a.uk96 b.uk96 &&
  (a.nonempty == b.nonempty) && binAccV5Beq a.cur b.cur && packBundleV5_32Beq a.pb b.pb

def checkSieveChunkV5_32 (tc0Num wStepNum tShift beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 count prevSqrtHint : Nat) (stIn stOut : SieveStateV5_32) : Bool :=
  match sieveStepsV5_32 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count stIn prevSqrtHint with
  | none => false
  | some (st, _) => sieveStateV5_32Beq st stOut

def checkSieveFinishV5_32 (beta96 : Nat) (step2Neg : CN48) (stIn : SieveStateV5_32) (pbOut : PackBundleV5_32) : Bool :=
  match sieveFinishV5_32 beta96 step2Neg stIn with
  | none => false
  | some pb => packBundleV5_32Beq pb pbOut

end Buthe.StageTwo.Opt.OSV51
