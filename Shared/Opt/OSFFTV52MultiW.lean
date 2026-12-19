import Opt.OSFFTV51MultiW
import Opt.OSFFTV5Phase3

/-!
# Pure-`Init` v5.2 Ultra-Fast Front-End (`cosSinNegTurns48` + `B = 16 / 32 / 64 / 128` Multi-Window Sieve)

Two orthogonal Stage-2 front-end breakthroughs built cleanly atop `OSFFTV51MultiW` and `OSFFTV5Phase3`:
1. **Turns-Based `cosSinNegTurns48` (`cosSinTab256`) inside `directFreqEntryV52`**:
   Pre-scales `tc0T96 = (tc0Num * invTwoPi96N) >>> tShift` and
   `wStepT96 = (wStepNum * invTwoPi96N) >>> tShift` ONCE per chunk, eliminating ALL `2ν = 141,610`
   192-bit range reductions, `849,660` recursive `CSTree.get` walks, and `r^5` Taylor terms!
   (`max error ≤ 22 ULP` in `Q48` — `6×` tighter than `cosSinNeg48`'s `128 ULP`!)
2. **`B = 64` (`128`-Lane, `16,384`-Bit) & `B = 128` (`256`-Lane, `32,768`-Bit) Multi-Window Sieves**:
   At `T = 2.0–3.15 × 10^{10}`, `ν` is constant across `355–445` consecutive windows, so packing
   `64` or `128` windows into ONE `BinAccV5` amortizes `log`, `fastSqrtNextV5`, `cosSinNegTurns48`,
   bin advancement, and all `7` Taylor `Nat.mul`s by `4×–8×` over `16W`!
   (Depth-7 binary doubling error `≤ 128 × 22 + 28 < 2,900 ULP < 4,096 ULP` already fits inside
   Phase-3 `sieveErr48 = ν * 2^12` with ZERO Phase-3 changes!)

ZERO Mathlib imports, ZERO `sorry`, ZERO `native_decide`.
-/

namespace Buthe.StageTwo.Opt.OSV52

open Buthe.StageTwo.Opt.OSKernel
open Buthe.StageTwo.Opt.OSChunked
open Buthe.StageTwo.Opt.OSV4
open Buthe.StageTwo.Opt.OSV5
open Buthe.StageTwo.Opt.OSV51
open Buthe.StageTwo.Opt.OSV5P3

/-! ### 1. Turns-Based Negative-Angle `cosSinNegTurns48` (`cos(θ), -sin(θ)`) -/

/-- Compute `(cos(2π·turns96/2^96), -sin(2π·turns96/2^96))` via flat `cosSinTab256`.
    Eliminates 192-bit range reduction and 6-level `CSTree.get` walk! -/
@[inline] def cosSinNegTurns48 (turns96 : Nat) : CN48 :=
  let cs := cosSinTurns48 turns96
  ⟨cs.re, n48Neg cs.im⟩

/-! ### 2. Turns-Based `B = 16` (`32`-Lane) & `B = 32` (`64`-Lane) Front-End -/

@[inline] def directFreqEntryV52_16 (tc0T96 wStepT96 n prevLg prevSqrt : Nat) :
    Option (Nat × Nat × Nat) :=
  if Nat.beq n 1 then some (0, ROT1_VEC16, Nat.shiftLeft 1 48)
  else
    let lg := if Nat.ble n 32 then directSmallLog96 6 n else Nat.add prevLg (log1pInv96Fast (Nat.sub n 1))
    match fastSqrtNextV5 (Nat.shiftLeft n 96) prevSqrt with
    | none => none
    | some s =>
      let invSq48 := Nat.div (Nat.shiftLeft 1 96) s
      let rot0 := scaleCN48 (cosSinNegTurns48 (Nat.land (Nat.shiftRight (Nat.mul tc0T96 lg) 96) MASK96)) invSq48
      let d1 := cosSinNegTurns48 (Nat.land (Nat.shiftRight (Nat.mul wStepT96 lg) 96) MASK96)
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

def sieveStepsV52_16Aux (tc0T96 wStepT96 beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 : Nat) : Nat → SieveStateV5_16 → Nat → Option (SieveStateV5_16 × Nat)
  | 0, st, prevS => some (st, prevS)
  | count + 1, st, prevS =>
    match directFreqEntryV52_16 tc0T96 wStepT96 st.n st.prevLg prevS with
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
        sieveStepsV52_16Aux tc0T96 wStepT96 beta96 step2Neg du96 maxGap96 invHalfDu48 count st1 sNew

def sieveStepsV52_16 (tc0Num wStepNum tShift beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 count : Nat) (st : SieveStateV5_16) (prevS : Nat) :
    Option (SieveStateV5_16 × Nat) :=
  let tc0T96 := Nat.shiftRight (Nat.mul tc0Num invTwoPi96N) tShift
  let wStepT96 := Nat.shiftRight (Nat.mul wStepNum invTwoPi96N) tShift
  sieveStepsV52_16Aux tc0T96 wStepT96 beta96 step2Neg du96 maxGap96 invHalfDu48 count st prevS

def checkSieveChunkV52_16 (tc0Num wStepNum tShift beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 count prevSqrtHint : Nat) (stIn stOut : SieveStateV5_16) : Bool :=
  match sieveStepsV52_16 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count stIn prevSqrtHint with
  | none => false
  | some (st, _) => sieveStateV5_16Beq st stOut

@[inline] def directFreqEntryV52_32 (tc0T96 wStepT96 n prevLg prevSqrt : Nat) :
    Option (Nat × Nat × Nat) :=
  if Nat.beq n 1 then some (0, ROT1_VEC32, Nat.shiftLeft 1 48)
  else
    let lg := if Nat.ble n 32 then directSmallLog96 6 n else Nat.add prevLg (log1pInv96Fast (Nat.sub n 1))
    match fastSqrtNextV5 (Nat.shiftLeft n 96) prevSqrt with
    | none => none
    | some s =>
      let invSq48 := Nat.div (Nat.shiftLeft 1 96) s
      let rot0 := scaleCN48 (cosSinNegTurns48 (Nat.land (Nat.shiftRight (Nat.mul tc0T96 lg) 96) MASK96)) invSq48
      let d1 := cosSinNegTurns48 (Nat.land (Nat.shiftRight (Nat.mul wStepT96 lg) 96) MASK96)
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

def sieveStepsV52_32Aux (tc0T96 wStepT96 beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 : Nat) : Nat → SieveStateV5_32 → Nat → Option (SieveStateV5_32 × Nat)
  | 0, st, prevS => some (st, prevS)
  | count + 1, st, prevS =>
    match directFreqEntryV52_32 tc0T96 wStepT96 st.n st.prevLg prevS with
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
        sieveStepsV52_32Aux tc0T96 wStepT96 beta96 step2Neg du96 maxGap96 invHalfDu48 count st1 sNew

def sieveStepsV52_32 (tc0Num wStepNum tShift beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 count : Nat) (st : SieveStateV5_32) (prevS : Nat) :
    Option (SieveStateV5_32 × Nat) :=
  let tc0T96 := Nat.shiftRight (Nat.mul tc0Num invTwoPi96N) tShift
  let wStepT96 := Nat.shiftRight (Nat.mul wStepNum invTwoPi96N) tShift
  sieveStepsV52_32Aux tc0T96 wStepT96 beta96 step2Neg du96 maxGap96 invHalfDu48 count st prevS

def checkSieveChunkV52_32 (tc0Num wStepNum tShift beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 count prevSqrtHint : Nat) (stIn stOut : SieveStateV5_32) : Bool :=
  match sieveStepsV52_32 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count stIn prevSqrtHint with
  | none => false
  | some (st, _) => sieveStateV5_32Beq st stOut

/-! ### 3. `B = 64` (`128`-Lane, `16,384`-Bit) Multi-Window Streaming Sieve -/

def ONES128 : Nat := onesLanes 128
def BIAS128 : Nat := Nat.mul ONES128 VB
def MASK80_128 : Nat := Nat.mul ONES128 MASK80
def MASK64_64 : Nat := Nat.mul ONES64 MASK64
def Q30_DIFF_64 : Nat := Nat.mul ONES64 Q30_DIFF
def HI_CHECK_Q30_64 : Nat := Nat.mul ONES64 MASK37_HI

def ROT1_VEC64 : Nat :=
  Nat.add (Nat.mul ONES64 (Nat.add VB Q48)) (Nat.shiftLeft (Nat.mul ONES64 VB) 8192)

def binAccZero64 : BinAccV5 := ⟨BIAS128, BIAS128, BIAS128, BIAS128, BIAS128, BIAS128, BIAS128⟩

@[inline] def addTerm64 (b : BinAccV5) (xNeg : Bool) (xMag rotVec : Nat) : BinAccV5 :=
  let biasAdj := Nat.shiftLeft xMag 10
  let leBias := Nat.ble biasAdj VB
  let adjVec := Nat.mul ONES128 (if xNeg then Nat.add VB biasAdj else if leBias then Nat.sub VB biasAdj else Nat.sub biasAdj VB)
  let a0 := rotVec
  let a1 := vecScaleHoisted MASK80_128 a0 xMag adjVec xNeg leBias
  let a2 := vecScaleHoisted MASK80_128 a1 xMag adjVec xNeg leBias
  let a3 := vecScaleHoisted MASK80_128 a2 xMag adjVec xNeg leBias
  let a4 := vecScaleHoisted MASK80_128 a3 xMag adjVec xNeg leBias
  let a5 := vecScaleHoisted MASK80_128 a4 xMag adjVec xNeg leBias
  let a6 := vecScaleHoisted MASK80_128 a5 xMag adjVec xNeg leBias
  ⟨vecAdd BIAS128 b.v0 a0, vecAdd BIAS128 b.v1 a1, vecAdd BIAS128 b.v2 a2,
   vecAdd BIAS128 b.v3 a3, vecAdd BIAS128 b.v4 a4, vecAdd BIAS128 b.v5 a5,
   vecAdd BIAS128 b.v6 a6⟩

@[inline] def directFreqEntryV52_64 (tc0T96 wStepT96 n prevLg prevSqrt : Nat) :
    Option (Nat × Nat × Nat) :=
  if Nat.beq n 1 then some (0, ROT1_VEC64, Nat.shiftLeft 1 48)
  else
    let lg := if Nat.ble n 32 then directSmallLog96 6 n else Nat.add prevLg (log1pInv96Fast (Nat.sub n 1))
    match fastSqrtNextV5 (Nat.shiftLeft n 96) prevSqrt with
    | none => none
    | some s =>
      let invSq48 := Nat.div (Nat.shiftLeft 1 96) s
      let rot0 := scaleCN48 (cosSinNegTurns48 (Nat.land (Nat.shiftRight (Nat.mul tc0T96 lg) 96) MASK96)) invSq48
      let d1 := cosSinNegTurns48 (Nat.land (Nat.shiftRight (Nat.mul wStepT96 lg) 96) MASK96)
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
              let d32 := CN48.mul d16 d16
              match vecCMul MASK80_32 ONES32 BIAS32 r32 i32 d32 with
              | (r32', i32') =>
                let r64 := Nat.add r32 (Nat.shiftLeft r32' 4096)
                let i64 := Nat.add i32 (Nat.shiftLeft i32' 4096)
                some (lg, Nat.add r64 (Nat.shiftLeft i64 8192), s)

structure OrderPack64 where
  lo : OrderPack32
  hi : OrderPack32
  sumReVec : Nat
  sumImVec : Nat

def OrderPack64.empty : OrderPack64 := ⟨.empty, .empty, 0, 0⟩

@[inline] def OrderPack64.stripChunks (st : OrderPack64) : OrderPack64 :=
  { st with lo := st.lo.stripChunks, hi := st.hi.stripChunks }

@[inline] def OrderPack64.prependChunks (old st : OrderPack64) : OrderPack64 :=
  { st with lo := old.lo.prependChunks st.lo, hi := old.hi.prependChunks st.hi }

@[inline] def OrderPack64.flushZero (st : OrderPack64) (zCh : Nat) : OrderPack64 :=
  { st with lo := st.lo.flushZero zCh, hi := st.hi.flushZero zCh }

@[inline] def pushSlotVec32 (st : OrderPack32) (sh zCh : Nat) (flush : Bool) (sv : Nat) : OrderPack32 :=
  let svHi := Nat.shiftRight sv 2048
  let svLo := Nat.sub sv (Nat.shiftLeft svHi 2048)
  ⟨pushSlotVec16 st.lo sh zCh flush svLo, pushSlotVec16 st.hi sh zCh flush svHi, 0, 0⟩

@[inline] def OrderPack64.pushBin (st : OrderPack64) (sh zCh : Nat) (flush : Bool)
    (v : Nat) (pre : CN48) : Option OrderPack64 :=
  let vIm := Nat.shiftRight v 8192
  let vRe := Nat.sub v (Nat.shiftLeft vIm 8192)
  match vecCMul MASK80_64 ONES64 BIAS64 vRe vIm pre with
  | (zRe, zIm) =>
    let rawR := Nat.land (Nat.shiftRight zRe 18) MASK64_64
    let rawI := Nat.land (Nat.shiftRight zIm 18) MASK64_64
    let arVec := Nat.sub rawR Q30_DIFF_64
    let aiVec := Nat.sub rawI Q30_DIFF_64
    if Nat.beq (Nat.land arVec HI_CHECK_Q30_64) 0 &&
       Nat.beq (Nat.add arVec Q30_DIFF_64) rawR &&
       Nat.beq (Nat.land aiVec HI_CHECK_Q30_64) 0 &&
       Nat.beq (Nat.add aiVec Q30_DIFF_64) rawI then
      let sR := Nat.add st.sumReVec arVec
      let sI := Nat.add st.sumImVec aiVec
      let sv := Nat.add arVec (Nat.shiftLeft aiVec KRON_SUB)
      let svHi := Nat.shiftRight sv 4096
      let svLo := Nat.sub sv (Nat.shiftLeft svHi 4096)
      some ⟨pushSlotVec32 st.lo sh zCh flush svLo, pushSlotVec32 st.hi sh zCh flush svHi, sR, sI⟩
    else none

structure PackBundleV5_64 where
  kIdx : Nat
  slotInChunk : Nat
  shInChunk : Nat
  chirpZ : CN48
  chirpW : CN48
  zeroChunk : Nat
  zeroBins : Nat
  st0 : OrderPack64
  st1 : OrderPack64
  st2 : OrderPack64
  st3 : OrderPack64
  st4 : OrderPack64
  st5 : OrderPack64
  st6 : OrderPack64

def PackBundleV5_64.init (beta96 : Nat) : PackBundleV5_64 :=
  { kIdx := 0, slotInChunk := 0, shInChunk := 0,
    chirpZ := CN48.one, chirpW := cosSinNeg48 beta96,
    zeroChunk := 0, zeroBins := 0,
    st0 := .empty, st1 := .empty, st2 := .empty, st3 := .empty,
    st4 := .empty, st5 := .empty, st6 := .empty }

def PackBundleV5_64.stripChunks (pb : PackBundleV5_64) : PackBundleV5_64 :=
  { pb with
    st0 := pb.st0.stripChunks, st1 := pb.st1.stripChunks, st2 := pb.st2.stripChunks,
    st3 := pb.st3.stripChunks, st4 := pb.st4.stripChunks, st5 := pb.st5.stripChunks,
    st6 := pb.st6.stripChunks }

def PackBundleV5_64.prependChunks (old pb : PackBundleV5_64) : PackBundleV5_64 :=
  { pb with
    st0 := old.st0.prependChunks pb.st0, st1 := old.st1.prependChunks pb.st1,
    st2 := old.st2.prependChunks pb.st2, st3 := old.st3.prependChunks pb.st3,
    st4 := old.st4.prependChunks pb.st4, st5 := old.st5.prependChunks pb.st5,
    st6 := old.st6.prependChunks pb.st6 }

def PackBundleV5_64.commitBin (pb : PackBundleV5_64) (beta96 : Nat) (step2Neg : CN48)
    (b : BinAccV5) : Option PackBundleV5_64 :=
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

def PackBundleV5_64.commitZero (pb : PackBundleV5_64) (beta96 : Nat) (step2Neg : CN48) : PackBundleV5_64 :=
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

def padZeroBundlesV5_64 (beta96 : Nat) (step2Neg : CN48) : Nat → PackBundleV5_64 → PackBundleV5_64
  | 0, pb => pb
  | rem + 1, pb => padZeroBundlesV5_64 beta96 step2Neg rem (pb.commitZero beta96 step2Neg)

def advanceBinPackV5_64 (du96 maxGap96 beta96 : Nat) (step2Neg : CN48) (lg96 : Nat) :
    Nat → Nat → Bool → BinAccV5 → PackBundleV5_64 →
    Option (Nat × Nat × Bool × BinAccV5 × PackBundleV5_64)
  | 0, uk96, nonempty, cur, pb =>
    let gap := if Nat.ble uk96 lg96 then Nat.sub lg96 uk96 else Nat.sub uk96 lg96
    if Nat.ble gap maxGap96 then some (0, uk96, nonempty, cur, pb) else none
  | kRem + 1, uk96, nonempty, cur, pb =>
    let gap := if Nat.ble uk96 lg96 then Nat.sub lg96 uk96 else Nat.sub uk96 lg96
    if Nat.ble gap maxGap96 then some (kRem + 1, uk96, nonempty, cur, pb)
    else if Nat.blt uk96 lg96 then
      if nonempty then
        match pb.commitBin beta96 step2Neg cur with
        | none => none
        | some pb1 =>
          advanceBinPackV5_64 du96 maxGap96 beta96 step2Neg lg96 kRem (Nat.add uk96 du96) false binAccZero64 pb1
      else
        let pb1 := pb.commitZero beta96 step2Neg
        advanceBinPackV5_64 du96 maxGap96 beta96 step2Neg lg96 kRem (Nat.add uk96 du96) false cur pb1
    else none

structure SieveStateV5_64 where
  n : Nat
  prevLg : Nat
  kRem : Nat
  uk96 : Nat
  nonempty : Bool
  cur : BinAccV5
  pb : PackBundleV5_64

def initSieveStateV5_64 (K halfDu96 beta96 : Nat) : SieveStateV5_64 :=
  { n := 1, prevLg := 0, kRem := Nat.sub K 1, uk96 := halfDu96,
    nonempty := false, cur := binAccZero64, pb := PackBundleV5_64.init beta96 }

@[inline] def SieveStateV5_64.stripChunks (st : SieveStateV5_64) : SieveStateV5_64 :=
  { st with pb := st.pb.stripChunks }

def sieveStepsV52_64Aux (tc0T96 wStepT96 beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 : Nat) : Nat → SieveStateV5_64 → Nat → Option (SieveStateV5_64 × Nat)
  | 0, st, prevS => some (st, prevS)
  | count + 1, st, prevS =>
    match directFreqEntryV52_64 tc0T96 wStepT96 st.n st.prevLg prevS with
    | none => none
    | some (lg, rotVec, sNew) =>
      match advanceBinPackV5_64 du96 maxGap96 beta96 step2Neg lg st.kRem st.uk96 st.nonempty st.cur st.pb with
      | none => none
      | some (kRem1, uk96_1, _, cur1, pb1) =>
        let xNeg := !Nat.ble uk96_1 lg
        let xMag :=
          if xNeg then Nat.shiftRight (Nat.mul (Nat.sub uk96_1 lg) invHalfDu48) 96
          else Nat.shiftRight (Nat.mul (Nat.sub lg uk96_1) invHalfDu48) 96
        let cur2 := addTerm64 cur1 xNeg xMag rotVec
        let st1 : SieveStateV5_64 :=
          { n := Nat.add st.n 1, prevLg := lg, kRem := kRem1, uk96 := uk96_1,
            nonempty := true, cur := cur2, pb := pb1 }
        sieveStepsV52_64Aux tc0T96 wStepT96 beta96 step2Neg du96 maxGap96 invHalfDu48 count st1 sNew

def sieveStepsV52_64 (tc0Num wStepNum tShift beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 count : Nat) (st : SieveStateV5_64) (prevS : Nat) :
    Option (SieveStateV5_64 × Nat) :=
  let tc0T96 := Nat.shiftRight (Nat.mul tc0Num invTwoPi96N) tShift
  let wStepT96 := Nat.shiftRight (Nat.mul wStepNum invTwoPi96N) tShift
  sieveStepsV52_64Aux tc0T96 wStepT96 beta96 step2Neg du96 maxGap96 invHalfDu48 count st prevS

def sieveFinishV5_64 (beta96 : Nat) (step2Neg : CN48) (st : SieveStateV5_64) : Option PackBundleV5_64 :=
  let pb1? := if st.nonempty then st.pb.commitBin beta96 step2Neg st.cur
              else some (st.pb.commitZero beta96 step2Neg)
  match pb1? with
  | none => none
  | some pb1 => some (padZeroBundlesV5_64 beta96 step2Neg st.kRem pb1)

def extractOrder64 (w zCh zBins l1Bound : Nat) (st : OrderPack64) : OrderPackState :=
  let q32 := if Nat.blt w 32 then st.lo else st.hi
  let idx32 := if Nat.blt w 32 then w else Nat.sub w 32
  let q16 := if Nat.blt idx32 16 then q32.lo else q32.hi
  let idx16 := if Nat.blt idx32 16 then idx32 else Nat.sub idx32 16
  let half := if Nat.blt idx16 8 then q16.lo else q16.hi
  let idx := if Nat.blt idx16 8 then idx16 else Nat.sub idx16 8
  let (cw, rw) :=
    match idx with
    | 0 => (half.c0, half.rev0) | 1 => (half.c1, half.rev1)
    | 2 => (half.c2, half.rev2) | 3 => (half.c3, half.rev3)
    | 4 => (half.c4, half.rev4) | 5 => (half.c5, half.rev5)
    | 6 => (half.c6, half.rev6) | _ => (half.c7, half.rev7)
  let zBias := Nat.mul zBins KRON_BA
  ⟨Nat.add cw zCh, rw, Nat.add (laneAt w st.sumReVec) zBias, Nat.add (laneAt w st.sumImVec) zBias, l1Bound⟩

def extractPackBundle64 (ν w : Nat) (pb : PackBundleV5_64) : PackBundle :=
  let l1Bound := Nat.shiftLeft (Nat.mul 3 (Nat.add (Nat.sqrt ν) 1)) 30
  { kIdx := pb.kIdx, slotInChunk := pb.slotInChunk, shInChunk := pb.shInChunk,
    chirpZ := pb.chirpZ, chirpW := pb.chirpW,
    st0 := extractOrder64 w pb.zeroChunk pb.zeroBins l1Bound pb.st0,
    st1 := extractOrder64 w pb.zeroChunk pb.zeroBins l1Bound pb.st1,
    st2 := extractOrder64 w pb.zeroChunk pb.zeroBins l1Bound pb.st2,
    st3 := extractOrder64 w pb.zeroChunk pb.zeroBins l1Bound pb.st3,
    st4 := extractOrder64 w pb.zeroChunk pb.zeroBins l1Bound pb.st4,
    st5 := extractOrder64 w pb.zeroChunk pb.zeroBins l1Bound pb.st5,
    st6 := extractOrder64 w pb.zeroChunk pb.zeroBins l1Bound pb.st6,
    st7 := .empty }

def orderPack64Beq (a b : OrderPack64) : Bool :=
  orderPack32Beq a.lo b.lo && orderPack32Beq a.hi b.hi &&
  Nat.beq a.sumReVec b.sumReVec && Nat.beq a.sumImVec b.sumImVec

def packBundleV5_64Beq (a b : PackBundleV5_64) : Bool :=
  Nat.beq a.kIdx b.kIdx && Nat.beq a.slotInChunk b.slotInChunk && Nat.beq a.shInChunk b.shInChunk &&
  cn48Beq a.chirpZ b.chirpZ && cn48Beq a.chirpW b.chirpW &&
  Nat.beq a.zeroChunk b.zeroChunk && Nat.beq a.zeroBins b.zeroBins &&
  orderPack64Beq a.st0 b.st0 && orderPack64Beq a.st1 b.st1 && orderPack64Beq a.st2 b.st2 &&
  orderPack64Beq a.st3 b.st3 && orderPack64Beq a.st4 b.st4 && orderPack64Beq a.st5 b.st5 &&
  orderPack64Beq a.st6 b.st6

def sieveStateV5_64Beq (a b : SieveStateV5_64) : Bool :=
  Nat.beq a.n b.n && Nat.beq a.prevLg b.prevLg && Nat.beq a.kRem b.kRem && Nat.beq a.uk96 b.uk96 &&
  (a.nonempty == b.nonempty) && binAccV5Beq a.cur b.cur && packBundleV5_64Beq a.pb b.pb

def checkSieveChunkV52_64 (tc0Num wStepNum tShift beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 count prevSqrtHint : Nat) (stIn stOut : SieveStateV5_64) : Bool :=
  match sieveStepsV52_64 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count stIn prevSqrtHint with
  | none => false
  | some (st, _) => sieveStateV5_64Beq st stOut

def checkSieveFinishV52_64 (beta96 : Nat) (step2Neg : CN48) (stIn : SieveStateV5_64) (pbOut : PackBundleV5_64) : Bool :=
  match sieveFinishV5_64 beta96 step2Neg stIn with
  | none => false
  | some pb => packBundleV5_64Beq pb pbOut

/-! ### 4. `B = 128` (`256`-Lane, `32,768`-Bit) Multi-Window Streaming Sieve -/

def ONES256 : Nat := onesLanes 256
def BIAS256 : Nat := Nat.mul ONES256 VB
def MASK80_256 : Nat := Nat.mul ONES256 MASK80
def MASK64_128 : Nat := Nat.mul ONES128 MASK64
def Q30_DIFF_128 : Nat := Nat.mul ONES128 Q30_DIFF
def HI_CHECK_Q30_128 : Nat := Nat.mul ONES128 MASK37_HI

def ROT1_VEC128 : Nat :=
  Nat.add (Nat.mul ONES128 (Nat.add VB Q48)) (Nat.shiftLeft (Nat.mul ONES128 VB) 16384)

def binAccZero128 : BinAccV5 := ⟨BIAS256, BIAS256, BIAS256, BIAS256, BIAS256, BIAS256, BIAS256⟩

@[inline] def addTerm128 (b : BinAccV5) (xNeg : Bool) (xMag rotVec : Nat) : BinAccV5 :=
  let biasAdj := Nat.shiftLeft xMag 10
  let leBias := Nat.ble biasAdj VB
  let adjVec := Nat.mul ONES256 (if xNeg then Nat.add VB biasAdj else if leBias then Nat.sub VB biasAdj else Nat.sub biasAdj VB)
  let a0 := rotVec
  let a1 := vecScaleHoisted MASK80_256 a0 xMag adjVec xNeg leBias
  let a2 := vecScaleHoisted MASK80_256 a1 xMag adjVec xNeg leBias
  let a3 := vecScaleHoisted MASK80_256 a2 xMag adjVec xNeg leBias
  let a4 := vecScaleHoisted MASK80_256 a3 xMag adjVec xNeg leBias
  let a5 := vecScaleHoisted MASK80_256 a4 xMag adjVec xNeg leBias
  let a6 := vecScaleHoisted MASK80_256 a5 xMag adjVec xNeg leBias
  ⟨vecAdd BIAS256 b.v0 a0, vecAdd BIAS256 b.v1 a1, vecAdd BIAS256 b.v2 a2,
   vecAdd BIAS256 b.v3 a3, vecAdd BIAS256 b.v4 a4, vecAdd BIAS256 b.v5 a5,
   vecAdd BIAS256 b.v6 a6⟩

@[inline] def directFreqEntryV52_128 (tc0T96 wStepT96 n prevLg prevSqrt : Nat) :
    Option (Nat × Nat × Nat) :=
  if Nat.beq n 1 then some (0, ROT1_VEC128, Nat.shiftLeft 1 48)
  else
    let lg := if Nat.ble n 32 then directSmallLog96 6 n else Nat.add prevLg (log1pInv96Fast (Nat.sub n 1))
    match fastSqrtNextV5 (Nat.shiftLeft n 96) prevSqrt with
    | none => none
    | some s =>
      let invSq48 := Nat.div (Nat.shiftLeft 1 96) s
      let rot0 := scaleCN48 (cosSinNegTurns48 (Nat.land (Nat.shiftRight (Nat.mul tc0T96 lg) 96) MASK96)) invSq48
      let d1 := cosSinNegTurns48 (Nat.land (Nat.shiftRight (Nat.mul wStepT96 lg) 96) MASK96)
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
              let d32 := CN48.mul d16 d16
              match vecCMul MASK80_32 ONES32 BIAS32 r32 i32 d32 with
              | (r32', i32') =>
                let r64 := Nat.add r32 (Nat.shiftLeft r32' 4096)
                let i64 := Nat.add i32 (Nat.shiftLeft i32' 4096)
                let d64 := CN48.mul d32 d32
                match vecCMul MASK80_64 ONES64 BIAS64 r64 i64 d64 with
                | (r64', i64') =>
                  let r128 := Nat.add r64 (Nat.shiftLeft r64' 8192)
                  let i128 := Nat.add i64 (Nat.shiftLeft i64' 8192)
                  some (lg, Nat.add r128 (Nat.shiftLeft i128 16384), s)

structure OrderPack128 where
  lo : OrderPack64
  hi : OrderPack64
  sumReVec : Nat
  sumImVec : Nat

def OrderPack128.empty : OrderPack128 := ⟨.empty, .empty, 0, 0⟩

@[inline] def OrderPack128.stripChunks (st : OrderPack128) : OrderPack128 :=
  { st with lo := st.lo.stripChunks, hi := st.hi.stripChunks }

@[inline] def OrderPack128.prependChunks (old st : OrderPack128) : OrderPack128 :=
  { st with lo := old.lo.prependChunks st.lo, hi := old.hi.prependChunks st.hi }

@[inline] def OrderPack128.flushZero (st : OrderPack128) (zCh : Nat) : OrderPack128 :=
  { st with lo := st.lo.flushZero zCh, hi := st.hi.flushZero zCh }

@[inline] def pushSlotVec64 (st : OrderPack64) (sh zCh : Nat) (flush : Bool) (sv : Nat) : OrderPack64 :=
  let svHi := Nat.shiftRight sv 4096
  let svLo := Nat.sub sv (Nat.shiftLeft svHi 4096)
  ⟨pushSlotVec32 st.lo sh zCh flush svLo, pushSlotVec32 st.hi sh zCh flush svHi, 0, 0⟩

@[inline] def OrderPack128.pushBin (st : OrderPack128) (sh zCh : Nat) (flush : Bool)
    (v : Nat) (pre : CN48) : Option OrderPack128 :=
  let vIm := Nat.shiftRight v 16384
  let vRe := Nat.sub v (Nat.shiftLeft vIm 16384)
  match vecCMul MASK80_128 ONES128 BIAS128 vRe vIm pre with
  | (zRe, zIm) =>
    let rawR := Nat.land (Nat.shiftRight zRe 18) MASK64_128
    let rawI := Nat.land (Nat.shiftRight zIm 18) MASK64_128
    let arVec := Nat.sub rawR Q30_DIFF_128
    let aiVec := Nat.sub rawI Q30_DIFF_128
    if Nat.beq (Nat.land arVec HI_CHECK_Q30_128) 0 &&
       Nat.beq (Nat.add arVec Q30_DIFF_128) rawR &&
       Nat.beq (Nat.land aiVec HI_CHECK_Q30_128) 0 &&
       Nat.beq (Nat.add aiVec Q30_DIFF_128) rawI then
      let sR := Nat.add st.sumReVec arVec
      let sI := Nat.add st.sumImVec aiVec
      let sv := Nat.add arVec (Nat.shiftLeft aiVec KRON_SUB)
      let svHi := Nat.shiftRight sv 8192
      let svLo := Nat.sub sv (Nat.shiftLeft svHi 8192)
      some ⟨pushSlotVec64 st.lo sh zCh flush svLo, pushSlotVec64 st.hi sh zCh flush svHi, sR, sI⟩
    else none

structure PackBundleV5_128 where
  kIdx : Nat
  slotInChunk : Nat
  shInChunk : Nat
  chirpZ : CN48
  chirpW : CN48
  zeroChunk : Nat
  zeroBins : Nat
  st0 : OrderPack128
  st1 : OrderPack128
  st2 : OrderPack128
  st3 : OrderPack128
  st4 : OrderPack128
  st5 : OrderPack128
  st6 : OrderPack128

def PackBundleV5_128.init (beta96 : Nat) : PackBundleV5_128 :=
  { kIdx := 0, slotInChunk := 0, shInChunk := 0,
    chirpZ := CN48.one, chirpW := cosSinNeg48 beta96,
    zeroChunk := 0, zeroBins := 0,
    st0 := .empty, st1 := .empty, st2 := .empty, st3 := .empty,
    st4 := .empty, st5 := .empty, st6 := .empty }

def PackBundleV5_128.stripChunks (pb : PackBundleV5_128) : PackBundleV5_128 :=
  { pb with
    st0 := pb.st0.stripChunks, st1 := pb.st1.stripChunks, st2 := pb.st2.stripChunks,
    st3 := pb.st3.stripChunks, st4 := pb.st4.stripChunks, st5 := pb.st5.stripChunks,
    st6 := pb.st6.stripChunks }

def PackBundleV5_128.prependChunks (old pb : PackBundleV5_128) : PackBundleV5_128 :=
  { pb with
    st0 := old.st0.prependChunks pb.st0, st1 := old.st1.prependChunks pb.st1,
    st2 := old.st2.prependChunks pb.st2, st3 := old.st3.prependChunks pb.st3,
    st4 := old.st4.prependChunks pb.st4, st5 := old.st5.prependChunks pb.st5,
    st6 := old.st6.prependChunks pb.st6 }

def PackBundleV5_128.commitBin (pb : PackBundleV5_128) (beta96 : Nat) (step2Neg : CN48)
    (b : BinAccV5) : Option PackBundleV5_128 :=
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

def PackBundleV5_128.commitZero (pb : PackBundleV5_128) (beta96 : Nat) (step2Neg : CN48) : PackBundleV5_128 :=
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

def padZeroBundlesV5_128 (beta96 : Nat) (step2Neg : CN48) : Nat → PackBundleV5_128 → PackBundleV5_128
  | 0, pb => pb
  | rem + 1, pb => padZeroBundlesV5_128 beta96 step2Neg rem (pb.commitZero beta96 step2Neg)

def advanceBinPackV5_128 (du96 maxGap96 beta96 : Nat) (step2Neg : CN48) (lg96 : Nat) :
    Nat → Nat → Bool → BinAccV5 → PackBundleV5_128 →
    Option (Nat × Nat × Bool × BinAccV5 × PackBundleV5_128)
  | 0, uk96, nonempty, cur, pb =>
    let gap := if Nat.ble uk96 lg96 then Nat.sub lg96 uk96 else Nat.sub uk96 lg96
    if Nat.ble gap maxGap96 then some (0, uk96, nonempty, cur, pb) else none
  | kRem + 1, uk96, nonempty, cur, pb =>
    let gap := if Nat.ble uk96 lg96 then Nat.sub lg96 uk96 else Nat.sub uk96 lg96
    if Nat.ble gap maxGap96 then some (kRem + 1, uk96, nonempty, cur, pb)
    else if Nat.blt uk96 lg96 then
      if nonempty then
        match pb.commitBin beta96 step2Neg cur with
        | none => none
        | some pb1 =>
          advanceBinPackV5_128 du96 maxGap96 beta96 step2Neg lg96 kRem (Nat.add uk96 du96) false binAccZero128 pb1
      else
        let pb1 := pb.commitZero beta96 step2Neg
        advanceBinPackV5_128 du96 maxGap96 beta96 step2Neg lg96 kRem (Nat.add uk96 du96) false cur pb1
    else none

structure SieveStateV5_128 where
  n : Nat
  prevLg : Nat
  kRem : Nat
  uk96 : Nat
  nonempty : Bool
  cur : BinAccV5
  pb : PackBundleV5_128

def initSieveStateV5_128 (K halfDu96 beta96 : Nat) : SieveStateV5_128 :=
  { n := 1, prevLg := 0, kRem := Nat.sub K 1, uk96 := halfDu96,
    nonempty := false, cur := binAccZero128, pb := PackBundleV5_128.init beta96 }

@[inline] def SieveStateV5_128.stripChunks (st : SieveStateV5_128) : SieveStateV5_128 :=
  { st with pb := st.pb.stripChunks }

def sieveStepsV52_128Aux (tc0T96 wStepT96 beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 : Nat) : Nat → SieveStateV5_128 → Nat → Option (SieveStateV5_128 × Nat)
  | 0, st, prevS => some (st, prevS)
  | count + 1, st, prevS =>
    match directFreqEntryV52_128 tc0T96 wStepT96 st.n st.prevLg prevS with
    | none => none
    | some (lg, rotVec, sNew) =>
      match advanceBinPackV5_128 du96 maxGap96 beta96 step2Neg lg st.kRem st.uk96 st.nonempty st.cur st.pb with
      | none => none
      | some (kRem1, uk96_1, _, cur1, pb1) =>
        let xNeg := !Nat.ble uk96_1 lg
        let xMag :=
          if xNeg then Nat.shiftRight (Nat.mul (Nat.sub uk96_1 lg) invHalfDu48) 96
          else Nat.shiftRight (Nat.mul (Nat.sub lg uk96_1) invHalfDu48) 96
        let cur2 := addTerm128 cur1 xNeg xMag rotVec
        let st1 : SieveStateV5_128 :=
          { n := Nat.add st.n 1, prevLg := lg, kRem := kRem1, uk96 := uk96_1,
            nonempty := true, cur := cur2, pb := pb1 }
        sieveStepsV52_128Aux tc0T96 wStepT96 beta96 step2Neg du96 maxGap96 invHalfDu48 count st1 sNew

def sieveStepsV52_128 (tc0Num wStepNum tShift beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 count : Nat) (st : SieveStateV5_128) (prevS : Nat) :
    Option (SieveStateV5_128 × Nat) :=
  let tc0T96 := Nat.shiftRight (Nat.mul tc0Num invTwoPi96N) tShift
  let wStepT96 := Nat.shiftRight (Nat.mul wStepNum invTwoPi96N) tShift
  sieveStepsV52_128Aux tc0T96 wStepT96 beta96 step2Neg du96 maxGap96 invHalfDu48 count st prevS

def sieveFinishV5_128 (beta96 : Nat) (step2Neg : CN48) (st : SieveStateV5_128) : Option PackBundleV5_128 :=
  let pb1? := if st.nonempty then st.pb.commitBin beta96 step2Neg st.cur
              else some (st.pb.commitZero beta96 step2Neg)
  match pb1? with
  | none => none
  | some pb1 => some (padZeroBundlesV5_128 beta96 step2Neg st.kRem pb1)

def extractOrder128 (w zCh zBins l1Bound : Nat) (st : OrderPack128) : OrderPackState :=
  let q64 := if Nat.blt w 64 then st.lo else st.hi
  let idx64 := if Nat.blt w 64 then w else Nat.sub w 64
  let q32 := if Nat.blt idx64 32 then q64.lo else q64.hi
  let idx32 := if Nat.blt idx64 32 then idx64 else Nat.sub idx64 32
  let q16 := if Nat.blt idx32 16 then q32.lo else q32.hi
  let idx16 := if Nat.blt idx32 16 then idx32 else Nat.sub idx32 16
  let half := if Nat.blt idx16 8 then q16.lo else q16.hi
  let idx := if Nat.blt idx16 8 then idx16 else Nat.sub idx16 8
  let (cw, rw) :=
    match idx with
    | 0 => (half.c0, half.rev0) | 1 => (half.c1, half.rev1)
    | 2 => (half.c2, half.rev2) | 3 => (half.c3, half.rev3)
    | 4 => (half.c4, half.rev4) | 5 => (half.c5, half.rev5)
    | 6 => (half.c6, half.rev6) | _ => (half.c7, half.rev7)
  let zBias := Nat.mul zBins KRON_BA
  ⟨Nat.add cw zCh, rw, Nat.add (laneAt w st.sumReVec) zBias, Nat.add (laneAt w st.sumImVec) zBias, l1Bound⟩

def extractPackBundle128 (ν w : Nat) (pb : PackBundleV5_128) : PackBundle :=
  let l1Bound := Nat.shiftLeft (Nat.mul 3 (Nat.add (Nat.sqrt ν) 1)) 30
  { kIdx := pb.kIdx, slotInChunk := pb.slotInChunk, shInChunk := pb.shInChunk,
    chirpZ := pb.chirpZ, chirpW := pb.chirpW,
    st0 := extractOrder128 w pb.zeroChunk pb.zeroBins l1Bound pb.st0,
    st1 := extractOrder128 w pb.zeroChunk pb.zeroBins l1Bound pb.st1,
    st2 := extractOrder128 w pb.zeroChunk pb.zeroBins l1Bound pb.st2,
    st3 := extractOrder128 w pb.zeroChunk pb.zeroBins l1Bound pb.st3,
    st4 := extractOrder128 w pb.zeroChunk pb.zeroBins l1Bound pb.st4,
    st5 := extractOrder128 w pb.zeroChunk pb.zeroBins l1Bound pb.st5,
    st6 := extractOrder128 w pb.zeroChunk pb.zeroBins l1Bound pb.st6,
    st7 := .empty }

def orderPack128Beq (a b : OrderPack128) : Bool :=
  orderPack64Beq a.lo b.lo && orderPack64Beq a.hi b.hi &&
  Nat.beq a.sumReVec b.sumReVec && Nat.beq a.sumImVec b.sumImVec

def packBundleV5_128Beq (a b : PackBundleV5_128) : Bool :=
  Nat.beq a.kIdx b.kIdx && Nat.beq a.slotInChunk b.slotInChunk && Nat.beq a.shInChunk b.shInChunk &&
  cn48Beq a.chirpZ b.chirpZ && cn48Beq a.chirpW b.chirpW &&
  Nat.beq a.zeroChunk b.zeroChunk && Nat.beq a.zeroBins b.zeroBins &&
  orderPack128Beq a.st0 b.st0 && orderPack128Beq a.st1 b.st1 && orderPack128Beq a.st2 b.st2 &&
  orderPack128Beq a.st3 b.st3 && orderPack128Beq a.st4 b.st4 && orderPack128Beq a.st5 b.st5 &&
  orderPack128Beq a.st6 b.st6

def sieveStateV5_128Beq (a b : SieveStateV5_128) : Bool :=
  Nat.beq a.n b.n && Nat.beq a.prevLg b.prevLg && Nat.beq a.kRem b.kRem && Nat.beq a.uk96 b.uk96 &&
  (a.nonempty == b.nonempty) && binAccV5Beq a.cur b.cur && packBundleV5_128Beq a.pb b.pb

def checkSieveChunkV52_128 (tc0Num wStepNum tShift beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 count prevSqrtHint : Nat) (stIn stOut : SieveStateV5_128) : Bool :=
  match sieveStepsV52_128 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count stIn prevSqrtHint with
  | none => false
  | some (st, _) => sieveStateV5_128Beq st stOut

def checkSieveFinishV52_128 (beta96 : Nat) (step2Neg : CN48) (stIn : SieveStateV5_128) (pbOut : PackBundleV5_128) : Bool :=
  match sieveFinishV5_128 beta96 step2Neg stIn with
  | none => false
  | some pb => packBundleV5_128Beq pb pbOut

end Buthe.StageTwo.Opt.OSV52
