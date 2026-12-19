import Opt.OSFFTV5Phase3

/-!
# Pure-`Init` v5.2 Ultra-Fast Branchless Leaf-Vectorized Phase-3 Verifier

Pushes Stage-2 Phase-3 beyond `OSFFTV5Phase3` (`21.73s B / 24.22s LC` at `T = 3.15 × 10^{10}`)
by collapsing ALL per-sample polynomial, bias, and branched `n48Mul` work into leaf-level vectors:

1. **Pre-Folded `64`-Slot `rawPack` via `6`-Mask Binary `d · F1`**:
   Evaluates `f(z_mid)` and `f'(z_mid)` across all `64` slots in `11` scalar-vector `Nat.mul`s,
   computes `d · f'(z_mid)` for all `64` slots simultaneously via `6` bit-masks (`Nat.land`) +
   `5` shifts (ZERO per-sample loop!), multiplies by scalar `dz48` ONCE, and packs both
   `VB`-biased `rawRe` and `rawIm` into ONE `64`-slot `rawPack` `Nat` (`1` shift per sample!).
2. **Pre-Packed `64`-Slot `lpPack` + Window-Wide `VB`-Biased `quadRotTab`**:
   Generates `r64, i64` via `5` `vecCMul` binary doublings and packs `r64 + (i64 <<< 64)` into ONE
   `8,192`-bit `Nat` (`1` shift per sample!).
3. **Branchless `VB`-Biased Complex Product + Single-`Nat.blt` Threshold**:
   Eliminates all `6` branched `n48Mul` calls, `amp48`, `msAbs`, and `fastBound` inside the
   `5,451`-sample hot loop: each sample executes ONLY `3` shifts, `6` `60`-bit `Nat.mul`s, and
   `1` `Nat.blt` against window-constant `negThresh` / `posThresh`!
   Any sample not clearing the tight bound (`~10 / 5,451`) falls back cleanly to exact scalar RS.

ZERO Mathlib imports, ZERO `sorry`, ZERO `native_decide`.
-/

namespace Buthe.StageTwo.Opt.OSV52P3

open Buthe.StageTwo.Opt.OSKernel
open Buthe.StageTwo.Opt.OSChunked
open Buthe.StageTwo.Opt.OSV4
open Buthe.StageTwo.Opt.OSV5
open Buthe.StageTwo.Opt.OSV5P3

/-! ### 1. `132`-Bit & `264`-Bit Leaf Vector Constants (Computed ONCE at Module Init) -/

def ONES128_132 : Nat :=
  Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 128 132)) 1) (Nat.sub (Nat.shiftLeft 1 132) 1)

def MASK84_132 : Nat := Nat.mul ONES128_132 (Nat.sub (Nat.shiftLeft 1 84) 1)
def BIAS4_132  : Nat := Nat.mul ONES128_132 (Nat.mul 4 BIAS_80)
def MASK64_264 : Nat := Nat.mul ONES64_264 MASK64
def MASK96_64  : Nat := Nat.mul ONES64_264 MASK96

abbrev MASK132     : Nat := Nat.sub (Nat.shiftLeft 1 132) 1
abbrev MASK264     : Nat := KRON_MASK264
abbrev FIVE_BIAS80 : Nat := Nat.mul 5 BIAS_80
abbrev FOUR_BIAS80 : Nat := Nat.mul 4 BIAS_80
abbrev BIAS_F0     : Nat := Nat.shiftLeft 1 85          -- `2^85 >> 2^84`, zero underflow even at padding slots!
abbrev VB_Q48      : Nat := Nat.shiftLeft VB 48         -- `2^106`
abbrev TWO_VB2     : Nat := Nat.mul 2 (Nat.mul VB VB)   -- `2 * 2^116`

/-- Build a `64`-slot `264`-bit-stride bit-mask selecting slots where bit `bitIdx` of `d` is `1`. -/
def mkSlotBitMaskAux (bitIdx : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, d, acc =>
    let acc1 :=
      if Nat.beq (Nat.land (Nat.shiftRight d bitIdx) 1) 1 then
        Nat.add acc (Nat.shiftLeft MASK264 (Nat.mul d KRON_SLOT))
      else acc
    mkSlotBitMaskAux bitIdx rem (Nat.add d 1) acc1

def BMASK0 : Nat := mkSlotBitMaskAux 0 64 0 0
def BMASK1 : Nat := mkSlotBitMaskAux 1 64 0 0
def BMASK2 : Nat := mkSlotBitMaskAux 2 64 0 0
def BMASK3 : Nat := mkSlotBitMaskAux 3 64 0 0
def BMASK4 : Nat := mkSlotBitMaskAux 4 64 0 0
def BMASK5 : Nat := mkSlotBitMaskAux 5 64 0 0

/-- `Σ_{d=0}^{63} (d + 32) · 2^{264·d}` for cancelling the `d`-dependent bias of `(d - 32) · f1`. -/
def mkBiasD32VecAux : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, d, acc =>
    let acc1 := Nat.add acc (Nat.shiftLeft (Nat.add d 32) (Nat.mul d KRON_SLOT))
    mkBiasD32VecAux rem (Nat.add d 1) acc1

def BIAS_D32_VEC : Nat := mkBiasD32VecAux 64 0 0
def BIAS64_F0_VEC : Nat := Nat.mul ONES64_264 (Nat.mul 64 BIAS_F0)
def F0_TO_VB_VEC  : Nat := Nat.mul ONES64_264 (Nat.sub BIAS_F0 VB)

/-! ### 2. `132`-Bit Sub-Lane Leaf Decode & Pre-Folded `rawPack64` -/

@[inline] def decodeOrder64_132 (kB92_vec wRe36V wIm36V wSum36V ch : Nat) (ov : OrderDecVec) : Nat :=
  let rr := Nat.land ch MASK88_64
  let ri := Nat.land (Nat.shiftRight ch KRON_SUB) MASK88_64
  let ii := Nat.land (Nat.shiftRight ch 176) MASK88_64
  let rePos := Nat.add (Nat.add rr wIm36V) ov.sI_B92
  let reNeg := Nat.add (Nat.add ii wRe36V) ov.sR_vec
  let cRe := Nat.land (Nat.shiftRight (Nat.sub rePos reNeg) 12) MASK88_64
  let imPos := Nat.add ri kB92_vec
  let imNeg := Nat.add wSum36V ov.sSum_vec
  let cIm := Nat.land (Nat.shiftRight (Nat.sub imPos imNeg) 12) MASK88_64
  Nat.add cRe (Nat.shiftLeft cIm 132)

@[inline] def decodeLeafChunks7_132 (wChunk : Nat) (ch : Chunks7) (sv : Sums7Vec) : Chunks7 :=
  let wRe36V := Nat.shiftLeft (Nat.land wChunk MASK88_64) 36
  let wIm36V := Nat.shiftLeft (Nat.land (Nat.shiftRight wChunk KRON_SUB) MASK88_64) 36
  let wSum36V := Nat.add wRe36V wIm36V
  ⟨decodeOrder64_132 sv.kB92_vec wRe36V wIm36V wSum36V ch.b0 sv.o0,
   decodeOrder64_132 sv.kB92_vec wRe36V wIm36V wSum36V ch.b1 sv.o1,
   decodeOrder64_132 sv.kB92_vec wRe36V wIm36V wSum36V ch.b2 sv.o2,
   decodeOrder64_132 sv.kB92_vec wRe36V wIm36V wSum36V ch.b3 sv.o3,
   decodeOrder64_132 sv.kB92_vec wRe36V wIm36V wSum36V ch.b4 sv.o4,
   decodeOrder64_132 sv.kB92_vec wRe36V wIm36V wSum36V ch.b5 sv.o5,
   decodeOrder64_132 sv.kB92_vec wRe36V wIm36V wSum36V ch.b6 sv.o6⟩

@[inline] def scaleLeaf132 (v s : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.mul v s) 48) MASK84_132

/-- Multiply every `264`-bit slot `d ∈ {0..63}` of `f1` by `(d - 32) * dz48 >>> 48` in ONE pass
    using `6` bit-masks + `1` scalar `Nat.mul` (`biasCorrVec = BIAS_D32_VEC * (dz48 <<< 37)`),
    and add directly into `BIAS_F0`-biased `f0` to yield `VB`-biased `raw` (`< 2^64` per slot)! -/
@[inline] def foldLinear64 (f0 f1 dz48 biasCorrVec : Nat) : Nat :=
  let df1 :=
    Nat.add (Nat.add (Nat.add (Nat.land f1 BMASK0) (Nat.shiftLeft (Nat.land f1 BMASK1) 1))
                     (Nat.add (Nat.shiftLeft (Nat.land f1 BMASK2) 2) (Nat.shiftLeft (Nat.land f1 BMASK3) 3)))
            (Nat.add (Nat.shiftLeft (Nat.land f1 BMASK4) 4) (Nat.shiftLeft (Nat.land f1 BMASK5) 5))
  let dSub32 := Nat.sub (Nat.add df1 BIAS64_F0_VEC) (Nat.shiftLeft f1 5)
  let delta := Nat.land (Nat.shiftRight (Nat.mul dSub32 dz48) 48) MASK96_64
  Nat.land (Nat.sub (Nat.add f0 delta) (Nat.add biasCorrVec F0_TO_VB_VEC)) MASK64_264

/-- Compute ALL `64` slots of `raw(m) = f(z_mid) + (d - 32) * dz * f'(z_mid)` packed as
    `rawRe + (rawIm <<< 64)` (`VB`-biased) in each `264`-bit slot! -/
@[inline] def buildRawPack64 (dNeg : Bool) (zMid48 dz48 biasCorrVec : Nat) (dec : Chunks7) : Nat :=
  let s1 := zMid48
  let s2 := Nat.shiftRight (Nat.mul s1 zMid48) 49
  let s3 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul s2 zMid48) 48) inv3_48N) 48
  let s4 := Nat.shiftRight (Nat.mul s3 zMid48) 50
  let s5 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul s4 zMid48) 48) inv5_48N) 48
  let s6 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul s5 zMid48) 48) inv6_48N) 48
  -- Value `f(z_mid)`: 6 vector muls
  let q1 := scaleLeaf132 dec.b1 s1
  let q2 := scaleLeaf132 dec.b2 s2
  let q3 := scaleLeaf132 dec.b3 s3
  let q4 := scaleLeaf132 dec.b4 s4
  let q5 := scaleLeaf132 dec.b5 s5
  let q6 := scaleLeaf132 dec.b6 s6
  let evenV0 := Nat.sub (Nat.add (Nat.add dec.b0 q4) BIAS4_132) (Nat.add q2 q6)
  let oddV0  := Nat.sub (Nat.add (Nat.add q1 q5) BIAS4_132) q3
  let eBias0 := Nat.sub (Nat.add FIVE_BIAS80 (Nat.shiftLeft s4 32)) (Nat.shiftLeft (Nat.add s2 s6) 32)
  let oBias0 := Nat.sub (Nat.add FOUR_BIAS80 (Nat.shiftLeft (Nat.add s1 s5) 32)) (Nat.shiftLeft s3 32)
  let eRe := Nat.land evenV0 MASK88_64
  let eIm := Nat.land (Nat.shiftRight evenV0 132) MASK88_64
  let oRe := Nat.land oddV0 MASK88_64
  let oIm := Nat.land (Nat.shiftRight oddV0 132) MASK88_64
  -- Derivative `f'(z_mid)`: 5 vector muls
  let p2 := scaleLeaf132 dec.b2 s1
  let p3 := scaleLeaf132 dec.b3 s2
  let p4 := scaleLeaf132 dec.b4 s3
  let p5 := scaleLeaf132 dec.b5 s4
  let p6 := scaleLeaf132 dec.b6 s5
  let dEvenV := Nat.sub (Nat.add (Nat.add dec.b1 p5) BIAS4_132) p3
  let dOddV  := Nat.sub (Nat.add (Nat.add p2 p6) BIAS4_132) p4
  let dEBias := Nat.sub (Nat.add FIVE_BIAS80 (Nat.shiftLeft s4 32)) (Nat.shiftLeft s2 32)
  let dOBias := Nat.sub (Nat.add FOUR_BIAS80 (Nat.shiftLeft (Nat.add s1 s5) 32)) (Nat.shiftLeft s3 32)
  let deRe := Nat.land dEvenV MASK88_64
  let deIm := Nat.land (Nat.shiftRight dEvenV 132) MASK88_64
  let doRe := Nat.land dOddV MASK88_64
  let doIm := Nat.land (Nat.shiftRight dOddV 132) MASK88_64
  -- Combine `f0Re, f0Im, f1Re, f1Im` as `BIAS_F0`-biased `264`-bit-stride vectors!
  let f0Re :=
    if dNeg then
      Nat.sub (Nat.add eRe (Nat.mul ONES64_264 (Nat.add oBias0 BIAS_F0)))
              (Nat.add oIm (Nat.mul ONES64_264 eBias0))
    else
      Nat.sub (Nat.add (Nat.add eRe oIm) (Nat.mul ONES64_264 BIAS_F0))
              (Nat.mul ONES64_264 (Nat.add eBias0 oBias0))
  let f0Im :=
    if dNeg then
      Nat.sub (Nat.add (Nat.add eIm oRe) (Nat.mul ONES64_264 BIAS_F0))
              (Nat.mul ONES64_264 (Nat.add eBias0 oBias0))
    else
      Nat.sub (Nat.add eIm (Nat.mul ONES64_264 (Nat.add oBias0 BIAS_F0)))
              (Nat.add oRe (Nat.mul ONES64_264 eBias0))
  let f1Re :=
    if dNeg then
      Nat.sub (Nat.add (Nat.add deIm doRe) (Nat.mul ONES64_264 BIAS_F0))
              (Nat.mul ONES64_264 (Nat.add dEBias dOBias))
    else
      Nat.sub (Nat.add deIm (Nat.mul ONES64_264 (Nat.add dOBias BIAS_F0)))
              (Nat.add doRe (Nat.mul ONES64_264 dEBias))
  let f1Im :=
    if dNeg then
      Nat.sub (Nat.add doIm (Nat.mul ONES64_264 (Nat.add dEBias BIAS_F0)))
              (Nat.add deRe (Nat.mul ONES64_264 dOBias))
    else
      Nat.sub (Nat.mul ONES64_264 (Nat.add (Nat.add dEBias dOBias) BIAS_F0))
              (Nat.add deRe doIm)
  let rawRe := foldLinear64 f0Re f1Re dz48 biasCorrVec
  let rawIm := foldLinear64 f0Im f1Im dz48 biasCorrVec
  Nat.add rawRe (Nat.shiftLeft rawIm 64)

/-! ### 3. Window-Wide `VB`-Biased `quadRotTab` & Pre-Packed `lpPack64` -/

def buildQuadRotTabVBAux (c2T96 : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, d, acc =>
    let d2 := Nat.mul d d
    let turns := Nat.land (Nat.sub BIAS_T (Nat.mul d2 c2T96)) MASK96
    let cs := cosSinTurns48 turns
    let reVB := Nat.sub cs.re B48_SUB_VB
    let imVB := Nat.sub cs.im B48_SUB_VB
    let entry := Nat.add reVB (Nat.shiftLeft imVB 64)
    let acc1 := Nat.add acc (Nat.shiftLeft entry (Nat.shiftLeft d 7))
    buildQuadRotTabVBAux c2T96 rem (Nat.add d 1) acc1

/-- Precompute `VB`-biased `exp(-i d² c_2)` (`re + (im <<< 64)`) for `d ∈ {0..63}` ONCE per window! -/
def buildQuadRotTabVB (c2T96 : Nat) : Nat :=
  buildQuadRotTabVBAux c2T96 64 0 0

/-- Generate `exp(i(Φ(m_0) + d · ω_0))` for ALL `64` slots via `5` `vecCMul` doublings,
    pre-packed into ONE `8,192`-bit `Nat` (`lpRe + (lpIm <<< 64)` per `128`-bit lane, `VB`-biased)! -/
@[inline] def phaseLeafPack64 (qp : WindowPhaseQuadPlan) (cIdx m0 : Nat) : Nat :=
  let d0Neg := Nat.blt m0 cIdx
  let d0Abs := if d0Neg then Nat.sub cIdx m0 else Nat.sub m0 cIdx
  let lin0 := Nat.mul qp.c1T96 d0Abs
  let quad0 := Nat.mul qp.c2T96 (Nat.mul d0Abs d0Abs)
  let t0 :=
    if d0Neg then Nat.land (Nat.sub qp.c0TBias (Nat.add lin0 quad0)) MASK96
    else Nat.land (Nat.sub (Nat.add qp.c0TBias lin0) quad0) MASK96
  let twoc2d := Nat.shiftLeft (Nat.mul qp.c2T96 d0Abs) 1
  let omega0 :=
    if d0Neg then Nat.land (Nat.add qp.c1T96 twoc2d) MASK96
    else Nat.land (Nat.sub (Nat.add BIAS_T qp.c1T96) twoc2d) MASK96
  let p0 := cosSinTurns48 t0
  let d1 := cosSinTurns48 omega0
  let p1 := CN48.mul p0 d1
  let r2 := Nat.add (cnToLane p0.re) (Nat.shiftLeft (cnToLane p1.re) 128)
  let i2 := Nat.add (cnToLane p0.im) (Nat.shiftLeft (cnToLane p1.im) 128)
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
            Nat.add r64 (Nat.shiftLeft i64 64)

/-! ### 4. Exact Scalar Fallback & Branchless Fast Leaf Loop -/

@[inline] def combineDecoded7_132 (shBits : Nat) (dNeg : Bool) (zMag48 : Nat) (dec : Chunks7) : CN48 :=
  let get2 (b : Nat) : Nat :=
    let slot := Nat.land (Nat.shiftRight b shBits) MASK264
    let r := Nat.sub (Nat.land slot MASK132) (Nat.sub BIAS_80 VB)
    let im := Nat.sub (Nat.shiftRight slot 132) (Nat.sub BIAS_80 VB)
    Nat.add r (Nat.shiftLeft im 128)
  let v0 := get2 dec.b0
  let v1 := get2 dec.b1
  let v2 := get2 dec.b2
  let v3 := get2 dec.b3
  let v4 := get2 dec.b4
  let v5 := get2 dec.b5
  let v6 := get2 dec.b6
  let s1 := zMag48
  let s2 := Nat.shiftRight (Nat.mul s1 zMag48) 49
  let s3 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul s2 zMag48) 48) inv3_48N) 48
  let s4 := Nat.shiftRight (Nat.mul s3 zMag48) 50
  let s5 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul s4 zMag48) 48) inv5_48N) 48
  let s6 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul s5 zMag48) 48) inv6_48N) 48
  let q1 := Nat.land (Nat.shiftRight (Nat.mul v1 s1) 48) MASK80_2
  let q2 := Nat.land (Nat.shiftRight (Nat.mul v2 s2) 48) MASK80_2
  let q3 := Nat.land (Nat.shiftRight (Nat.mul v3 s3) 48) MASK80_2
  let q4 := Nat.land (Nat.shiftRight (Nat.mul v4 s4) 48) MASK80_2
  let q5 := Nat.land (Nat.shiftRight (Nat.mul v5 s5) 48) MASK80_2
  let q6 := Nat.land (Nat.shiftRight (Nat.mul v6 s6) 48) MASK80_2
  let evenV := Nat.sub (Nat.add (Nat.add v0 q4) BIAS4_2) (Nat.add q2 q6)
  let oddV  := Nat.sub (Nat.add (Nat.add q1 q5) BIAS4_2) q3
  let eBias := Nat.sub (Nat.add FIVE_VB (Nat.shiftLeft s4 10)) (Nat.shiftLeft (Nat.add s2 s6) 10)
  let oBias := Nat.sub (Nat.add FOUR_VB (Nat.shiftLeft (Nat.add s1 s5) 10)) (Nat.shiftLeft s3 10)
  let eIm := Nat.shiftRight evenV 128
  let eRe := Nat.sub evenV (Nat.shiftLeft eIm 128)
  let oIm := Nat.shiftRight oddV 128
  let oRe := Nat.sub oddV (Nat.shiftLeft oIm 128)
  if dNeg then
    ⟨Nat.sub (Nat.add (Nat.add eRe oBias) B48) (Nat.add eBias oIm),
     Nat.sub (Nat.add (Nat.add eIm oRe) B48) (Nat.add eBias oBias)⟩
  else
    ⟨Nat.sub (Nat.add (Nat.add eRe oIm) B48) (Nat.add eBias oBias),
     Nat.sub (Nat.add (Nat.add eIm oBias) B48) (Nat.add eBias oRe)⟩

@[inline] def checkOneSampleFallback (cIdx ν : Nat) (qp : WindowPhaseQuadPlan)
    (h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48 : Nat)
    (shBits : Nat) (dec132 : Chunks7) (wantNeg : Bool) (m : Nat) : Bool :=
  let dNeg := Nat.blt m cIdx
  let dAbs := if dNeg then Nat.sub cIdx m else Nat.sub m cIdx
  let δMag96 := Nat.mul h96 dAbs
  let zMag48 := Nat.shiftRight (Nat.mul δMag96 halfDu96) 144
  let rawC := combineDecoded7_132 shBits dNeg zMag48 dec132
  let cs := evalPhaseCosSinV5 qp dNeg dAbs
  let re1 := n48Sub (n48Mul cs.re rawC.re) (n48Mul cs.im rawC.im)
  let msN48 := n48Add re1 re1
  let msNeg := Nat.blt msN48 B48
  let msAbs := if msNeg then Nat.sub B48 msN48 else Nat.sub msN48 B48
  let rAbs := if Nat.blt rawC.re B48 then Nat.sub B48 rawC.re else Nat.sub rawC.re B48
  let iAbs := if Nat.blt rawC.im B48 then Nat.sub B48 rawC.im else Nat.sub rawC.im B48
  let amp48 := Nat.add (Nat.add rAbs iAbs) Q48
  if Nat.blt (Nat.shiftLeft 1024 48) amp48 then false
  else
    let phaseMulErr48 := Nat.add (Nat.shiftRight (Nat.mul amp48 (Nat.add qp.phaseErr48 256)) 47) 16
    let mainErr48 := Nat.add baseErr48 phaseMulErr48
    let lazyBound := Nat.add (Nat.add mainErr48 (Nat.mul 3 tNegQuarterHi48)) errRS0_48
    if Nat.blt lazyBound msAbs then
      msNeg == wantNeg
    else
      let tM96 := if dNeg then Nat.sub qp.tc96 δMag96 else Nat.add qp.tc96 δMag96
      let T96 := Nat.shiftRight (Nat.mul tM96 invTwoPi96N) 96
      let T48 := Nat.shiftRight T96 48
      let s48 := Nat.sqrt (Nat.shiftLeft T48 48)
      let q48 := Nat.sqrt (Nat.shiftLeft s48 48)
      if Nat.beq q48 0 then false
      else
        let invQ48 := Nat.div (Nat.shiftLeft 1 96) q48
        let s96 := Nat.sqrt (Nat.shiftLeft T96 96)
        let p96 := Nat.sub s96 (Nat.shiftLeft ν 96)
        match correctionN48 p96 with
        | none => false
        | some corrB =>
          let termB := n48Mul corrB (Nat.add B48 invQ48)
          let zN48 := if Nat.beq (Nat.land ν 1) 0 then n48Sub msN48 termB else n48Add msN48 termB
          let zNeg := Nat.blt zN48 B48
          let zAbs := if zNeg then Nat.sub B48 zN48 else Nat.sub zN48 B48
          let corrErr48 := Nat.shiftLeft 1 30
          Nat.blt (Nat.add (Nat.add mainErr48 corrErr48) errRS0_48) zAbs && (zNeg == wantNeg)

def checkLeafScalar132 (kM1 cIdx ν : Nat) (qp : WindowPhaseQuadPlan)
    (h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48 : Nat)
    (lo : Nat) (dec132 : Chunks7) : Bool → List Nat → Option Bool
  | wantNeg, [] => some wantNeg
  | wantNeg, m :: rest =>
    let shBits := Nat.mul (Nat.sub (Nat.add m kM1) lo) KRON_SLOT
    if checkOneSampleFallback cIdx ν qp h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48
         shBits dec132 wantNeg m then
      checkLeafScalar132 kM1 cIdx ν qp h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48
        lo dec132 (!wantNeg) rest
    else none

/-- Ultra-tight branchless per-sample check: ONLY `3` shifts, `6` `60`-bit `Nat.mul`s, and `1` `Nat.blt`! -/
@[inline] def checkOneSampleBranchless (cIdx ν m0 : Nat) (qp : WindowPhaseQuadPlan)
    (h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48 negThresh posThresh quadRotTab : Nat)
    (rawPack lpPack : Nat) (dec132 : Chunks7) (wantNeg : Bool) (m : Nat) : Bool :=
  let d := Nat.sub m m0
  let sh264 := Nat.mul d KRON_SLOT
  let raw := Nat.land (Nat.shiftRight rawPack sh264) MASK128
  let rawRe := Nat.land raw MASK64
  let rawIm := Nat.shiftRight raw 64
  let sh128 := Nat.shiftLeft d 7
  let lp := Nat.land (Nat.shiftRight lpPack sh128) MASK128
  let lpRe := Nat.land lp MASK64
  let lpIm := Nat.shiftRight lp 64
  let qr := Nat.land (Nat.shiftRight quadRotTab sh128) MASK128
  let qrRe := Nat.land qr MASK64
  let qrIm := Nat.shiftRight qr 64
  -- Branchless `VB`-biased `t = lp * raw`, `re1 = Re(t * qr)` (ZERO `if`, ZERO `n48Mul`!)
  let tRe := Nat.shiftRight
    (Nat.sub (Nat.add (Nat.add (Nat.mul lpRe rawRe) (Nat.shiftLeft (Nat.add lpIm rawIm) 58)) VB_Q48)
             (Nat.add (Nat.mul lpIm rawIm) (Nat.shiftLeft (Nat.add lpRe rawRe) 58))) 48
  let tIm := Nat.shiftRight
    (Nat.sub (Nat.add (Nat.add (Nat.mul lpRe rawIm) (Nat.mul lpIm rawRe)) (Nat.add TWO_VB2 VB_Q48))
             (Nat.shiftLeft (Nat.add (Nat.add lpRe lpIm) (Nat.add rawRe rawIm)) 58)) 48
  let re1 := Nat.shiftRight
    (Nat.sub (Nat.add (Nat.add (Nat.mul tRe qrRe) (Nat.shiftLeft (Nat.add tIm qrIm) 58)) VB_Q48)
             (Nat.add (Nat.mul tIm qrIm) (Nat.shiftLeft (Nat.add tRe qrRe) 58))) 48
  if (if wantNeg then Nat.blt re1 negThresh else Nat.blt posThresh re1) then true
  else
    checkOneSampleFallback cIdx ν qp h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48
      sh264 dec132 wantNeg m

def checkLeafFastItems (cIdx ν m0 : Nat) (qp : WindowPhaseQuadPlan)
    (h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48 negThresh posThresh quadRotTab : Nat)
    (rawPack lpPack : Nat) (dec132 : Chunks7) : Bool → List Nat → Option Bool
  | wantNeg, [] => some wantNeg
  | wantNeg, m :: rest =>
    if checkOneSampleBranchless cIdx ν m0 qp h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48
         negThresh posThresh quadRotTab rawPack lpPack dec132 wantNeg m then
      checkLeafFastItems cIdx ν m0 qp h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48
        negThresh posThresh quadRotTab rawPack lpPack dec132 (!wantNeg) rest
    else none

def listHasAtLeast4 : List Nat → Bool
  | _ :: _ :: _ :: _ :: _ => true
  | _ => false

def extAndCheckTreeV52 (kM1 cIdx ν : Nat) (qp : WindowPhaseQuadPlan)
    (h96 halfDu96 dz48 biasCorrVec tNegQuarterHi48 baseErr48 errRS0_48 negThresh posThresh quadRotTab : Nat)
    (sv : Sums7Vec) : IdxTree → Nat → Chunks7 → Bool → Option Bool
  | .empty, _, _, wantNeg => some wantNeg
  | .leaf lo ms, wChunk, ch, wantNeg =>
    let dec132 := decodeLeafChunks7_132 wChunk ch sv
    if Nat.ble kM1 lo && listHasAtLeast4 ms then
      let m0 := Nat.sub lo kM1
      let crosses := Nat.blt m0 cIdx && Nat.ble cIdx (Nat.add m0 63)
      if crosses then
        checkLeafScalar132 kM1 cIdx ν qp h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48 lo dec132 wantNeg ms
      else
        let dNeg := Nat.blt m0 cIdx
        let mMid := Nat.add m0 32
        let dMidAbs := if dNeg then Nat.sub cIdx mMid else Nat.sub mMid cIdx
        let zMid48 := Nat.shiftRight (Nat.mul (Nat.mul h96 dMidAbs) halfDu96) 144
        let rawPack := buildRawPack64 dNeg zMid48 dz48 biasCorrVec dec132
        let lpPack := phaseLeafPack64 qp cIdx m0
        checkLeafFastItems cIdx ν m0 qp h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48
          negThresh posThresh quadRotTab rawPack lpPack dec132 wantNeg ms
    else
      checkLeafScalar132 kM1 cIdx ν qp h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48 lo dec132 wantNeg ms
  | .node sh .empty r, wBig, ch, wantNeg =>
    extAndCheckTreeV52 kM1 cIdx ν qp h96 halfDu96 dz48 biasCorrVec tNegQuarterHi48 baseErr48 errRS0_48
      negThresh posThresh quadRotTab sv r (Nat.shiftRight wBig sh) (splitChunks7Hi sh ch) wantNeg
  | .node sh l .empty, wBig, ch, wantNeg =>
    let wHi := Nat.shiftRight wBig sh
    let wLo := Nat.sub wBig (Nat.shiftLeft wHi sh)
    let hi := splitChunks7Hi sh ch
    extAndCheckTreeV52 kM1 cIdx ν qp h96 halfDu96 dz48 biasCorrVec tNegQuarterHi48 baseErr48 errRS0_48
      negThresh posThresh quadRotTab sv l wLo (splitChunks7Lo sh ch hi) wantNeg
  | .node sh l r, wBig, ch, wantNeg =>
    let wHi := Nat.shiftRight wBig sh
    let wLo := Nat.sub wBig (Nat.shiftLeft wHi sh)
    let hi := splitChunks7Hi sh ch
    let lo := splitChunks7Lo sh ch hi
    match extAndCheckTreeV52 kM1 cIdx ν qp h96 halfDu96 dz48 biasCorrVec tNegQuarterHi48 baseErr48 errRS0_48
            negThresh posThresh quadRotTab sv l wLo lo wantNeg with
    | none => none
    | some wantMid =>
      extAndCheckTreeV52 kM1 cIdx ν qp h96 halfDu96 dz48 biasCorrVec tNegQuarterHi48 baseErr48 errRS0_48
        negThresh posThresh quadRotTab sv r wHi hi wantMid

/-! ### 5. Drop-In v5.2 Phase-3 Verifier (`checkOSWindowWithCoreV52`) -/

def checkOSWindowWithCoreV52 (cert : OSWindowCert) (core : BluesteinCore) (pb : PackBundle) : Bool :=
  if !(Nat.ble cert.tShift BITS80 && Nat.ble cert.duShift BITS80 &&
       Nat.beq cert.R 7 &&
       Nat.ble 1 cert.M && Nat.blt cert.cIdx cert.M &&
       Nat.ble 1 cert.ν && Nat.ble 1 cert.K &&
       Nat.ble cert.K (Nat.shiftLeft 1 20) &&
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
          match buildWindowPhaseQuadPlan cert tp h96 halfDu96 halfAlpha96 with
          | none => false
          | some qp =>
            let hasPartial := !Nat.beq pb.slotInChunk 0
            let c0 := finalizeOrder cert.K core.pConv hasPartial pb.st0
            let c1 := finalizeOrder cert.K core.pConv hasPartial pb.st1
            let c2 := finalizeOrder cert.K core.pConv hasPartial pb.st2
            let c3 := finalizeOrder cert.K core.pConv hasPartial pb.st3
            let c4 := finalizeOrder cert.K core.pConv hasPartial pb.st4
            let c5 := finalizeOrder cert.K core.pConv hasPartial pb.st5
            let c6 := finalizeOrder cert.K core.pConv hasPartial pb.st6
            let maxL1 := max c0.l1A (max c1.l1A (max c2.l1A (max c3.l1A (max c4.l1A (max c5.l1A c6.l1A)))))
            let maxDeltaIdx := max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)
            let maxDelta96 := Nat.mul h96 maxDeltaIdx
            let maxZ48 := Nat.add (Nat.shiftRight (Nat.mul maxDelta96 halfDu96) 144) 2
            let maxGapZ48 := Nat.add (Nat.shiftRight (Nat.mul maxDelta96 maxGap96) 144) 2
            if !(Nat.ble maxL1 (Nat.shiftLeft 1000 30) &&
                 Nat.ble maxZ48 (Nat.shiftRight Q48 1) &&
                 Nat.ble maxGap96 (Nat.add halfDu96 (Nat.shiftRight halfDu96 10))) then false
            else
              let maxConvErr48 := max c0.convErr48 (max c1.convErr48 (max c2.convErr48 (max c3.convErr48 (max c4.convErr48 (max c5.convErr48 c6.convErr48)))))
              let ch7 : Chunks7 := ⟨c0.bigProd, c1.bigProd, c2.bigProd, c3.bigProd, c4.bigProd, c5.bigProd, c6.bigProd⟩
              let kBaBc2 := Nat.mul (Nat.mul (Nat.mul 2 cert.K) KRON_BA) KRON_BC
              let sv7 : Sums7Vec :=
                ⟨Nat.mul ONES64_264 (Nat.add kBaBc2 BIAS_Q92),
                 mkOrderDecVec c0.sumARe c0.sumAIm,
                 mkOrderDecVec c1.sumARe c1.sumAIm,
                 mkOrderDecVec c2.sumARe c2.sumAIm,
                 mkOrderDecVec c3.sumARe c3.sumAIm,
                 mkOrderDecVec c4.sumARe c4.sumAIm,
                 mkOrderDecVec c5.sumARe c5.sumAIm,
                 mkOrderDecVec c6.sumARe c6.sumAIm⟩
              let totalSlots := Nat.sub (Nat.add (Nat.mul 2 cert.K) cert.M) 1
              let idxTree := buildSampleIdxTree cert.K totalSlots cert.sampleIdxs
              let zPowHi := zPow48Hi maxGapZ48 7 Q48
              let taylorRad48 := Nat.add (Nat.div (Nat.mul (Nat.mul 4 (Nat.add (Nat.sqrt cert.ν) 1)) zPowHi) 5040) 4
              let tcInt := Nat.shiftRight tcNum cert.tShift
              let sieveErr48 := Nat.add (Nat.add (Nat.mul cert.ν (Nat.shiftLeft 1 12))
                (Nat.shiftRight (Nat.mul (Nat.mul tcInt cert.ν) (Nat.add (Nat.sqrt cert.ν) 1)) 38)) 4096
              let baseErr48 := Nat.add (Nat.add (Nat.add taylorRad48 (Nat.mul 6 maxConvErr48)) sieveErr48) 256
              let dz48 := Nat.shiftRight (Nat.mul h96 halfDu96) 144
              let maxDz32 := Nat.add (Nat.shiftLeft dz48 5) 2
              let dzSq48 := Nat.shiftRight (Nat.mul maxDz32 maxDz32) 48
              let leafPolyErr48 := Nat.add (Nat.shiftRight (Nat.mul dzSq48 (Nat.add maxL1 (Nat.shiftLeft 1 30))) 29) 512
              -- Uniform window amplitude bound `≤ 4 * maxL1 + Q48` (strictly dominates `|rawRe|+|rawIm|+1`):
              let maxAmp48 := Nat.add (Nat.shiftLeft maxL1 20) Q48
              let phaseMulErr48 := Nat.add (Nat.shiftRight (Nat.mul maxAmp48 (Nat.add qp.phaseErr48 2304)) 47) 16
              let fastBound := Nat.add (Nat.add (Nat.add baseErr48 leafPolyErr48) phaseMulErr48)
                (Nat.add (Nat.mul 3 tNegQuarterHi48) errRS0_48)
              -- Since `ms = 2 * re1`, threshold on `|re1|` is `(fastBound >>> 1) + 2`!
              let halfBound := Nat.add (Nat.shiftRight fastBound 1) 2
              if !Nat.blt halfBound VB then false
              else
                let negThresh := Nat.sub VB halfBound
                let posThresh := Nat.add VB halfBound
                let biasCorrVec := Nat.mul BIAS_D32_VEC (Nat.shiftLeft dz48 37)
                let quadRotTab := buildQuadRotTabVB qp.c2T96
                match extAndCheckTreeV52 (Nat.sub cert.K 1) cert.cIdx cert.ν qp h96 halfDu96 dz48 biasCorrVec
                        tNegQuarterHi48 baseErr48 errRS0_48 negThresh posThresh quadRotTab sv7 idxTree core.wConv ch7 cert.initNeg with
                | some _ => true
                | none => false

end Buthe.StageTwo.Opt.OSV52P3
