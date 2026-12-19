import Opt.OSFFTV4Kernel

/-!
# Pure-`Init` v5 Cross-Window Lane-Packed OS-FFT Kernel (`B = 8` & `B = 16` Consecutive Windows)

Exploits two structural invariants at high height (`T = 3.15 × 10^{10}`, `ν = 70,805`, `K = 16,384`,
`M = 32,768`, `R = 7`, where `ν` is constant across `445` consecutive windows of width `W = 1,536`):
1. **Window-independent front-end sharing**: `log n` (`log1pInv96Fast`), `√n` (`fastSqrtNext`),
   `n^{-1/2}`, bin index, local offset `(xNeg, xMag)`, empty-bin `zeroChunk`, `preChirp[k]`, and
   `BluesteinCore` (`pConv`, `wConv`) are computed **ONCE** for all `B` windows.
2. **GMP Lane-Packed SIMD (`128`-bit lanes, `Q48` biased by `VB = 2^58`)**:
   - Computes all `B` window phases `n^{-1/2 - i t_c(w)}` via **`log₂ B` binary-doubling packed
     complex multiplies** from just **2** `cosSinNeg48` calls (`t_c(0)·log n` and `W·log n`).
   - Runs the entire `R = 7` Taylor accumulation `BinAccV5.addTerm` across ALL `2B` real+imag lanes
     simultaneously in **6** `vecScaleS` (`1` GMP `Nat.mul` each) + **7** `vecAdd` calls!
   - Multiplies all `B` windows by `preChirp[k]`, checks all `B` `Q30` range bounds carry/borrow-free
     simultaneously, and forms `slotVec = arVec + (aiVec <<< 88)` (fitting in `125 < 128` bits!)
     in one pass, then extracts standard `PackBundle`s compatible with `checkOSWindowWithCore`!

ZERO Mathlib imports, ZERO `sorry`, ZERO `native_decide`.
-/

namespace Buthe.StageTwo.Opt.OSV5

open Buthe.StageTwo.Opt.OSKernel
open Buthe.StageTwo.Opt.OSChunked
open Buthe.StageTwo.Opt.OSV4

/-! ### 1. `128`-Bit Lane-Packed `Q48` Arithmetic (`VB = 2^58`, Zero-Carry / Zero-Borrow) -/

abbrev LANE_W : Nat := 128
abbrev MASK128 : Nat := 340282366920938463463374607431768211455       -- `2^128 - 1`
abbrev MASK80 : Nat := 1208925819614629174706175                      -- `2^80 - 1`
abbrev MASK64 : Nat := 18446744073709551615                           -- `2^64 - 1`
abbrev MASK37_HI : Nat := Nat.sub MASK128 137438953471                -- `(2^128 - 1) - (2^37 - 1)`
abbrev VB : Nat := 288230376151711744                                 -- `2^58 = 1024 * Q48`
abbrev B48_SUB_VB : Nat := 864691128455135232                         -- `B48 - VB = 3 * 2^58`
abbrev Q30_DIFF : Nat := 1030792151040                                -- `(VB >>> 18) - KRON_BA = 2^40 - 2^36`

def onesLanes (L : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul LANE_W L)) 1) MASK128

-- Precomputed constants for `L ∈ {2, 4, 8, 16, 32}` (evaluated once, NEVER in hot loop!)
def ONES2  : Nat := onesLanes 2
def ONES4  : Nat := onesLanes 4
def ONES8  : Nat := onesLanes 8
def ONES16 : Nat := onesLanes 16
def ONES32 : Nat := onesLanes 32

def BIAS2  : Nat := Nat.mul ONES2 VB
def BIAS4  : Nat := Nat.mul ONES4 VB
def BIAS8  : Nat := Nat.mul ONES8 VB
def BIAS16 : Nat := Nat.mul ONES16 VB
def BIAS32 : Nat := Nat.mul ONES32 VB

def MASK80_2  : Nat := Nat.mul ONES2 MASK80
def MASK80_4  : Nat := Nat.mul ONES4 MASK80
def MASK80_8  : Nat := Nat.mul ONES8 MASK80
def MASK80_16 : Nat := Nat.mul ONES16 MASK80
def MASK80_32 : Nat := Nat.mul ONES32 MASK80

def MASK64_8  : Nat := Nat.mul ONES8 MASK64
def MASK64_16 : Nat := Nat.mul ONES16 MASK64

def Q30_DIFF_8  : Nat := Nat.mul ONES8 Q30_DIFF
def Q30_DIFF_16 : Nat := Nat.mul ONES16 Q30_DIFF

def HI_CHECK_Q30_8  : Nat := Nat.mul ONES8 MASK37_HI
def HI_CHECK_Q30_16 : Nat := Nat.mul ONES16 MASK37_HI

def ROT1_VEC8 : Nat :=
  Nat.add (Nat.mul ONES8 (Nat.add VB Q48)) (Nat.shiftLeft (Nat.mul ONES8 VB) 1024)

def ROT1_VEC16 : Nat :=
  Nat.add (Nat.mul ONES16 (Nat.add VB Q48)) (Nat.shiftLeft (Nat.mul ONES16 VB) 2048)

@[inline] def cnToLane (x : Nat) : Nat := Nat.sub x B48_SUB_VB

@[inline] def laneAt (w vec : Nat) : Nat :=
  Nat.land (Nat.shiftRight vec (Nat.mul LANE_W w)) MASK128

@[inline] def vecAdd (biasL a b : Nat) : Nat :=
  Nat.sub (Nat.add a b) biasL

@[inline] def vecSub (biasL a b : Nat) : Nat :=
  Nat.sub (Nat.add a biasL) b

/-- Scale all `L` lanes simultaneously by signed scalar `(sNeg, sMag)` (`0 ≤ sMag ≤ 2 * Q48`).
    Uses exact identity `(VB * sMag) >>> 48 = sMag <<< 10` (ZERO bias rounding error!). -/
@[inline] def vecScaleS (mask80 onesL a : Nat) (sNeg : Bool) (sMag : Nat) : Nat :=
  let q := Nat.land (Nat.shiftRight (Nat.mul a sMag) 48) mask80
  let biasAdj := Nat.shiftLeft sMag 10
  if sNeg then
    Nat.sub (Nat.mul onesL (Nat.add VB biasAdj)) q
  else if Nat.ble biasAdj VB then
    Nat.add q (Nat.mul onesL (Nat.sub VB biasAdj))
  else
    Nat.sub q (Nat.mul onesL (Nat.sub biasAdj VB))

/-- Karatsuba complex multiply of `L`-lane vector `(vRe, vIm)` by scalar `c : CN48` (`3` vector muls). -/
@[inline] def vecCMul (mask80 onesL biasL vRe vIm : Nat) (c : CN48) : Nat × Nat :=
  let reNeg := Nat.blt c.re B48
  let reMag := if reNeg then Nat.sub B48 c.re else Nat.sub c.re B48
  let imNeg := Nat.blt c.im B48
  let imMag := if imNeg then Nat.sub B48 c.im else Nat.sub c.im B48
  let sSum := n48Add c.re c.im
  let sumNeg := Nat.blt sSum B48
  let sumMag := if sumNeg then Nat.sub B48 sSum else Nat.sub sSum B48
  let p1 := vecScaleS mask80 onesL vRe reNeg reMag
  let p2 := vecScaleS mask80 onesL vIm imNeg imMag
  let p3 := vecScaleS mask80 onesL (vecAdd biasL vRe vIm) sumNeg sumMag
  (vecSub biasL p1 p2, vecSub biasL (vecSub biasL p3 p1) p2)

/-! ### 2. Pure-`Init` Lane-Isolation Soundness Lemmas (Zero Cross-Lane Carry/Borrow) -/

/-- Extract lane `j` (`128`-bit base) from a packed `Nat`. -/
def getLane (j v : Nat) : Nat := (v / 2 ^ (128 * j)) % 2 ^ 128

/-- Adding two lane-packed numbers preserves each lane independently whenever every lane sum `< 2^128`. -/
theorem getLane_add_of_lt {a b : Nat}
    (h : ∀ j, getLane j a + getLane j b < 2 ^ 128) :
    ∀ j, getLane j (a + b) = getLane j a + getLane j b := by
  have hdiv : ∀ k, (a + b) / 2 ^ (128 * k) = a / 2 ^ (128 * k) + b / 2 ^ (128 * k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hpow : 2 ^ (128 * (k + 1)) = 2 ^ (128 * k) * 2 ^ 128 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ih]
      have hk := h k
      unfold getLane at hk
      have hB : 0 < 2 ^ 128 := by decide
      rw [Nat.add_div hB]
      have hif : ¬ (2 ^ 128 ≤ a / 2 ^ (128 * k) % 2 ^ 128 + b / 2 ^ (128 * k) % 2 ^ 128) :=
        Nat.not_le.mpr hk
      simp [hif]
  intro j
  unfold getLane
  rw [hdiv j, Nat.add_mod]
  exact Nat.mod_eq_of_lt (h j)

/-- Multiplying a lane-packed number by scalar `c` preserves each lane whenever `getLane j a * c < 2^128`. -/
theorem getLane_mul_of_lt {a c : Nat}
    (h : ∀ j, getLane j a * c < 2 ^ 128) :
    ∀ j, getLane j (a * c) = getLane j a * c := by
  have hmulSplit : ∀ q : Nat, q * c = (q / 2 ^ 128 * c) * 2 ^ 128 + q % 2 ^ 128 * c := by
    intro q
    have hq : q = (q / 2 ^ 128) * 2 ^ 128 + q % 2 ^ 128 := by
      have := Nat.div_add_mod q (2 ^ 128)
      rw [Nat.mul_comm] at this
      exact this.symm
    calc q * c = ((q / 2 ^ 128) * 2 ^ 128 + q % 2 ^ 128) * c := congrArg (· * c) hq
      _ = (q / 2 ^ 128) * 2 ^ 128 * c + q % 2 ^ 128 * c := Nat.add_mul _ _ _
      _ = (q / 2 ^ 128 * c) * 2 ^ 128 + q % 2 ^ 128 * c := by
        rw [Nat.mul_assoc, Nat.mul_comm (2 ^ 128) c, ← Nat.mul_assoc]
  have hdiv : ∀ k, (a * c) / 2 ^ (128 * k) = (a / 2 ^ (128 * k)) * c := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hpow : 2 ^ (128 * (k + 1)) = 2 ^ (128 * k) * 2 ^ 128 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ih]
      have hB : 0 < 2 ^ 128 := by decide
      have hk : a / 2 ^ (128 * k) % 2 ^ 128 * c < 2 ^ 128 := h k
      rw [hmulSplit (a / 2 ^ (128 * k)), Nat.mul_comm (a / 2 ^ (128 * k) / 2 ^ 128 * c) (2 ^ 128),
        Nat.mul_add_div hB, Nat.div_eq_of_lt hk, Nat.add_zero]
  intro j
  unfold getLane
  rw [hdiv j, hmulSplit (a / 2 ^ (128 * j)), Nat.mul_add_mod_self_right]
  exact Nat.mod_eq_of_lt (h j)

/-- Carry-free subtraction certificate: if `ar + biasDiff = raw` and every lane `j` satisfies
    `getLane j ar + getLane j biasDiff < 2^128`, then every lane satisfies
    `getLane j raw = getLane j ar + getLane j biasDiff` (zero cross-lane borrow!). -/
theorem getLane_sub_cert {ar biasDiff raw : Nat}
    (heq : ar + biasDiff = raw)
    (hlt : ∀ j, getLane j ar + getLane j biasDiff < 2 ^ 128) :
    ∀ j, getLane j raw = getLane j ar + getLane j biasDiff := by
  intro j
  rw [← heq]
  exact getLane_add_of_lt hlt j

/-! ### 3. Shared `BinAccV5` & Binary-Doubling Phase Generators (`B = 8` and `B = 16`) -/

/-- `7`-order packed Taylor accumulator storing all `2B` (`re` + `im`) window lanes in `7` `Nat`s! -/
structure BinAccV5 where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  v5 : Nat
  v6 : Nat

def BinAccV5.zero8 : BinAccV5 := ⟨BIAS16, BIAS16, BIAS16, BIAS16, BIAS16, BIAS16, BIAS16⟩
def BinAccV5.zero16 : BinAccV5 := ⟨BIAS32, BIAS32, BIAS32, BIAS32, BIAS32, BIAS32, BIAS32⟩

/-- Scale all `L` lanes simultaneously using a pre-hoisted `adjVec` (eliminates `5/6` repeated
    `Nat.mul onesL adj` calls inside `BinAccV5.addTerm`!). -/
@[inline] def vecScaleHoisted (mask80 a sMag adjVec : Nat) (sNeg leBias : Bool) : Nat :=
  let q := Nat.land (Nat.shiftRight (Nat.mul a sMag) 48) mask80
  if sNeg then Nat.sub adjVec q
  else if leBias then Nat.add q adjVec
  else Nat.sub q adjVec

@[inline] def BinAccV5.addTerm8 (b : BinAccV5) (xNeg : Bool) (xMag rotVec : Nat) : BinAccV5 :=
  let biasAdj := Nat.shiftLeft xMag 10
  let leBias := Nat.ble biasAdj VB
  let adjVec := Nat.mul ONES16 (if xNeg then Nat.add VB biasAdj else if leBias then Nat.sub VB biasAdj else Nat.sub biasAdj VB)
  let a0 := rotVec
  let a1 := vecScaleHoisted MASK80_16 a0 xMag adjVec xNeg leBias
  let a2 := vecScaleHoisted MASK80_16 a1 xMag adjVec xNeg leBias
  let a3 := vecScaleHoisted MASK80_16 a2 xMag adjVec xNeg leBias
  let a4 := vecScaleHoisted MASK80_16 a3 xMag adjVec xNeg leBias
  let a5 := vecScaleHoisted MASK80_16 a4 xMag adjVec xNeg leBias
  let a6 := vecScaleHoisted MASK80_16 a5 xMag adjVec xNeg leBias
  ⟨vecAdd BIAS16 b.v0 a0, vecAdd BIAS16 b.v1 a1, vecAdd BIAS16 b.v2 a2,
   vecAdd BIAS16 b.v3 a3, vecAdd BIAS16 b.v4 a4, vecAdd BIAS16 b.v5 a5,
   vecAdd BIAS16 b.v6 a6⟩

@[inline] def BinAccV5.addTerm16 (b : BinAccV5) (xNeg : Bool) (xMag rotVec : Nat) : BinAccV5 :=
  let biasAdj := Nat.shiftLeft xMag 10
  let leBias := Nat.ble biasAdj VB
  let adjVec := Nat.mul ONES32 (if xNeg then Nat.add VB biasAdj else if leBias then Nat.sub VB biasAdj else Nat.sub biasAdj VB)
  let a0 := rotVec
  let a1 := vecScaleHoisted MASK80_32 a0 xMag adjVec xNeg leBias
  let a2 := vecScaleHoisted MASK80_32 a1 xMag adjVec xNeg leBias
  let a3 := vecScaleHoisted MASK80_32 a2 xMag adjVec xNeg leBias
  let a4 := vecScaleHoisted MASK80_32 a3 xMag adjVec xNeg leBias
  let a5 := vecScaleHoisted MASK80_32 a4 xMag adjVec xNeg leBias
  let a6 := vecScaleHoisted MASK80_32 a5 xMag adjVec xNeg leBias
  ⟨vecAdd BIAS32 b.v0 a0, vecAdd BIAS32 b.v1 a1, vecAdd BIAS32 b.v2 a2,
   vecAdd BIAS32 b.v3 a3, vecAdd BIAS32 b.v4 a4, vecAdd BIAS32 b.v5 a5,
   vecAdd BIAS32 b.v6 a6⟩

/-- Generate `16`-lane (`8` real + `8` imag) rotation vector for `B = 8` consecutive windows
    using just `2` `cosSinNeg48` calls + `3` binary-doubling steps! -/
@[inline] def directFreqEntryV5_8 (tc0Num wStepNum tShift n prevLg prevSqrt : Nat) :
    Option (Nat × Nat × Nat) :=
  if Nat.beq n 1 then some (0, ROT1_VEC8, Nat.shiftLeft 1 48)
  else
    let lg := if Nat.ble n 32 then directSmallLog96 6 n else Nat.add prevLg (log1pInv96Fast (Nat.sub n 1))
    match fastSqrtNext (Nat.shiftLeft n 96) prevSqrt with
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
          some (lg, Nat.add r8 (Nat.shiftLeft i8 1024), s)

/-- Generate `32`-lane (`16` real + `16` imag) rotation vector for `B = 16` consecutive windows
    using just `2` `cosSinNeg48` calls + `4` binary-doubling steps! -/
@[inline] def directFreqEntryV5_16 (tc0Num wStepNum tShift n prevLg prevSqrt : Nat) :
    Option (Nat × Nat × Nat) :=
  if Nat.beq n 1 then some (0, ROT1_VEC16, Nat.shiftLeft 1 48)
  else
    let lg := if Nat.ble n 32 then directSmallLog96 6 n else Nat.add prevLg (log1pInv96Fast (Nat.sub n 1))
    match fastSqrtNext (Nat.shiftLeft n 96) prevSqrt with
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

/-! ### 4. `B = 8` Multi-Window Streaming Packer, Chunked Sieve & `PackBundle` Extractor -/

structure OrderPack8 where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  c6 : Nat
  c7 : Nat
  rev0 : List Nat
  rev1 : List Nat
  rev2 : List Nat
  rev3 : List Nat
  rev4 : List Nat
  rev5 : List Nat
  rev6 : List Nat
  rev7 : List Nat
  sumReVec : Nat
  sumImVec : Nat

def OrderPack8.empty : OrderPack8 :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, [], [], [], [], [], [], [], [], 0, 0⟩

@[inline] def OrderPack8.stripChunks (st : OrderPack8) : OrderPack8 :=
  { st with rev0 := [], rev1 := [], rev2 := [], rev3 := [], rev4 := [], rev5 := [], rev6 := [], rev7 := [] }

@[inline] def OrderPack8.prependChunks (old st : OrderPack8) : OrderPack8 :=
  { st with
    rev0 := st.rev0 ++ old.rev0, rev1 := st.rev1 ++ old.rev1,
    rev2 := st.rev2 ++ old.rev2, rev3 := st.rev3 ++ old.rev3,
    rev4 := st.rev4 ++ old.rev4, rev5 := st.rev5 ++ old.rev5,
    rev6 := st.rev6 ++ old.rev6, rev7 := st.rev7 ++ old.rev7 }

@[inline] def OrderPack8.flushZero (st : OrderPack8) (zCh : Nat) : OrderPack8 :=
  { st with
    c0 := 0, c1 := 0, c2 := 0, c3 := 0, c4 := 0, c5 := 0, c6 := 0, c7 := 0,
    rev0 := Nat.add st.c0 zCh :: st.rev0, rev1 := Nat.add st.c1 zCh :: st.rev1,
    rev2 := Nat.add st.c2 zCh :: st.rev2, rev3 := Nat.add st.c3 zCh :: st.rev3,
    rev4 := Nat.add st.c4 zCh :: st.rev4, rev5 := Nat.add st.c5 zCh :: st.rev5,
    rev6 := Nat.add st.c6 zCh :: st.rev6, rev7 := Nat.add st.c7 zCh :: st.rev7 }

/-- Multiply all `8` windows' bin value `v` by `pre`, verify all `8` `Q30` range bounds in parallel,
    pack `slotVec = ar + (ai <<< 88)` (`125 < 128` bits/lane!), and update `OrderPack8`. -/
@[inline] def OrderPack8.pushBin (st : OrderPack8) (sh zCh : Nat) (flush : Bool)
    (v : Nat) (pre : CN48) : Option OrderPack8 :=
  let vIm := Nat.shiftRight v 1024
  let vRe := Nat.sub v (Nat.shiftLeft vIm 1024)
  match vecCMul MASK80_8 ONES8 BIAS8 vRe vIm pre with
  | (zRe, zIm) =>
    let rawR := Nat.land (Nat.shiftRight zRe 18) MASK64_8
    let rawI := Nat.land (Nat.shiftRight zIm 18) MASK64_8
    let arVec := Nat.sub rawR Q30_DIFF_8
    let aiVec := Nat.sub rawI Q30_DIFF_8
    if Nat.beq (Nat.land arVec HI_CHECK_Q30_8) 0 &&
       Nat.beq (Nat.add arVec Q30_DIFF_8) rawR &&
       Nat.beq (Nat.land aiVec HI_CHECK_Q30_8) 0 &&
       Nat.beq (Nat.add aiVec Q30_DIFF_8) rawI then
      let sR := Nat.add st.sumReVec arVec
      let sI := Nat.add st.sumImVec aiVec
      let sv0 := Nat.add arVec (Nat.shiftLeft aiVec KRON_SUB)
      let a0 := Nat.land sv0 MASK128; let sv1 := Nat.shiftRight sv0 128
      let a1 := Nat.land sv1 MASK128; let sv2 := Nat.shiftRight sv1 128
      let a2 := Nat.land sv2 MASK128; let sv3 := Nat.shiftRight sv2 128
      let a3 := Nat.land sv3 MASK128; let sv4 := Nat.shiftRight sv3 128
      let a4 := Nat.land sv4 MASK128; let sv5 := Nat.shiftRight sv4 128
      let a5 := Nat.land sv5 MASK128; let sv6 := Nat.shiftRight sv5 128
      let a6 := Nat.land sv6 MASK128; let a7 := Nat.shiftRight sv6 128
      let n0 := Nat.add st.c0 (Nat.shiftLeft a0 sh)
      let n1 := Nat.add st.c1 (Nat.shiftLeft a1 sh)
      let n2 := Nat.add st.c2 (Nat.shiftLeft a2 sh)
      let n3 := Nat.add st.c3 (Nat.shiftLeft a3 sh)
      let n4 := Nat.add st.c4 (Nat.shiftLeft a4 sh)
      let n5 := Nat.add st.c5 (Nat.shiftLeft a5 sh)
      let n6 := Nat.add st.c6 (Nat.shiftLeft a6 sh)
      let n7 := Nat.add st.c7 (Nat.shiftLeft a7 sh)
      if flush then
        some ⟨0, 0, 0, 0, 0, 0, 0, 0,
              Nat.add n0 zCh :: st.rev0, Nat.add n1 zCh :: st.rev1,
              Nat.add n2 zCh :: st.rev2, Nat.add n3 zCh :: st.rev3,
              Nat.add n4 zCh :: st.rev4, Nat.add n5 zCh :: st.rev5,
              Nat.add n6 zCh :: st.rev6, Nat.add n7 zCh :: st.rev7,
              sR, sI⟩
      else
        some ⟨n0, n1, n2, n3, n4, n5, n6, n7,
              st.rev0, st.rev1, st.rev2, st.rev3, st.rev4, st.rev5, st.rev6, st.rev7,
              sR, sI⟩
    else none

structure PackBundleV5_8 where
  kIdx : Nat
  slotInChunk : Nat
  shInChunk : Nat
  chirpZ : CN48
  chirpW : CN48
  zeroChunk : Nat
  zeroBins : Nat
  st0 : OrderPack8
  st1 : OrderPack8
  st2 : OrderPack8
  st3 : OrderPack8
  st4 : OrderPack8
  st5 : OrderPack8
  st6 : OrderPack8

def PackBundleV5_8.init (beta96 : Nat) : PackBundleV5_8 :=
  { kIdx := 0, slotInChunk := 0, shInChunk := 0,
    chirpZ := CN48.one, chirpW := cosSinNeg48 beta96,
    zeroChunk := 0, zeroBins := 0,
    st0 := .empty, st1 := .empty, st2 := .empty, st3 := .empty,
    st4 := .empty, st5 := .empty, st6 := .empty }

def PackBundleV5_8.stripChunks (pb : PackBundleV5_8) : PackBundleV5_8 :=
  { pb with
    st0 := pb.st0.stripChunks, st1 := pb.st1.stripChunks, st2 := pb.st2.stripChunks,
    st3 := pb.st3.stripChunks, st4 := pb.st4.stripChunks, st5 := pb.st5.stripChunks,
    st6 := pb.st6.stripChunks }

def PackBundleV5_8.prependChunks (old pb : PackBundleV5_8) : PackBundleV5_8 :=
  { pb with
    st0 := old.st0.prependChunks pb.st0, st1 := old.st1.prependChunks pb.st1,
    st2 := old.st2.prependChunks pb.st2, st3 := old.st3.prependChunks pb.st3,
    st4 := old.st4.prependChunks pb.st4, st5 := old.st5.prependChunks pb.st5,
    st6 := old.st6.prependChunks pb.st6 }

@[inline] def advanceChirpV5 (kIdx slotInChunk shInChunk : Nat) (chirpZ chirpW : CN48)
    (beta96 : Nat) (step2Neg : CN48) : Nat × Nat × Nat × CN48 × CN48 :=
  let kNext := Nat.add kIdx 1
  let slotNext := Nat.add slotInChunk 1
  if Nat.beq slotNext 64 then
    let zRef := cosSinNeg48 (Nat.mul beta96 (Nat.mul kNext kNext))
    let wRef := cosSinNeg48 (Nat.mul beta96 (Nat.add (Nat.mul 2 kNext) 1))
    (kNext, 0, 0, zRef, wRef)
  else
    (kNext, slotNext, Nat.add shInChunk KRON_SLOT, CN48.mul chirpZ chirpW, CN48.mul chirpW step2Neg)

def PackBundleV5_8.commitBin (pb : PackBundleV5_8) (beta96 : Nat) (step2Neg : CN48)
    (b : BinAccV5) : Option PackBundleV5_8 :=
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

/-- Deferred empty bin: ZERO touches to `st0..st6` for 63 of 64 bins! -/
def PackBundleV5_8.commitZero (pb : PackBundleV5_8) (beta96 : Nat) (step2Neg : CN48) : PackBundleV5_8 :=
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

def padZeroBundlesV5_8 (beta96 : Nat) (step2Neg : CN48) : Nat → PackBundleV5_8 → PackBundleV5_8
  | 0, pb => pb
  | rem + 1, pb => padZeroBundlesV5_8 beta96 step2Neg rem (pb.commitZero beta96 step2Neg)

def advanceBinPackV5_8 (du96 maxGap96 beta96 : Nat) (step2Neg : CN48) (lg96 : Nat) :
    Nat → Nat → Bool → BinAccV5 → PackBundleV5_8 →
      Option (Nat × Nat × Bool × BinAccV5 × PackBundleV5_8)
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
        advanceBinPackV5_8 du96 maxGap96 beta96 step2Neg lg96 kRem (Nat.add uk96 du96) false BinAccV5.zero8 pb'
    else
      let pb' := pb.commitZero beta96 step2Neg
      advanceBinPackV5_8 du96 maxGap96 beta96 step2Neg lg96 kRem (Nat.add uk96 du96) false BinAccV5.zero8 pb'

structure SieveStateV5_8 where
  n : Nat
  prevLg : Nat
  kRem : Nat
  uk96 : Nat
  nonempty : Bool
  cur : BinAccV5
  pb : PackBundleV5_8

def initSieveStateV5_8 (K halfDu96 beta96 : Nat) : SieveStateV5_8 :=
  { n := 1, prevLg := 0, kRem := Nat.sub K 1, uk96 := halfDu96,
    nonempty := false, cur := BinAccV5.zero8, pb := PackBundleV5_8.init beta96 }

@[inline] def SieveStateV5_8.stripChunks (st : SieveStateV5_8) : SieveStateV5_8 :=
  { st with pb := st.pb.stripChunks }

def sieveStepsV5_8 (tc0Num wStepNum tShift beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 : Nat) : Nat → SieveStateV5_8 → Nat → Option (SieveStateV5_8 × Nat)
  | 0, st, prevS => some (st, prevS)
  | count + 1, st, prevS =>
    match directFreqEntryV5_8 tc0Num wStepNum tShift st.n st.prevLg prevS with
    | none => none
    | some (lg, rotVec, sNew) =>
      match advanceBinPackV5_8 du96 maxGap96 beta96 step2Neg lg st.kRem st.uk96 st.nonempty st.cur st.pb with
      | none => none
      | some (kRem1, uk96_1, _, cur1, pb1) =>
        let xNeg := !Nat.ble uk96_1 lg
        let xMag :=
          if xNeg then Nat.shiftRight (Nat.mul (Nat.sub uk96_1 lg) invHalfDu48) 96
          else Nat.shiftRight (Nat.mul (Nat.sub lg uk96_1) invHalfDu48) 96
        let cur2 := cur1.addTerm8 xNeg xMag rotVec
        let st1 : SieveStateV5_8 :=
          { n := Nat.add st.n 1, prevLg := lg, kRem := kRem1, uk96 := uk96_1,
            nonempty := true, cur := cur2, pb := pb1 }
        sieveStepsV5_8 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count st1 sNew

def sieveFinishV5_8 (beta96 : Nat) (step2Neg : CN48) (st : SieveStateV5_8) : Option PackBundleV5_8 :=
  let pb1? := if st.nonempty then st.pb.commitBin beta96 step2Neg st.cur
              else some (st.pb.commitZero beta96 step2Neg)
  match pb1? with
  | none => none
  | some pb1 => some (padZeroBundlesV5_8 beta96 step2Neg st.kRem pb1)

def extractOrder8 (w zCh zBins l1Bound : Nat) (st : OrderPack8) : OrderPackState :=
  let (cw, rw) :=
    match w with
    | 0 => (st.c0, st.rev0) | 1 => (st.c1, st.rev1)
    | 2 => (st.c2, st.rev2) | 3 => (st.c3, st.rev3)
    | 4 => (st.c4, st.rev4) | 5 => (st.c5, st.rev5)
    | 6 => (st.c6, st.rev6) | _ => (st.c7, st.rev7)
  let zBias := Nat.mul zBins KRON_BA
  ⟨Nat.add cw zCh, rw, Nat.add (laneAt w st.sumReVec) zBias, Nat.add (laneAt w st.sumImVec) zBias, l1Bound⟩

/-- Extract standard `PackBundle` for window `w ∈ {0..7}` directly compatible with `checkOSWindowWithCore`!
    Uses conservative universal `L¹` bound `3 * (√ν + 1) * 2^30` (`≥ true l1A` by triangle inequality). -/
def extractPackBundle8 (ν w : Nat) (pb : PackBundleV5_8) : PackBundle :=
  let l1Bound := Nat.shiftLeft (Nat.mul 3 (Nat.add (Nat.sqrt ν) 1)) 30
  { kIdx := pb.kIdx, slotInChunk := pb.slotInChunk, shInChunk := pb.shInChunk,
    chirpZ := pb.chirpZ, chirpW := pb.chirpW,
    st0 := extractOrder8 w pb.zeroChunk pb.zeroBins l1Bound pb.st0,
    st1 := extractOrder8 w pb.zeroChunk pb.zeroBins l1Bound pb.st1,
    st2 := extractOrder8 w pb.zeroChunk pb.zeroBins l1Bound pb.st2,
    st3 := extractOrder8 w pb.zeroChunk pb.zeroBins l1Bound pb.st3,
    st4 := extractOrder8 w pb.zeroChunk pb.zeroBins l1Bound pb.st4,
    st5 := extractOrder8 w pb.zeroChunk pb.zeroBins l1Bound pb.st5,
    st6 := extractOrder8 w pb.zeroChunk pb.zeroBins l1Bound pb.st6,
    st7 := .empty }

/-! ### 5. Fast Pure-`Nat` Boolean Checkers for `B = 8` -/

def binAccV5Beq (a b : BinAccV5) : Bool :=
  Nat.beq a.v0 b.v0 && Nat.beq a.v1 b.v1 && Nat.beq a.v2 b.v2 && Nat.beq a.v3 b.v3 &&
  Nat.beq a.v4 b.v4 && Nat.beq a.v5 b.v5 && Nat.beq a.v6 b.v6

def orderPack8Beq (a b : OrderPack8) : Bool :=
  Nat.beq a.c0 b.c0 && Nat.beq a.c1 b.c1 && Nat.beq a.c2 b.c2 && Nat.beq a.c3 b.c3 &&
  Nat.beq a.c4 b.c4 && Nat.beq a.c5 b.c5 && Nat.beq a.c6 b.c6 && Nat.beq a.c7 b.c7 &&
  listNatBeq a.rev0 b.rev0 && listNatBeq a.rev1 b.rev1 && listNatBeq a.rev2 b.rev2 && listNatBeq a.rev3 b.rev3 &&
  listNatBeq a.rev4 b.rev4 && listNatBeq a.rev5 b.rev5 && listNatBeq a.rev6 b.rev6 && listNatBeq a.rev7 b.rev7 &&
  Nat.beq a.sumReVec b.sumReVec && Nat.beq a.sumImVec b.sumImVec

def packBundleV5_8Beq (a b : PackBundleV5_8) : Bool :=
  Nat.beq a.kIdx b.kIdx && Nat.beq a.slotInChunk b.slotInChunk && Nat.beq a.shInChunk b.shInChunk &&
  cn48Beq a.chirpZ b.chirpZ && cn48Beq a.chirpW b.chirpW &&
  Nat.beq a.zeroChunk b.zeroChunk && Nat.beq a.zeroBins b.zeroBins &&
  orderPack8Beq a.st0 b.st0 && orderPack8Beq a.st1 b.st1 && orderPack8Beq a.st2 b.st2 &&
  orderPack8Beq a.st3 b.st3 && orderPack8Beq a.st4 b.st4 && orderPack8Beq a.st5 b.st5 &&
  orderPack8Beq a.st6 b.st6

def sieveStateV5_8Beq (a b : SieveStateV5_8) : Bool :=
  Nat.beq a.n b.n && Nat.beq a.prevLg b.prevLg && Nat.beq a.kRem b.kRem && Nat.beq a.uk96 b.uk96 &&
  (a.nonempty == b.nonempty) && binAccV5Beq a.cur b.cur && packBundleV5_8Beq a.pb b.pb

def checkSieveChunkV5_8 (tc0Num wStepNum tShift beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 count prevSqrtHint : Nat) (stIn stOut : SieveStateV5_8) : Bool :=
  match sieveStepsV5_8 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count stIn prevSqrtHint with
  | none => false
  | some (st, _) => sieveStateV5_8Beq st stOut

def checkSieveFinishV5_8 (beta96 : Nat) (step2Neg : CN48) (stIn : SieveStateV5_8) (pbOut : PackBundleV5_8) : Bool :=
  match sieveFinishV5_8 beta96 step2Neg stIn with
  | none => false
  | some pb => packBundleV5_8Beq pb pbOut

/-! ### 6. `B = 16` Multi-Window Streaming Packer, Chunked Sieve & `PackBundle` Extractor -/

structure OrderPack16 where
  lo : OrderPack8
  hi : OrderPack8
  sumReVec : Nat
  sumImVec : Nat

def OrderPack16.empty : OrderPack16 := ⟨.empty, .empty, 0, 0⟩

@[inline] def OrderPack16.stripChunks (st : OrderPack16) : OrderPack16 :=
  { st with lo := st.lo.stripChunks, hi := st.hi.stripChunks }

@[inline] def OrderPack16.prependChunks (old st : OrderPack16) : OrderPack16 :=
  { st with lo := old.lo.prependChunks st.lo, hi := old.hi.prependChunks st.hi }

@[inline] def OrderPack16.flushZero (st : OrderPack16) (zCh : Nat) : OrderPack16 :=
  { st with lo := st.lo.flushZero zCh, hi := st.hi.flushZero zCh }

@[inline] def OrderPack8.pushSlotVec8 (st : OrderPack8) (sh zCh : Nat) (flush : Bool) (sv0 : Nat) : OrderPack8 :=
  let a0 := Nat.land sv0 MASK128; let sv1 := Nat.shiftRight sv0 128
  let a1 := Nat.land sv1 MASK128; let sv2 := Nat.shiftRight sv1 128
  let a2 := Nat.land sv2 MASK128; let sv3 := Nat.shiftRight sv2 128
  let a3 := Nat.land sv3 MASK128; let sv4 := Nat.shiftRight sv3 128
  let a4 := Nat.land sv4 MASK128; let sv5 := Nat.shiftRight sv4 128
  let a5 := Nat.land sv5 MASK128; let sv6 := Nat.shiftRight sv5 128
  let a6 := Nat.land sv6 MASK128; let a7 := Nat.shiftRight sv6 128
  let n0 := Nat.add st.c0 (Nat.shiftLeft a0 sh)
  let n1 := Nat.add st.c1 (Nat.shiftLeft a1 sh)
  let n2 := Nat.add st.c2 (Nat.shiftLeft a2 sh)
  let n3 := Nat.add st.c3 (Nat.shiftLeft a3 sh)
  let n4 := Nat.add st.c4 (Nat.shiftLeft a4 sh)
  let n5 := Nat.add st.c5 (Nat.shiftLeft a5 sh)
  let n6 := Nat.add st.c6 (Nat.shiftLeft a6 sh)
  let n7 := Nat.add st.c7 (Nat.shiftLeft a7 sh)
  if flush then
    ⟨0, 0, 0, 0, 0, 0, 0, 0,
     Nat.add n0 zCh :: st.rev0, Nat.add n1 zCh :: st.rev1,
     Nat.add n2 zCh :: st.rev2, Nat.add n3 zCh :: st.rev3,
     Nat.add n4 zCh :: st.rev4, Nat.add n5 zCh :: st.rev5,
     Nat.add n6 zCh :: st.rev6, Nat.add n7 zCh :: st.rev7,
     0, 0⟩
  else
    ⟨n0, n1, n2, n3, n4, n5, n6, n7,
     st.rev0, st.rev1, st.rev2, st.rev3, st.rev4, st.rev5, st.rev6, st.rev7,
     0, 0⟩

@[inline] def OrderPack16.pushBin (st : OrderPack16) (sh zCh : Nat) (flush : Bool)
    (v : Nat) (pre : CN48) : Option OrderPack16 :=
  let vIm := Nat.shiftRight v 2048
  let vRe := Nat.sub v (Nat.shiftLeft vIm 2048)
  match vecCMul MASK80_16 ONES16 BIAS16 vRe vIm pre with
  | (zRe, zIm) =>
    let rawR := Nat.land (Nat.shiftRight zRe 18) MASK64_16
    let rawI := Nat.land (Nat.shiftRight zIm 18) MASK64_16
    let arVec := Nat.sub rawR Q30_DIFF_16
    let aiVec := Nat.sub rawI Q30_DIFF_16
    if Nat.beq (Nat.land arVec HI_CHECK_Q30_16) 0 &&
       Nat.beq (Nat.add arVec Q30_DIFF_16) rawR &&
       Nat.beq (Nat.land aiVec HI_CHECK_Q30_16) 0 &&
       Nat.beq (Nat.add aiVec Q30_DIFF_16) rawI then
      let sR := Nat.add st.sumReVec arVec
      let sI := Nat.add st.sumImVec aiVec
      let sv := Nat.add arVec (Nat.shiftLeft aiVec KRON_SUB)
      let svHi := Nat.shiftRight sv 1024
      let svLo := Nat.sub sv (Nat.shiftLeft svHi 1024)
      some ⟨st.lo.pushSlotVec8 sh zCh flush svLo, st.hi.pushSlotVec8 sh zCh flush svHi, sR, sI⟩
    else none

structure PackBundleV5_16 where
  kIdx : Nat
  slotInChunk : Nat
  shInChunk : Nat
  chirpZ : CN48
  chirpW : CN48
  zeroChunk : Nat
  zeroBins : Nat
  st0 : OrderPack16
  st1 : OrderPack16
  st2 : OrderPack16
  st3 : OrderPack16
  st4 : OrderPack16
  st5 : OrderPack16
  st6 : OrderPack16

def PackBundleV5_16.init (beta96 : Nat) : PackBundleV5_16 :=
  { kIdx := 0, slotInChunk := 0, shInChunk := 0,
    chirpZ := CN48.one, chirpW := cosSinNeg48 beta96,
    zeroChunk := 0, zeroBins := 0,
    st0 := .empty, st1 := .empty, st2 := .empty, st3 := .empty,
    st4 := .empty, st5 := .empty, st6 := .empty }

def PackBundleV5_16.stripChunks (pb : PackBundleV5_16) : PackBundleV5_16 :=
  { pb with
    st0 := pb.st0.stripChunks, st1 := pb.st1.stripChunks, st2 := pb.st2.stripChunks,
    st3 := pb.st3.stripChunks, st4 := pb.st4.stripChunks, st5 := pb.st5.stripChunks,
    st6 := pb.st6.stripChunks }

def PackBundleV5_16.prependChunks (old pb : PackBundleV5_16) : PackBundleV5_16 :=
  { pb with
    st0 := old.st0.prependChunks pb.st0, st1 := old.st1.prependChunks pb.st1,
    st2 := old.st2.prependChunks pb.st2, st3 := old.st3.prependChunks pb.st3,
    st4 := old.st4.prependChunks pb.st4, st5 := old.st5.prependChunks pb.st5,
    st6 := old.st6.prependChunks pb.st6 }

def PackBundleV5_16.commitBin (pb : PackBundleV5_16) (beta96 : Nat) (step2Neg : CN48)
    (b : BinAccV5) : Option PackBundleV5_16 :=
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

def PackBundleV5_16.commitZero (pb : PackBundleV5_16) (beta96 : Nat) (step2Neg : CN48) : PackBundleV5_16 :=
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

def padZeroBundlesV5_16 (beta96 : Nat) (step2Neg : CN48) : Nat → PackBundleV5_16 → PackBundleV5_16
  | 0, pb => pb
  | rem + 1, pb => padZeroBundlesV5_16 beta96 step2Neg rem (pb.commitZero beta96 step2Neg)

def advanceBinPackV5_16 (du96 maxGap96 beta96 : Nat) (step2Neg : CN48) (lg96 : Nat) :
    Nat → Nat → Bool → BinAccV5 → PackBundleV5_16 →
      Option (Nat × Nat × Bool × BinAccV5 × PackBundleV5_16)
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
        advanceBinPackV5_16 du96 maxGap96 beta96 step2Neg lg96 kRem (Nat.add uk96 du96) false BinAccV5.zero16 pb'
    else
      let pb' := pb.commitZero beta96 step2Neg
      advanceBinPackV5_16 du96 maxGap96 beta96 step2Neg lg96 kRem (Nat.add uk96 du96) false BinAccV5.zero16 pb'

structure SieveStateV5_16 where
  n : Nat
  prevLg : Nat
  kRem : Nat
  uk96 : Nat
  nonempty : Bool
  cur : BinAccV5
  pb : PackBundleV5_16

def initSieveStateV5_16 (K halfDu96 beta96 : Nat) : SieveStateV5_16 :=
  { n := 1, prevLg := 0, kRem := Nat.sub K 1, uk96 := halfDu96,
    nonempty := false, cur := BinAccV5.zero16, pb := PackBundleV5_16.init beta96 }

@[inline] def SieveStateV5_16.stripChunks (st : SieveStateV5_16) : SieveStateV5_16 :=
  { st with pb := st.pb.stripChunks }

def sieveStepsV5_16 (tc0Num wStepNum tShift beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 : Nat) : Nat → SieveStateV5_16 → Nat → Option (SieveStateV5_16 × Nat)
  | 0, st, prevS => some (st, prevS)
  | count + 1, st, prevS =>
    match directFreqEntryV5_16 tc0Num wStepNum tShift st.n st.prevLg prevS with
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
        sieveStepsV5_16 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count st1 sNew

def sieveFinishV5_16 (beta96 : Nat) (step2Neg : CN48) (st : SieveStateV5_16) : Option PackBundleV5_16 :=
  let pb1? := if st.nonempty then st.pb.commitBin beta96 step2Neg st.cur
              else some (st.pb.commitZero beta96 step2Neg)
  match pb1? with
  | none => none
  | some pb1 => some (padZeroBundlesV5_16 beta96 step2Neg st.kRem pb1)

def extractOrder16 (w zCh zBins l1Bound : Nat) (st : OrderPack16) : OrderPackState :=
  let half := if Nat.blt w 8 then st.lo else st.hi
  let idx := if Nat.blt w 8 then w else Nat.sub w 8
  let (cw, rw) :=
    match idx with
    | 0 => (half.c0, half.rev0) | 1 => (half.c1, half.rev1)
    | 2 => (half.c2, half.rev2) | 3 => (half.c3, half.rev3)
    | 4 => (half.c4, half.rev4) | 5 => (half.c5, half.rev5)
    | 6 => (half.c6, half.rev6) | _ => (half.c7, half.rev7)
  let zBias := Nat.mul zBins KRON_BA
  ⟨Nat.add cw zCh, rw, Nat.add (laneAt w st.sumReVec) zBias, Nat.add (laneAt w st.sumImVec) zBias, l1Bound⟩

def extractPackBundle16 (ν w : Nat) (pb : PackBundleV5_16) : PackBundle :=
  let l1Bound := Nat.shiftLeft (Nat.mul 3 (Nat.add (Nat.sqrt ν) 1)) 30
  { kIdx := pb.kIdx, slotInChunk := pb.slotInChunk, shInChunk := pb.shInChunk,
    chirpZ := pb.chirpZ, chirpW := pb.chirpW,
    st0 := extractOrder16 w pb.zeroChunk pb.zeroBins l1Bound pb.st0,
    st1 := extractOrder16 w pb.zeroChunk pb.zeroBins l1Bound pb.st1,
    st2 := extractOrder16 w pb.zeroChunk pb.zeroBins l1Bound pb.st2,
    st3 := extractOrder16 w pb.zeroChunk pb.zeroBins l1Bound pb.st3,
    st4 := extractOrder16 w pb.zeroChunk pb.zeroBins l1Bound pb.st4,
    st5 := extractOrder16 w pb.zeroChunk pb.zeroBins l1Bound pb.st5,
    st6 := extractOrder16 w pb.zeroChunk pb.zeroBins l1Bound pb.st6,
    st7 := .empty }

def orderPack16Beq (a b : OrderPack16) : Bool :=
  orderPack8Beq a.lo b.lo && orderPack8Beq a.hi b.hi &&
  Nat.beq a.sumReVec b.sumReVec && Nat.beq a.sumImVec b.sumImVec

def packBundleV5_16Beq (a b : PackBundleV5_16) : Bool :=
  Nat.beq a.kIdx b.kIdx && Nat.beq a.slotInChunk b.slotInChunk && Nat.beq a.shInChunk b.shInChunk &&
  cn48Beq a.chirpZ b.chirpZ && cn48Beq a.chirpW b.chirpW &&
  Nat.beq a.zeroChunk b.zeroChunk && Nat.beq a.zeroBins b.zeroBins &&
  orderPack16Beq a.st0 b.st0 && orderPack16Beq a.st1 b.st1 && orderPack16Beq a.st2 b.st2 &&
  orderPack16Beq a.st3 b.st3 && orderPack16Beq a.st4 b.st4 && orderPack16Beq a.st5 b.st5 &&
  orderPack16Beq a.st6 b.st6

def sieveStateV5_16Beq (a b : SieveStateV5_16) : Bool :=
  Nat.beq a.n b.n && Nat.beq a.prevLg b.prevLg && Nat.beq a.kRem b.kRem && Nat.beq a.uk96 b.uk96 &&
  (a.nonempty == b.nonempty) && binAccV5Beq a.cur b.cur && packBundleV5_16Beq a.pb b.pb

def checkSieveChunkV5_16 (tc0Num wStepNum tShift beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 count prevSqrtHint : Nat) (stIn stOut : SieveStateV5_16) : Bool :=
  match sieveStepsV5_16 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count stIn prevSqrtHint with
  | none => false
  | some (st, _) => sieveStateV5_16Beq st stOut

def checkSieveFinishV5_16 (beta96 : Nat) (step2Neg : CN48) (stIn : SieveStateV5_16) (pbOut : PackBundleV5_16) : Bool :=
  match sieveFinishV5_16 beta96 step2Neg stIn with
  | none => false
  | some pb => packBundleV5_16Beq pb pbOut

end Buthe.StageTwo.Opt.OSV5
