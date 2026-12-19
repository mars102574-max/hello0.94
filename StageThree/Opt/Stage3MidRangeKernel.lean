import Opt.OSFFTKernel

/-!
# Pure-`Init` GMP Bitmask Block Sieve Kernel for Mid-Range `Buthe.PsiBoundOn 10000 N` (`Opt/Stage3MidRangeKernel.lean`)

Zero Mathlib imports! Every hot loop uses ONLY C++ GMP-accelerated `Nat` primitives
(`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.shiftLeft`, `Nat.shiftRight`,
`Nat.land`, `Nat.lor`, `Nat.ble`, `Nat.blt`) with pure structural
recursion and strict `match`-based state threading (ZERO `WellFounded.fix`, ZERO `Int`,
ZERO unshared `.1`/`.2` projections on function calls, ZERO `sorry`, ZERO `native_decide`).

## Algorithm Overview
1. **Geometric-Series Odd-Multiple GMP Bitmask Sieve (`oddMultMaskSeg`)**:
   For each odd prime `d ≤ √N` and each `65,536`-integer segment (`32,768` odd bits = `4 KB` `Nat`),
   ALL odd multiples of `d` in the segment (`≥ d²`) are marked in **ONE GMP division**
   `((1 <<< (cnt * d)) - 1) / ((1 <<< d) - 1)` followed by ONE shift and ONE `Nat.lor`.
2. **Unboxed 32-Bit SWAR Popcount (`pop32`, `popPow2`)**:
   Counts primes across an entire block `(B, B + W]` (`W ∈ {16, 32, 64, 128, 256, 512}`) in O(1)
   unboxed 62-bit scalar operations — ZERO per-integer loop.
3. **Binary Tree Mask Splitting (`walkTree`)**:
   Splits each `32,768`-bit segment mask recursively in half down to block leaves (`O(M log M)` bits
   copied total, ZERO `O(M²)` bit-shifting).
4. **Decoupled Higher Prime Powers (`p^k`, `k ≥ 2`)**:
   All primes `p ≤ INIT_LIM = 4096` are initialized once with Q96 → Q40 logs (`OSKernel.log1pInv96`),
   giving exact `[psiLo(4096), psiHi(4096)]`, the sieve prime list `oddPrimes`, and the tiny sorted
   list of ALL higher prime powers `p^k ∈ (4096, N]`.
5. **Q40 4-Term Sound Interval Log Step (`logStep40`) + Monotone Block Check (`stepLeaf`)**:
   For every block `(B, B + W]` (`B ≥ 10000`), verifies `psiHi(B+W) ≤ B + 47/50 √B` and
   `(B+W) - 47/50 √(B+W) ≤ psiLo(B)`, which unconditionally proves `Buthe.PsiBoundOn B (B + W)`
   for ALL real `x ∈ (B, B + W]` in ONE comparison per block.
-/

namespace Buthe.Opt.Stage3MidRangeKernel

open Buthe.StageTwo.Opt.OSKernel

set_option maxRecDepth 262144
set_option maxHeartbeats 0

/-! ### 1. Core Constants & Unboxed 32-Bit SWAR Popcount -/

abbrev Q40N     : Nat := 1099511627776  -- `2^40`
abbrev SEG_EXP  : Nat := 15             -- `2^15 = 32,768` odd bits per segment
abbrev SEG_BITS : Nat := 32768          -- `2^15`
abbrev SEG_W    : Nat := 65536          -- `2^16` integers per segment
abbrev INIT_LIM : Nat := 4096           -- `2^12`, supports up to `4096^2 = 16,777,216`

/-- Unboxed 32-bit SWAR popcount (all intermediates `< 2^53`, zero GMP heap allocation). -/
@[inline] def pop32 (w : Nat) : Nat :=
  let w0 := Nat.land w 4294967295
  let w1 := Nat.add (Nat.land w0 1431655765) (Nat.land (Nat.shiftRight w0 1) 1431655765)
  let w2 := Nat.add (Nat.land w1 858993459) (Nat.land (Nat.shiftRight w1 2) 858993459)
  let w3 := Nat.land (Nat.add w2 (Nat.shiftRight w2 4)) 252645135
  Nat.land (Nat.shiftRight (Nat.mul w3 16843009) 24) 63

/-- Exact popcount of the low `2^e` bits of `w` (`e = 3..8` covers `W = 16..512`). -/
def popPow2 : Nat → Nat → Nat
  | 0, w => Nat.land w 1
  | n + 1, w =>
    if Nat.ble n 4 then
      let bits := Nat.shiftLeft 1 (Nat.add n 1)
      pop32 (Nat.land w (Nat.sub (Nat.shiftLeft 1 bits) 1))
    else
      let half := Nat.shiftLeft 1 n
      let mask := Nat.sub (Nat.shiftLeft 1 half) 1
      Nat.add (popPow2 n (Nat.land w mask)) (popPow2 n (Nat.shiftRight w half))

/-! ### 2. Geometric-Series GMP Bitmask Sieve (`oddMultMaskSeg`) -/

/-- Exact bitmask of odd multiples of odd `d ≥ 3` in `[segStart + 1, segStart + 2*mBits - 1]`
    that satisfy `n ≥ d * d`, computed in ONE GMP division. -/
@[inline] def oddMultMaskSeg (segStart mBits d : Nat) : Nat :=
  if Nat.blt d 3 || Nat.beq (Nat.land d 1) 0 || Nat.beq mBits 0 then 0
  else
    let d2 := Nat.mul d d
    let s1 := Nat.add segStart 1
    let minVal := if Nat.ble d2 s1 then s1 else d2
    let q0 := Nat.div (Nat.add minVal (Nat.sub d 1)) d
    let q := if Nat.beq (Nat.land q0 1) 0 then Nat.add q0 1 else q0
    let firstOdd := Nat.mul q d
    let j0 := Nat.shiftRight (Nat.sub firstOdd s1) 1
    if Nat.ble mBits j0 then 0
    else
      let cnt := Nat.add (Nat.div (Nat.sub (Nat.sub mBits 1) j0) d) 1
      let geo := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul cnt d)) 1)
                         (Nat.sub (Nat.shiftLeft 1 d) 1)
      Nat.shiftLeft geo j0

/-- OR `oddMultMaskSeg` over a list of odd primes `ds`. -/
def buildSegCompMask (segStart mBits : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | d :: ds, acc => buildSegCompMask segStart mBits ds (Nat.lor acc (oddMultMaskSeg segStart mBits d))

/-- Build complete odd composite mask on `[1, 2*mBits - 1]` using all odd divisors `3, 5, ..., 3 + 2*(rem-1)`. -/
def buildAllOddMaskAux (mBits : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, d, acc =>
    buildAllOddMaskAux mBits rem (Nat.add d 2) (Nat.lor acc (oddMultMaskSeg 0 mBits d))

/-- Complete odd composite mask on `[1, 4095]` (`2048` odd bits; `31` odd divisors `3..63`, `65^2 = 4225 > 4096`). -/
def smallCompMask4096 : Nat := buildAllOddMaskAux 2048 31 3 0

/-! ### 3. Q40 Sound Interval Log Step & Pure-`Nat` Small-Range Initialization (`n = 2 .. 4096`) -/

structure LogPair where
  lo : Nat
  hi : Nat

/-- Sound Q40 interval step for `log(B + W) = log(B) + log(1 + W / B)` via
    `u - u^2/2 + u^3/3 - u^4/4 ≤ log(1 + u) ≤ u - u^2/2 + u^3/3` (`u ≥ 0`). -/
@[inline] def logStep40 (lgLo lgHi B W : Nat) : LogPair :=
  let uLo := Nat.div (Nat.shiftLeft W 40) B
  let uHi := Nat.add uLo 1
  let u2Lo := Nat.shiftRight (Nat.mul uLo uLo) 40
  let u2Hi := Nat.add (Nat.shiftRight (Nat.mul uHi uHi) 40) 1
  let u3Lo := Nat.shiftRight (Nat.mul u2Lo uLo) 40
  let u3Hi := Nat.add (Nat.shiftRight (Nat.mul u2Hi uHi) 40) 1
  let u4Hi := Nat.add (Nat.shiftRight (Nat.mul u2Hi u2Hi) 40) 1
  let dLoPos := Nat.add uLo (Nat.div u3Lo 3)
  let dLoNeg := Nat.add (Nat.shiftRight (Nat.add u2Hi 1) 1) (Nat.shiftRight (Nat.add u4Hi 3) 2)
  let lgLo' := Nat.sub (Nat.add lgLo dLoPos) dLoNeg
  let lgHi' := Nat.sub (Nat.add (Nat.add lgHi uHi) (Nat.div (Nat.add u3Hi 2) 3)) (Nat.shiftRight u2Lo 1)
  ⟨lgLo', lgHi'⟩

/-- Exact Q96 log for small integers `1 ≤ n ≤ 32` using `OSKernel.log2_96..log31_96`. -/
def smallLog96 : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if Nat.ble n 1 then 0
    else if Nat.beq (Nat.land n 1) 0 then Nat.add log2_96 (smallLog96 fuel (Nat.shiftRight n 1))
    else if Nat.beq (Nat.mod n 3) 0 then Nat.add log3_96 (smallLog96 fuel (Nat.div n 3))
    else if Nat.beq (Nat.mod n 5) 0 then Nat.add log5_96 (smallLog96 fuel (Nat.div n 5))
    else if Nat.beq (Nat.mod n 7) 0 then Nat.add log7_96 (smallLog96 fuel (Nat.div n 7))
    else if Nat.beq (Nat.mod n 11) 0 then Nat.add log11_96 (smallLog96 fuel (Nat.div n 11))
    else if Nat.beq (Nat.mod n 13) 0 then Nat.add log13_96 (smallLog96 fuel (Nat.div n 13))
    else if Nat.beq (Nat.mod n 17) 0 then Nat.add log17_96 (smallLog96 fuel (Nat.div n 17))
    else if Nat.beq (Nat.mod n 19) 0 then Nat.add log19_96 (smallLog96 fuel (Nat.div n 19))
    else if Nat.beq (Nat.mod n 23) 0 then Nat.add log23_96 (smallLog96 fuel (Nat.div n 23))
    else if Nat.beq (Nat.mod n 29) 0 then Nat.add log29_96 (smallLog96 fuel (Nat.div n 29))
    else if Nat.beq (Nat.mod n 31) 0 then Nat.add log31_96 (smallLog96 fuel (Nat.div n 31))
    else 0

@[inline] def nextLog40 (n lgLo lgHi : Nat) : LogPair :=
  if Nat.ble n 32 then
    let lg96 := smallLog96 6 n
    ⟨Nat.shiftRight (Nat.sub lg96 6) 56, Nat.add (Nat.shiftRight (Nat.add lg96 6) 56) 1⟩
  else
    logStep40 lgLo lgHi (Nat.sub n 1) 1

structure PPEntry where
  pk   : Nat
  lgLo : Nat
  lgHi : Nat

/-- Insertion into a higher prime-power list sorted by `pk`. -/
def insertPP (item : PPEntry) : List PPEntry → List PPEntry
  | [] => [item]
  | hd :: tl =>
    if Nat.ble item.pk hd.pk then item :: hd :: tl
    else hd :: insertPP item tl

structure PowRes where
  psiLo : Nat
  psiHi : Nat
  pp    : List PPEntry

/-- Walk powers `pk = p, p^2, p^3, ... ≤ maxN` (fuel `25` suffices up to `2^25 > 3.3 × 10^7`).
    Adds `pk ≤ initLim` directly to `(psiLo, psiHi)` and inserts `initLim < pk ≤ maxN` into `pp`. -/
def addPowersAux (p lgLo lgHi initLim maxN : Nat) :
    Nat → Nat → Nat → Nat → List PPEntry → PowRes
  | 0, _, psiLo, psiHi, pp => ⟨psiLo, psiHi, pp⟩
  | fuel + 1, pk, psiLo, psiHi, pp =>
    if Nat.blt maxN pk then ⟨psiLo, psiHi, pp⟩
    else if Nat.ble pk initLim then
      addPowersAux p lgLo lgHi initLim maxN fuel (Nat.mul pk p)
        (Nat.add psiLo lgLo) (Nat.add psiHi lgHi) pp
    else
      addPowersAux p lgLo lgHi initLim maxN fuel (Nat.mul pk p)
        psiLo psiHi (insertPP ⟨pk, lgLo, lgHi⟩ pp)

structure InitState where
  psiLo     : Nat
  psiHi     : Nat
  lgLo      : Nat
  lgHi      : Nat
  oddPrimes : List Nat
  pp        : List PPEntry

def initSmallAux (compMask initLim maxN powFuel : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → List Nat → List PPEntry → InitState
  | 0, _, lgLo, lgHi, psiLo, psiHi, ops, pp =>
    ⟨psiLo, psiHi, lgLo, lgHi, ops, pp⟩
  | rem + 1, n, prevLo, prevHi, psiLo, psiHi, ops, pp =>
    match nextLog40 n prevLo prevHi with
    | ⟨lgLo, lgHi⟩ =>
      -- Force `lgLo, lgHi` strictly so zero deep call-by-name thunk chain accumulates
      if !(Nat.ble lgLo lgHi) then
        ⟨0, 0, 0, 0, [], []⟩
      else
        let isP :=
          if Nat.beq n 2 then true
          else if Nat.beq (Nat.land n 1) 0 then false
          else Nat.beq (Nat.land (Nat.shiftRight compMask (Nat.shiftRight n 1)) 1) 0
        if isP then
          match addPowersAux n lgLo lgHi initLim maxN powFuel n psiLo psiHi pp with
          | ⟨psiLo', psiHi', pp'⟩ =>
            let ops' := if Nat.ble 3 n && Nat.ble (Nat.mul n n) maxN then n :: ops else ops
            initSmallAux compMask initLim maxN powFuel rem (Nat.add n 1) lgLo lgHi psiLo' psiHi' ops' pp'
        else
          initSmallAux compMask initLim maxN powFuel rem (Nat.add n 1) lgLo lgHi psiLo psiHi ops pp

def initSmall4096 (maxN : Nat) : InitState :=
  initSmallAux smallCompMask4096 INIT_LIM maxN 25 (Nat.sub INIT_LIM 1) 2 0 0 0 0 [] []

/-! ### 4. Leaf Checker & Binary Tree Segment Walker -/

structure PopPPRes where
  pp    : List PPEntry
  psiLo : Nat
  psiHi : Nat

/-- Pop all higher prime powers `e` with `e.pk ≤ hi` from sorted `pp` and accumulate bounds. -/
def popPPUpTo (hi : Nat) : List PPEntry → Nat → Nat → PopPPRes
  | [], lo, hiAcc => ⟨[], lo, hiAcc⟩
  | e :: rest, lo, hiAcc =>
    if Nat.ble e.pk hi then popPPUpTo hi rest (Nat.add lo e.lgLo) (Nat.add hiAcc e.lgHi)
    else ⟨e :: rest, lo, hiAcc⟩

structure WalkState where
  psiLo : Nat
  psiHi : Nat
  lgLo  : Nat
  lgHi  : Nat
  pp    : List PPEntry
  ok    : Bool

/-- Process one block `(B, B + W]` where `W = 2^(leafExp + 1)`.
    Uses strict `match` destructuring + `Nat.ble` forcing so EVERY state field evaluates ONCE
    to a concrete GMP `Nat` literal at every leaf (zero exponential thunking!). -/
def stepLeaf (initLim checkFrom leafExp B compBits : Nat) (st : WalkState) : WalkState :=
  match st with
  | ⟨psiLo, psiHi, lgLo, lgHi, pp, ok⟩ =>
    if !ok then ⟨psiLo, psiHi, lgLo, lgHi, pp, false⟩
    else if Nat.blt B initLim then ⟨psiLo, psiHi, lgLo, lgHi, pp, true⟩
    else
      let nBits := Nat.shiftLeft 1 leafExp
      let W := Nat.shiftLeft nBits 1
      let B' := Nat.add B W
      let allOnes := Nat.sub (Nat.shiftLeft 1 nBits) 1
      let primeBits := Nat.sub allOnes (Nat.land compBits allOnes)
      let c := popPow2 leafExp primeBits
      match logStep40 lgLo lgHi B W with
      | ⟨lgLo', lgHi'⟩ =>
        match popPPUpTo B' pp (Nat.add psiLo (Nat.mul c lgLo)) (Nat.add psiHi (Nat.mul c lgHi')) with
        | ⟨pp', psiLo', psiHi'⟩ =>
          -- Strictly force all 4 Nat accumulators at every leaf (always true since Lo ≤ Hi)
          let strictOk := Nat.ble psiLo' psiHi' && Nat.ble lgLo' lgHi'
          if !strictOk then ⟨psiLo', psiHi', lgLo', lgHi', pp', false⟩
          else if Nat.blt B checkFrom then ⟨psiLo', psiHi', lgLo', lgHi', pp', true⟩
          else
            let dUp := Nat.sub psiHi' (Nat.shiftLeft B 40)
            let dDn := Nat.sub (Nat.shiftLeft B' 40) psiLo
            let okUp := Nat.ble (Nat.mul 2500 (Nat.mul dUp dUp))
                                (Nat.mul 2209 (Nat.shiftLeft B 80))
            let okDn := Nat.ble (Nat.mul 2500 (Nat.mul dDn dDn))
                                (Nat.mul 2209 (Nat.shiftLeft B' 80))
            ⟨psiLo', psiHi', lgLo', lgHi', pp', okUp && okDn⟩

/-- Recursively split a `2^(leafExp + d)`-odd-bit composite mask into `2^d` leaves of `2^leafExp` odd bits. -/
def walkTree (initLim checkFrom leafExp : Nat) : Nat → Nat → Nat → WalkState → WalkState
  | 0, B, compBits, st => stepLeaf initLim checkFrom leafExp B compBits st
  | d + 1, B, compBits, st =>
    match st with
    | ⟨psiLo, psiHi, lgLo, lgHi, pp, false⟩ => ⟨psiLo, psiHi, lgLo, lgHi, pp, false⟩
    | ⟨psiLo, psiHi, lgLo, lgHi, pp, true⟩ =>
      let halfBits := Nat.shiftLeft 1 (Nat.add leafExp d)
      let halfW := Nat.shiftLeft halfBits 1
      let maskLo := Nat.sub (Nat.shiftLeft 1 halfBits) 1
      walkTree initLim checkFrom leafExp d (Nat.add B halfW) (Nat.shiftRight compBits halfBits)
        (walkTree initLim checkFrom leafExp d B (Nat.land compBits maskLo)
          ⟨psiLo, psiHi, lgLo, lgHi, pp, true⟩)

/-- Adaptive block-width exponent `leafExp` for segment `segIdx` (`segStart = segIdx * 65536`).
    `W = 2^(leafExp + 1)`: `16` on seg 0, `64` on seg 1, `128` on segs `2..7`,
    `256` on segs `8..63`, `512` on segs `64..255`. -/
@[inline] def segLeafExp (segIdx : Nat) : Nat :=
  if Nat.beq segIdx 0 then 3
  else if Nat.beq segIdx 1 then 5
  else if Nat.blt segIdx 8 then 6
  else if Nat.blt segIdx 64 then 7
  else 8

/-- Run one `65,536`-integer segment `segIdx`. -/
def runOneSegment (oddPrimes : List Nat) (checkFrom segIdx : Nat) (st : WalkState) : WalkState :=
  match st with
  | ⟨psiLo, psiHi, lgLo, lgHi, pp, false⟩ => ⟨psiLo, psiHi, lgLo, lgHi, pp, false⟩
  | ⟨psiLo, psiHi, lgLo, lgHi, pp, true⟩ =>
    let segStart := Nat.mul segIdx SEG_W
    let leafExp := segLeafExp segIdx
    let depth := Nat.sub SEG_EXP leafExp
    let compMask := buildSegCompMask segStart SEG_BITS oddPrimes 0
    walkTree INIT_LIM checkFrom leafExp depth segStart compMask
      ⟨psiLo, psiHi, lgLo, lgHi, pp, true⟩

/-- Run `rem` consecutive `65,536`-integer segments starting at `segIdx`. -/
def runSegmentsAux (oddPrimes : List Nat) (checkFrom : Nat) :
    Nat → Nat → WalkState → WalkState
  | 0, _, st => st
  | rem + 1, segIdx, st =>
    runSegmentsAux oddPrimes checkFrom rem (Nat.add segIdx 1)
      (runOneSegment oddPrimes checkFrom segIdx st)

/-- Top-level single-`decide +kernel` verifier for `Buthe.PsiBoundOn 10000 (numSegs * 65536)`
    (`1 ≤ numSegs ≤ 256`, covering up to `16,777,216`!). -/
def checkPsiBitmaskSieve (numSegs : Nat) : Bool :=
  if Nat.beq numSegs 0 || Nat.blt 256 numSegs then false
  else
    let maxN := Nat.mul numSegs SEG_W
    match initSmall4096 maxN with
    | ⟨psiLo, psiHi, lgLo, lgHi, oddPrimes, pp⟩ =>
      let st0 : WalkState := ⟨psiLo, psiHi, lgLo, lgHi, pp, true⟩
      match runSegmentsAux oddPrimes 10000 numSegs 0 st0 with
      | ⟨_, _, _, _, _, ok⟩ => ok

/-! ### 5. Live `decide +kernel` Verification (`N = 2,097,152 = 32 × 65,536 = 2^21 > 2 × 10^6`) -/

/-- Pure-kernel (`by decide +kernel`) verification that the Q40 bitmask block sieve certifies
    `|ψ(x) - x| ≤ 47/50 √x` for ALL real `x ∈ (10000, 2097152]` (`> 2 × 10^6`). -/
theorem psiSieve_10000_2097152_ok : checkPsiBitmaskSieve 32 = true := by
  decide +kernel

end Buthe.Opt.Stage3MidRangeKernel
