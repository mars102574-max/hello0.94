import Opt.Stage3MidRangeKernel

/-!
# Chunked Pure-`Init` GMP Bitmask Block Sieve Kernel up to `100,663,296 > 10^8`

Zero Mathlib imports! Reuses all verified bitmask, SWAR popcount, Q40 interval log,
and tree-walking primitives from `Opt.Stage3MidRangeKernel`, scaled up to:
- `INIT_LIM_1E8 = 16,384 = 2^14` (`16384^2 = 268,435,456 > 10^8`),
- `SEG_W_1E8 = 262,144 = 2^18` (`131,072` odd bits per segment),
- `MAX_N_1E8 = 100,663,296 = 384 * 262,144 > 10^8`,
- `CHECK_FROM_1E8 = 2,097,152 = 8 * 262,144` (exact handoff from `psiBoundOn_11_2097152`),
- Chunk-level checkpointing (`checkSieveChunk1e8`) so each `4,194,304`-integer chunk
  verifies independently in `~20-30s` and `< 2.5 GiB` RSS via pure `decide +kernel`.
-/

namespace Buthe.Opt.MidRange1e8.SieveKernel

open Buthe.Opt.Stage3MidRangeKernel

set_option maxRecDepth 262144
set_option maxHeartbeats 0

abbrev INIT_LIM_1E8   : Nat := 16384      -- `2^14`, supports up to `16384^2 = 268,435,456`
abbrev SEG_EXP_1E8    : Nat := 17         -- `2^17 = 131,072` odd bits per segment
abbrev SEG_BITS_1E8   : Nat := 131072     -- `2^17`
abbrev SEG_W_1E8      : Nat := 262144     -- `2^18` integers per segment
abbrev MAX_N_1E8      : Nat := 100663296  -- `384 * 262,144 > 10^8`
abbrev CHECK_FROM_1E8 : Nat := 2097152    -- `8 * 262,144 = 2^21`

/-- Complete odd composite mask on `[1, 16383]` (`8192` odd bits; `63` odd divisors `3..127`,
    since `129^2 = 16641 > 16384`). -/
def smallCompMask16384 : Nat := buildAllOddMaskAux 8192 63 3 0

/-- Exact initialization up to `16,384` with `powFuel = 28` (`2^29 = 536,870,912 > 16384^2`). -/
def initSmall16384 (maxN : Nat) : InitState :=
  initSmallAux smallCompMask16384 INIT_LIM_1E8 maxN 28 (Nat.sub INIT_LIM_1E8 1) 2 0 0 0 0 [] []

/-- Adaptive block-width exponent `leafExp` for `262,144`-integer segment `segIdx`:
    `W = 2^(leafExp + 1)`:
    - `128` (`leafExp = 6`) on seg `0` (`< 262,144`),
    - `256` (`leafExp = 7`) on segs `1..15` (`< 4,194,304`),
    - `512` (`leafExp = 8`) on segs `16..63` (`< 16,777,216`),
    - `1024` (`leafExp = 9`) on segs `64..255` (`< 67,108,864`),
    - `2048` (`leafExp = 10`) on segs `256..383` (`< 100,663,296`). -/
@[inline] def segLeafExp1e8 (segIdx : Nat) : Nat :=
  if Nat.beq segIdx 0 then 6
  else if Nat.blt segIdx 16 then 7
  else if Nat.blt segIdx 64 then 8
  else if Nat.blt segIdx 256 then 9
  else 10

/-- Run one `262,144`-integer segment `segIdx`. -/
def runOneSegment1e8 (oddPrimes : List Nat) (segIdx : Nat) (st : WalkState) : WalkState :=
  match st with
  | ⟨psiLo, psiHi, lgLo, lgHi, pp, false⟩ => ⟨psiLo, psiHi, lgLo, lgHi, pp, false⟩
  | ⟨psiLo, psiHi, lgLo, lgHi, pp, true⟩ =>
    let segStart := Nat.mul segIdx SEG_W_1E8
    let leafExp := segLeafExp1e8 segIdx
    let depth := Nat.sub SEG_EXP_1E8 leafExp
    let compMask := buildSegCompMask segStart SEG_BITS_1E8 oddPrimes 0
    walkTree INIT_LIM_1E8 CHECK_FROM_1E8 leafExp depth segStart compMask
      ⟨psiLo, psiHi, lgLo, lgHi, pp, true⟩

/-- Run `rem` consecutive `262,144`-integer segments starting at `segIdx`. -/
def runSegments1e8 (oddPrimes : List Nat) : Nat → Nat → WalkState → WalkState
  | 0, _, st => st
  | rem + 1, segIdx, st =>
    runSegments1e8 oddPrimes rem (Nat.add segIdx 1)
      (runOneSegment1e8 oddPrimes segIdx st)

@[inline] def ppEntryBeq (a b : PPEntry) : Bool :=
  Nat.beq a.pk b.pk && Nat.beq a.lgLo b.lgLo && Nat.beq a.lgHi b.lgHi

def ppListBeq : List PPEntry → List PPEntry → Bool
  | [], [] => true
  | a :: as, b :: bs => ppEntryBeq a b && ppListBeq as bs
  | _, _ => false

def natListBeq : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && natListBeq as bs
  | _, _ => false

/-- Verify concrete precomputed initialization output against `initSmall16384 maxN`. -/
def checkInit1e8 (maxN psiLo psiHi lgLo lgHi : Nat)
    (oddPrimes : List Nat) (pp : List PPEntry) : Bool :=
  match initSmall16384 maxN with
  | ⟨pLo, pHi, lLo, lHi, ops, pp0⟩ =>
    Nat.beq pLo psiLo && Nat.beq pHi psiHi &&
    Nat.beq lLo lgLo && Nat.beq lHi lgHi &&
    natListBeq ops oddPrimes && ppListBeq pp0 pp

/-- Verify that every higher prime power in `pp` satisfies `lo < e.pk ≤ hi`. -/
def checkPPBounds (lo hi : Nat) (pp : List PPEntry) : Bool :=
  pp.all (fun e => Nat.blt lo e.pk && Nat.ble e.pk hi)

/-- Verify that `subOps` equals `allOps` filtered to `p^2 ≤ endB`. -/
def checkOddPrimesForEnd (endB : Nat) (allOps subOps : List Nat) : Bool :=
  natListBeq subOps (allOps.filter (fun p => Nat.ble (Nat.mul p p) endB))

/-- Standalone chunk verifier for `numSegs` consecutive `262,144`-integer segments
    starting at `startSeg`, checking exact state handoff `(psiLo, psiHi, lgLo, lgHi)`
    and complete consumption of `ppIn` (`ppRem.isEmpty`). -/
def checkSieveChunk1e8 (oddPrimes : List Nat) (startSeg numSegs : Nat)
    (psiLoIn psiHiIn lgLoIn lgHiIn : Nat) (ppIn : List PPEntry)
    (psiLoOut psiHiOut lgLoOut lgHiOut : Nat) : Bool :=
  match runSegments1e8 oddPrimes numSegs startSeg ⟨psiLoIn, psiHiIn, lgLoIn, lgHiIn, ppIn, true⟩ with
  | ⟨pLo, pHi, lLo, lHi, ppRem, ok⟩ =>
    ok && ppRem.isEmpty &&
    Nat.beq pLo psiLoOut && Nat.beq pHi psiHiOut &&
    Nat.beq lLo lgLoOut && Nat.beq lHi lgHiOut

end Buthe.Opt.MidRange1e8.SieveKernel
