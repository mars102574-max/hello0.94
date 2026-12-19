import Opt.Stage3MidRangeKernel

namespace Buthe.Opt.MidRange1e8.SieveKernel

open Buthe.Opt.Stage3MidRangeKernel

set_option maxRecDepth 262144
set_option maxHeartbeats 0

abbrev INIT_LIM_1E8   : Nat := 16384
abbrev SEG_EXP_1E8    : Nat := 17
abbrev SEG_BITS_1E8   : Nat := 131072
abbrev SEG_W_1E8      : Nat := 262144
abbrev MAX_N_1E8      : Nat := 100663296
abbrev CHECK_FROM_1E8 : Nat := 2097152

def smallCompMask16384 : Nat := buildAllOddMaskAux 8192 63 3 0

def initSmall16384 (maxN : Nat) : InitState :=
  initSmallAux smallCompMask16384 INIT_LIM_1E8 maxN 28 (Nat.sub INIT_LIM_1E8 1) 2 0 0 0 0 [] []

@[inline] def segLeafExp1e8 (segIdx : Nat) : Nat :=
  if Nat.beq segIdx 0 then 6
  else if Nat.blt segIdx 16 then 7
  else if Nat.blt segIdx 64 then 8
  else if Nat.blt segIdx 256 then 9
  else 10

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

def checkInit1e8 (maxN psiLo psiHi lgLo lgHi : Nat)
    (oddPrimes : List Nat) (pp : List PPEntry) : Bool :=
  match initSmall16384 maxN with
  | ⟨pLo, pHi, lLo, lHi, ops, pp0⟩ =>
    Nat.beq pLo psiLo && Nat.beq pHi psiHi &&
    Nat.beq lLo lgLo && Nat.beq lHi lgHi &&
    natListBeq ops oddPrimes && ppListBeq pp0 pp

def checkPPBounds (lo hi : Nat) (pp : List PPEntry) : Bool :=
  pp.all (fun e => Nat.blt lo e.pk && Nat.ble e.pk hi)

def checkOddPrimesForEnd (endB : Nat) (allOps subOps : List Nat) : Bool :=
  natListBeq subOps (allOps.filter (fun p => Nat.ble (Nat.mul p p) endB))

def checkSieveChunk1e8 (oddPrimes : List Nat) (startSeg numSegs : Nat)
    (psiLoIn psiHiIn lgLoIn lgHiIn : Nat) (ppIn : List PPEntry)
    (psiLoOut psiHiOut lgLoOut lgHiOut : Nat) : Bool :=
  match runSegments1e8 oddPrimes numSegs startSeg ⟨psiLoIn, psiHiIn, lgLoIn, lgHiIn, ppIn, true⟩ with
  | ⟨pLo, pHi, lLo, lHi, ppRem, ok⟩ =>
    ok && ppRem.isEmpty &&
    Nat.beq pLo psiLoOut && Nat.beq pHi psiHiOut &&
    Nat.beq lLo lgLoOut && Nat.beq lHi lgHiOut

end Buthe.Opt.MidRange1e8.SieveKernel
