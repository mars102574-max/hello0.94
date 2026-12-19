import Opt.MidRange1e8.SieveKernel

/-! A common progression per prime, independent of the segment. Trim only
    after merging. All computation is by kernel reduction. -/
namespace Psi094.Billion
open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel

def progression (n d : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul n d)) 1) (Nat.sub (Nat.shiftLeft 1 d) 1)

def pattern (m d : Nat) : Nat :=
  progression (Nat.add (Nat.div (Nat.sub m 1) d) 1) d

def positioned (segStart m d : Nat) : Nat :=
  if Nat.blt d 3 || Nat.beq (Nat.land d 1) 0 || Nat.beq m 0 then 0
  else
    let d2 := Nat.mul d d
    let s1 := Nat.add segStart 1
    let minVal := if Nat.ble d2 s1 then s1 else d2
    let q0 := Nat.div (Nat.add minVal (Nat.sub d 1)) d
    let q := if Nat.beq (Nat.land q0 1) 0 then Nat.add q0 1 else q0
    let j0 := Nat.shiftRight (Nat.sub (Nat.mul q d) s1) 1
    if Nat.ble m j0 then 0
    else Nat.shiftLeft (pattern m d) j0

def mergeMasks (s m : Nat) : List Nat → Nat → Nat
  | [], acc => Nat.land acc (Nat.sub (Nat.shiftLeft 1 m) 1)
  | d :: ds, acc => mergeMasks s m ds (Nat.lor acc (positioned s m d))

def runOneFast (oddPrimes : List Nat) (segIdx : Nat) (st : WalkState) : WalkState :=
  match st with
  | ⟨psiLo, psiHi, lgLo, lgHi, pp, false⟩ => ⟨psiLo, psiHi, lgLo, lgHi, pp, false⟩
  | ⟨psiLo, psiHi, lgLo, lgHi, pp, true⟩ =>
    let segStart := Nat.mul segIdx SEG_W_1E8
    let leafExp := segLeafExp1e8 segIdx
    let depth := Nat.sub SEG_EXP_1E8 leafExp
    let compMask := mergeMasks segStart SEG_BITS_1E8 oddPrimes 0
    walkTree INIT_LIM_1E8 CHECK_FROM_1E8 leafExp depth segStart compMask
      ⟨psiLo, psiHi, lgLo, lgHi, pp, true⟩

def runFast (oddPrimes : List Nat) : Nat → Nat → WalkState → WalkState
  | 0, _, st => st
  | rem + 1, segIdx, st =>
    runFast oddPrimes rem (Nat.add segIdx 1) (runOneFast oddPrimes segIdx st)

def checkFast (oddPrimes : List Nat) (startSeg numSegs : Nat)
    (psiLoIn psiHiIn lgLoIn lgHiIn : Nat) (ppIn : List PPEntry)
    (psiLoOut psiHiOut lgLoOut lgHiOut : Nat) : Bool :=
  match runFast oddPrimes numSegs startSeg ⟨psiLoIn, psiHiIn, lgLoIn, lgHiIn, ppIn, true⟩ with
  | ⟨pLo, pHi, lLo, lHi, ppRem, ok⟩ =>
    ok && ppRem.isEmpty &&
    Nat.beq pLo psiLoOut && Nat.beq pHi psiHiOut &&
    Nat.beq lLo lgLoOut && Nat.beq lHi lgHiOut

end Psi094.Billion
