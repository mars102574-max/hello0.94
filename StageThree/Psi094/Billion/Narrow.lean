import Opt.MidRange1e8.SieveKernel

/-! Specialization of Opt.MidRange1e8.SieveKernel to leaves of width 1024. -/
namespace Psi094.Billion
open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel

@[inline] def shortExp (_ : Nat) : Nat := 9

def runOneShort (oddPrimes : List Nat) (segIdx : Nat) (st : WalkState) : WalkState :=
  match st with
  | ⟨psiLo, psiHi, lgLo, lgHi, pp, false⟩ => ⟨psiLo, psiHi, lgLo, lgHi, pp, false⟩
  | ⟨psiLo, psiHi, lgLo, lgHi, pp, true⟩ =>
    let segStart := Nat.mul segIdx SEG_W_1E8
    let leafExp := shortExp segIdx
    let depth := Nat.sub SEG_EXP_1E8 leafExp
    let compMask := buildSegCompMask segStart SEG_BITS_1E8 oddPrimes 0
    walkTree INIT_LIM_1E8 CHECK_FROM_1E8 leafExp depth segStart compMask
      ⟨psiLo, psiHi, lgLo, lgHi, pp, true⟩

/-- Run `rem` consecutive `262,144`-integer segments starting at `segIdx`. -/
def runShort (oddPrimes : List Nat) : Nat → Nat → WalkState → WalkState
  | 0, _, st => st
  | rem + 1, segIdx, st =>
    runShort oddPrimes rem (Nat.add segIdx 1)
      (runOneShort oddPrimes segIdx st)

def checkShort (oddPrimes : List Nat) (startSeg numSegs : Nat)
    (psiLoIn psiHiIn lgLoIn lgHiIn : Nat) (ppIn : List PPEntry)
    (psiLoOut psiHiOut lgLoOut lgHiOut : Nat) : Bool :=
  match runShort oddPrimes numSegs startSeg ⟨psiLoIn, psiHiIn, lgLoIn, lgHiIn, ppIn, true⟩ with
  | ⟨pLo, pHi, lLo, lHi, ppRem, ok⟩ =>
    ok && ppRem.isEmpty &&
    Nat.beq pLo psiLoOut && Nat.beq pHi psiHiOut &&
    Nat.beq lLo lgLoOut && Nat.beq lHi lgHiOut

end Psi094.Billion
