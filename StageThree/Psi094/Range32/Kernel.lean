import Psi094.Pop.Kernel

/-! Recover the sieving primes and all higher prime powers needed after the
    existing 384 segments. This part and each chunk use only Init. -/
namespace Psi094.Range32

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel

set_option maxRecDepth 262144
set_option maxHeartbeats 0

abbrev start : Nat := 1073741824
abbrev stop : Nat := 4294967296

/-- Odd composites below 65536. Divisors 3, 5, …, 255 suffice. -/
def smallMask : Nat := buildAllOddMaskAux 32768 127 3 0

def smallOps : List Nat :=
  (List.range 65536).filter (fun p =>
    Nat.ble 3 p && Nat.beq (p % 2) 1 && !(smallMask.testBit (p / 2)))

/-- A one-step enclosure from the power of two just below p. -/
def logAt (p : Nat) : LogPair :=
  let l2 := nextLog40 2 0 0
  let k := p.log2
  let b := 2^k
  logStep40 (k * l2.lo) (k * l2.hi) b (p - b)

def exps (p : Nat) : List Nat :=
  if Nat.ble 2049 p then [2] else (List.range 33).filter (fun k => Nat.ble 2 k)

def powersOf (p : Nat) : List PPEntry :=
  ((exps p).filter (fun k => Nat.blt start (p^k) && Nat.ble (p^k) stop)).map
    (fun k => ⟨p^k, (logAt p).lo, (logAt p).hi⟩)

/-- A structural merge for kernel evaluation. On exhausted fuel it preserves
    the entries. Strict ordering of the final book is checked separately. -/
def mergePP : Nat → List PPEntry → List PPEntry → List PPEntry
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if Nat.ble x.pk y.pk then x :: mergePP fuel xs (y :: ys)
    else y :: mergePP fuel (x :: xs) ys

def orderPP : Nat → List PPEntry → List PPEntry
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | n + 1, x :: y :: ys =>
    let l := x :: y :: ys
    let m := l.length / 2
    mergePP 8192 (orderPP n (l.take m)) (orderPP n (l.drop m))

def allPowers (ps : List Nat) : List PPEntry :=
  orderPP 13 ((2 :: ps).flatMap powersOf)

def strictlyAfter : Nat → List PPEntry → Bool
  | _, [] => true
  | v, e :: es => Nat.blt v e.pk && strictlyAfter e.pk es

def checkBook (ps : List Nat) (pp : List PPEntry) : Bool :=
  natListBeq smallOps ps && ppListBeq (allPowers ps) pp && strictlyAfter start pp


abbrev bits : Nat := 1048576
abbrev width : Nat := 2097152

def stamp (p : Nat) := (p, Psi094.Billion.pattern bits p)

def same : List Nat → List (Nat×Nat) → Bool
  | [], [] => true
  | p::ps, (q,v)::vs =>
    Nat.beq p q && Nat.beq (Psi094.Billion.pattern bits p) v && same ps vs
  | _, _ => false

def place (segStart d v : Nat) : Nat :=
  let d2 := Nat.mul d d
  let s1 := Nat.add segStart 1
  let minVal := if Nat.ble d2 s1 then s1 else d2
  let q0 := Nat.div (Nat.add minVal (Nat.sub d 1)) d
  let q := if Nat.beq (Nat.land q0 1) 0 then Nat.add q0 1 else q0
  let j0 := Nat.shiftRight (Nat.sub (Nat.mul q d) s1) 1
  if Nat.ble bits j0 then 0
  else Nat.shiftLeft v j0

def combine (s : Nat) : List (Nat×Nat) → Nat → Nat
  | [], acc => Nat.land acc (Nat.sub (Nat.shiftLeft 1 bits) 1)
  | (d,v)::ds, acc => combine s ds (Nat.lor acc (place s d v))

def wideLeaf (initLim checkFrom leafExp B compBits : Nat) (st : WalkState) : WalkState :=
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
      let c := Psi094.Pop.fast leafExp primeBits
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
def wideTree (initLim checkFrom leafExp : Nat) : Nat → Nat → Nat → WalkState → WalkState
  | 0, B, compBits, st => wideLeaf initLim checkFrom leafExp B compBits st
  | d + 1, B, compBits, st =>
    match st with
    | ⟨psiLo, psiHi, lgLo, lgHi, pp, false⟩ => ⟨psiLo, psiHi, lgLo, lgHi, pp, false⟩
    | ⟨psiLo, psiHi, lgLo, lgHi, pp, true⟩ =>
      let halfBits := Nat.shiftLeft 1 (Nat.add leafExp d)
      let halfW := Nat.shiftLeft halfBits 1
      let maskLo := Nat.sub (Nat.shiftLeft 1 halfBits) 1
      wideTree initLim checkFrom leafExp d (Nat.add B halfW) (Nat.shiftRight compBits halfBits)
        (wideTree initLim checkFrom leafExp d B (Nat.land compBits maskLo)
          ⟨psiLo, psiHi, lgLo, lgHi, pp, true⟩)


def runWide (bank : List (Nat×Nat)) (i : Nat) (st : WalkState) : WalkState :=
  let a := Nat.mul i width
  wideTree INIT_LIM_1E8 CHECK_FROM_1E8 10 10 a (combine a bank 0) st

def checkWide (bank : List (Nat×Nat)) (i : Nat)
    (psiLoIn psiHiIn lgLoIn lgHiIn : Nat) (ppIn : List PPEntry)
    (psiLoOut psiHiOut lgLoOut lgHiOut : Nat) : Bool :=
  match runWide bank i ⟨psiLoIn, psiHiIn, lgLoIn, lgHiIn, ppIn, true⟩ with
  | ⟨pLo, pHi, lLo, lHi, ppRem, ok⟩ =>
    ok && ppRem.isEmpty &&
    Nat.beq pLo psiLoOut && Nat.beq pHi psiHiOut &&
    Nat.beq lLo lgLoOut && Nat.beq lHi lgHiOut

end Psi094.Range32
