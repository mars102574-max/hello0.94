import Opt.MidRange1e8.SieveKernel

/-! Recover the sieving primes and all higher prime powers needed after the
    existing 384 segments. This part and each chunk use only Init. -/
namespace Psi094.Billion

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel

set_option maxRecDepth 262144
set_option maxHeartbeats 0

abbrev start : Nat := 100663296
abbrev stop : Nat := 1073741824

/-- Odd composites below 32768. Divisors 3, 5, …, 181 suffice. -/
def smallMask : Nat := buildAllOddMaskAux 16384 90 3 0

def smallOps : List Nat :=
  (List.range 32768).filter (fun p =>
    Nat.ble 3 p && Nat.beq (p % 2) 1 && !(smallMask.testBit (p / 2)))

/-- A one-step enclosure from the power of two just below p. -/
def logAt (p : Nat) : LogPair :=
  let l2 := nextLog40 2 0 0
  let k := p.log2
  let b := 2^k
  logStep40 (k * l2.lo) (k * l2.hi) b (p - b)

def exps (p : Nat) : List Nat :=
  if Nat.ble 1025 p then [2] else (List.range 31).filter (fun k => Nat.ble 2 k)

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
    mergePP 4096 (orderPP n (l.take m)) (orderPP n (l.drop m))

def allPowers (ps : List Nat) : List PPEntry :=
  orderPP 12 ((2 :: ps).flatMap powersOf)

def strictlyAfter : Nat → List PPEntry → Bool
  | _, [] => true
  | v, e :: es => Nat.blt v e.pk && strictlyAfter e.pk es

def checkBook (ps : List Nat) (pp : List PPEntry) : Bool :=
  natListBeq smallOps ps && ppListBeq (allPowers ps) pp && strictlyAfter start pp

def trim (n : Nat) (ps : List Nat) : List Nat :=
  ps.filter (fun p => Nat.ble (Nat.mul p p) n)

end Psi094.Billion
