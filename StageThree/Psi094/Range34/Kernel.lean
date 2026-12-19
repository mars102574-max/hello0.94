import Psi094.Range32.Kernel

namespace Psi094.Range34

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel

set_option maxRecDepth 262144
set_option maxHeartbeats 0

abbrev start : Nat := 4294967296
abbrev stop : Nat := 17179869184

def smallMask : Nat := buildAllOddMaskAux 65536 180 3 0

def smallOps : List Nat :=
  (List.range 131072).filter (fun p =>
    Nat.ble 3 p && Nat.beq (p % 2) 1 && !(smallMask.testBit (p / 2)))

def logAt (p : Nat) : LogPair :=
  let l2 := nextLog40 2 0 0
  let k := p.log2
  let b := 2^k
  logStep40 (k * l2.lo) (k * l2.hi) b (p - b)

def exps (p : Nat) : List Nat :=
  if Nat.ble 2581 p then [2] else (List.range 35).filter (fun k => Nat.ble 2 k)

def powersOf (p : Nat) : List PPEntry :=
  ((exps p).filter (fun k => Nat.blt start (p^k) && Nat.ble (p^k) stop)).map
    (fun k => ⟨p^k, (logAt p).lo, (logAt p).hi⟩)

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
    mergePP 16384 (orderPP n (l.take m)) (orderPP n (l.drop m))

def allPowers (ps : List Nat) : List PPEntry :=
  orderPP 14 ((2 :: ps).flatMap powersOf)

def strictlyAfter : Nat → List PPEntry → Bool
  | _, [] => true
  | v, e :: es => Nat.blt v e.pk && strictlyAfter e.pk es

def checkBook (ps : List Nat) (pp : List PPEntry) : Bool :=
  natListBeq smallOps ps && ppListBeq (allPowers ps) pp && strictlyAfter start pp

end Psi094.Range34
