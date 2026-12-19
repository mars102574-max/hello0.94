import Init

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

namespace PsiSlice

def unit : Int := 2 ^ 48
structure Interval where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

namespace Interval

def zero : Interval := ⟨0, 0⟩
def add (x y : Interval) : Interval := ⟨x.lo + y.lo, x.hi + y.hi⟩
def scale (x : Interval) (a b : Int) : Interval :=
  ⟨x.lo * a / b, -((-x.hi * a) / b)⟩

def ratio (a b : Int) : Interval := ⟨a * unit / b, -((-a * unit) / b)⟩

end Interval
open Interval

private def logPoly (u2 v2 : Int) : Nat → Interval
  | 0 => ratio 1 11
  | j+1 => ((logPoly u2 v2 j).scale u2 v2).add (ratio 1 (9 - 2*(j : Int)))

def logReduced (u v : Int) : Interval :=
  let x := (logPoly (u*u) (v*v) 5).scale (2*u) v
  ⟨x.lo, x.hi + (ratio 3 (13*3^13)).hi⟩

def ln2 : Interval := logReduced 1 3

def logNat (p : Nat) : Interval :=
  let k := p.log2
  let base := 2^k
  (ln2.scale k 1).add (logReduced (p - base : Nat) (p + base : Nat))

private def firstOddFactor (n d : Nat) : Nat → Nat
  | 0 => n
  | fuel+1 =>
    if n < d*d then n
    else if n % d = 0 then d
    else firstOddFactor n (d+2) fuel

private def purePower (p m : Nat) : Nat → Bool
  | 0 => m == 1
  | fuel+1 => m == 1 || (m % p == 0 && purePower p (m/p) fuel)

def primePowerBase (n : Nat) : Nat :=
  if n < 2 then 0 else
  let p := if n % 2 = 0 then 2 else firstOddFactor n 3 n
  if p == n || purePower p (n/p) n then p else 0

def within (x : Nat) (delta : Int) : Bool :=
  delta ≤ 0 || 2500*delta*delta ≤ 2209*(x : Int)*unit*unit

def endpointsOK (psi : Interval) (n stop : Nat) : Bool :=
  let right := if n == stop then n else n+1
  within n (psi.hi - (n : Int)*unit) && within right ((right : Int)*unit - psi.lo)

private def scan (start stop n : Nat) (sum : Interval) : Nat → Bool
  | 0 => true
  | fuel+1 =>
    let p := primePowerBase n
    let next := if p == 0 then sum else sum.add (logNat p)
    (n < start || endpointsOK next n stop) && scan start stop (n+1) next fuel

end PsiSlice

def verify_psi_bound (start stop : Nat) : Bool :=
  1 ≤ start && start ≤ stop && PsiSlice.scan start stop 1 PsiSlice.Interval.zero stop

theorem psi_slice_01_ok : verify_psi_bound 11 1000 = true := by decide

#print axioms psi_slice_01_ok
