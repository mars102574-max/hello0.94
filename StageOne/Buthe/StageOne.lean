import Psi_Slice_Test_01

namespace Buthe.StageOne
open PsiSlice

def prefixSum : Nat → Interval
  | 0 => Interval.zero
  | n+1 =>
    let state := prefixSum n
    let p := primePowerBase (n+1)
    if p == 0 then state else state.add (logNat p)

def scan (n : Nat) (state : Interval) : Nat → Bool × Interval
  | 0 => (true, state)
  | k+1 =>
    let p := primePowerBase n
    let next := if p == 0 then state else state.add (logNat p)
    if endpointsOK next n (10^7) then scan (n+1) next k else (false, next)

def Goal (first stop : Nat) (incoming outgoing : Interval) : Prop :=
  scan first incoming (stop-first) = (true, outgoing)

instance (a b : Nat) (p q : Interval) : Decidable (Goal a b p q) :=
  inferInstanceAs (Decidable (scan a p (b-a) = (true,q)))

end Buthe.StageOne
