import Psi_Slice_Test_01

namespace Buthe.StageOne
open PsiSlice

/-- Pre-jump anchor for the first leaf. -/
def prefixSum : Nat → Interval
  | 0 => Interval.zero
  | n+1 =>
    let state := prefixSum n
    let p := primePowerBase (n+1)
    if p == 0 then state else state.add (logNat p)

/-- Scan the integer jumps owned by [first,stop), checking the two endpoint bounds. -/
def scan (n : Nat) (state : Interval) : Nat → Bool × Interval
  | 0 => (true, state)
  | k+1 =>
    let p := primePowerBase n
    let next := if p == 0 then state else state.add (logNat p)
    if endpointsOK next n (10^7) then scan (n+1) next k else (false, next)

/-- Incoming and outgoing prefixes are declared by the task and checked along each edge. -/
def Goal (first stop : Nat) (incoming outgoing : Interval) : Prop :=
  scan first incoming (stop-first) = (true, outgoing)

instance (a b : Nat) (p q : Interval) : Decidable (Goal a b p q) :=
  inferInstanceAs (Decidable (scan a p (b-a) = (true,q)))

end Buthe.StageOne
