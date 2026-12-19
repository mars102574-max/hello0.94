import Std

namespace Direct300
set_option autoImplicit false

structure Slice where
  lower : Nat
  upper : Nat
  prefixLo : Nat
  prefixHi : Nat
  expected : Nat
  deriving DecidableEq

def bits : Nat := 512
abbrev coordinateBits : Nat := 80
abbrev unitD : Nat := 2^coordinateBits
abbrev samplesPerUnit : Nat := 2^20
def spanH : Nat := 16
def Slice.pages (s : Slice) : Nat := (s.upper - s.lower + spanH - 1) / spanH

abbrev Slice.Valid (s : Slice) : Prop :=
  s.lower < s.upper ∧ s.prefixLo + s.expected = s.prefixHi ∧ 0 < s.expected

/-- (a,b] with prefix counts l,r. A join shares both its height and its count. -/
inductive Schedule : Nat → Nat → Nat → Nat → Type where
  | leaf (s : Slice) (ok : s.Valid) : Schedule s.lower s.upper s.prefixLo s.prefixHi
  | join {a b c l m r : Nat} (p : Schedule a b l m) (q : Schedule b c m r) :
      Schedule a c l r

end Direct300
