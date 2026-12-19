import Psi094.Billion.Fast

/-! Wide parallel addition of bit counts. All arithmetic uses Nat primitives.
    Each mask is independent of w and can be shared between leaves. -/
namespace Psi094.Pop

def mask (k : Nat) : Nat → Nat
  | 0 => Nat.sub (Nat.shiftLeft 1 k) 1
  | d+1 =>
    let x := mask k d
    Nat.lor x (Nat.shiftLeft x (Nat.shiftLeft (Nat.mul 2 k) d))

def pair (k d w : Nat) : Nat :=
  let m := mask k d
  Nat.add (Nat.land w m) (Nat.land (Nat.shiftRight w k) m)

def packed : Nat → Nat → Nat → Nat
  | 0, k, w => Nat.land w (Nat.sub (Nat.shiftLeft 1 k) 1)
  | d+1, k, w => packed d (Nat.mul 2 k) (pair k d w)

def pop (e w : Nat) : Nat := packed e 1 w

def fast (e w : Nat) : Nat :=
  if Nat.ble 4 e && Nat.ble e 15 then
    let w1 := pair 1 (Nat.sub e 1) w
    let w2 := pair 2 (Nat.sub e 2) w1
    let w3 := pair 4 (Nat.sub e 3) w2
    let w4 := pair 8 (Nat.sub e 4) w3
    Nat.mod w4 65535
  else pop e w

end Psi094.Pop
