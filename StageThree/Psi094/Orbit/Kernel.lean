import Opt.OSFFTKernel

/-! A real Fourier sweep in packed binary arithmetic. Each 128-bit
slot holds one offset Q48 sample. The upper and lower halves of a
window are extended simultaneously by the cosine addition identity.
No supplied table of trigonometric values, FFT or periodicity is assumed. -/
namespace Psi094.Orbit
open Buthe.StageTwo.Opt.OSKernel
set_option autoImplicit false

structure Mode where
  d : Nat       -- ordinates are in units of 1/2^(d+1)
  k : Nat       -- time is in units of 1/2^k
  pivot : Nat   -- left centre sample index
  deriving Repr

abbrev slot : Nat := 128
abbrev lane : Nat := 340282366920938463463374607431768211456
abbrev low64 : Nat := 18446744073709551615

def ones (m : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul slot m)) 1) (Nat.sub lane 1)

def trim (m z : Nat) : Nat :=
  Nat.land (Nat.shiftRight z 48) (Nat.mul low64 (ones m))

def stack (m l r : Nat) : Nat :=
  Nat.add l (Nat.shiftLeft r (Nat.mul slot m))

def rise (c o u : Nat) : Nat :=
  Nat.add (Nat.mul (Nat.mul 2 c) u) (Nat.mul (Nat.mul (Nat.mul 2 Q48) B48_ONE) o)

def fall (c o u v : Nat) : Nat :=
  Nat.add (Nat.mul B48_2 u)
    (Nat.add (Nat.mul (Nat.mul (Nat.mul 2 Q48) c) o) (Nat.mul Q48 v))

def turn (m c u v : Nat) : Nat :=
  let o := ones m
  trim m (Nat.sub (rise c o u) (fall c o u v))

def ph (a : Mode) (g j : Nat) : CN48 :=
  cosSinPos48 (Nat.shiftLeft (Nat.mul g j) (Nat.sub 95 (Nat.add a.d a.k)))

def anchor (w g : Nat) (z : CN48) : Nat :=
  let D := Nat.mul 2 w
  let L := Nat.add (Nat.mul w w) (Nat.mul g g)
  let a := Nat.add (Nat.mul Q48 L)
    (Nat.mul D (Nat.add (Nat.mul w z.re) (Nat.mul g z.im)))
  let b := Nat.mul D (Nat.mul (Nat.add w g) B48)
  Nat.div (Nat.sub a b) L

def seed (a : Mode) (g j : Nat) : Nat :=
  anchor (Nat.shiftLeft 1 a.d) g (ph a g j)

def extend (m c : Nat) (z : Nat × Nat) : Nat × Nat :=
  (stack m (turn m c z.1 z.2) z.1, stack m z.2 (turn m c z.2 z.1))

def pair (a : Mode) (g : Nat) : Nat → Nat × Nat
  | 0 => (seed a g a.pivot, seed a g (Nat.add a.pivot 1))
  | n+1 =>
    let m := Nat.shiftLeft 1 n
    extend m (ph a g m).re (pair a g n)

def row (a : Mode) (g n : Nat) : Nat :=
  let z := pair a g n
  stack (Nat.shiftLeft 1 n) z.1 z.2

def rows (a : Mode) (n : Nat) : List Nat → Nat
  | [] => 0
  | g :: gs => Nat.add (row a g n) (rows a n gs)

def low : Mode := ⟨80,11,88972⟩

end Psi094.Orbit
