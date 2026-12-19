import Psi094.Q40.Kernel

/-! Certify the rounded rotation at a grid point using natural numbers.
Any approximant s must agree with the rotated raw sum to the stated accuracy.
Positive and negative terms of complex multiplication are kept separate. -/
namespace Psi094.Rotate
open Buthe.StageTwo.Opt.OSKernel
set_option autoImplicit false

def gap (a b : Nat) := Nat.add (Nat.sub a b) (Nat.sub b a)
def magnitude (v : CN48) := Nat.add (gap v.re B48) (gap v.im B48)

def plus (a b : Nat) := Nat.add (Nat.mul a b) (Nat.mul B48 B48)
def minus (a b : Nat) := Nat.mul B48 (Nat.add a b)

def reErr (c r s : CN48) : Nat :=
  gap (Nat.add (Nat.mul s.re Q48) (Nat.add (minus c.re r.re) (plus c.im r.im)))
    (Nat.add (Nat.mul B48 Q48) (Nat.add (plus c.re r.re) (minus c.im r.im)))

def imErr (c r s : CN48) : Nat :=
  gap (Nat.add (Nat.mul s.im Q48) (Nat.add (minus c.im r.re) (minus c.re r.im)))
    (Nat.add (Nat.mul B48 Q48) (Nat.add (plus c.im r.re) (plus c.re r.im)))

def fits (c r s : CN48) (cost cap : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.add (reErr c r s) (imErr c r s))
    (Nat.add (Nat.mul 450 (magnitude r)) (Nat.mul cost Q48))) (Nat.mul cap Q48)

/-- t = tn / 2^ts, grid spacing h = hn / 2^ts, frequency step d = dn / 2^ds.
With ts+ds≤95 the middle term is exact at Q96. The last term uses the
rounded halfAlpha96 that the convolution actually used. -/
def early (lc tn ts : Nat) :=
  Nat.shiftRight (Nat.mul lc tn) (Nat.add ts 33)
def middle (hn ts dn ds a : Nat) :=
  Nat.shiftLeft (Nat.mul (Nat.mul hn dn) a) (Nat.sub 95 (Nat.add ts ds))

def check (lc lr tn ts hn dn ds b m o : Nat) (r s : CN48) (cost cap : Nat) : Bool :=
  let p := early lc tn ts
  let a := gap m o
  let z := middle hn ts dn ds a
  let q := Nat.mul b (Nat.mul a a)
  let l := if Nat.blt m o then Nat.add p z else p
  let u := if Nat.blt m o then q else Nat.add q z
  let w := Nat.sub l u
  Nat.ble lr (Nat.shiftLeft 1 30) && Nat.ble tn (Nat.shiftLeft 1 (Nat.add ts 40)) &&
    Nat.ble (Nat.add ts ds) 95 && Nat.ble u l && Nat.ble w (Nat.shiftLeft 1 140) &&
    fits (cosSinPos48 w) r s cost cap
end Psi094.Rotate
