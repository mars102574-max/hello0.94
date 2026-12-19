import Psi094.Bezier.Kernel

/-! Five packed sweeps overlap in log x. Each retained cell uses the
central two nodes of its eight-point stencil. An independent bound for
each cell is stored in a 20-bit field, in millionths. -/
namespace Psi094.Profile
open Buthe.StageTwo.Opt.OSKernel
open Psi094.Bezier (dot matrix D scale)
set_option autoImplicit false

abbrev count : Nat := 3573
abbrev ncell : Nat := 9472
abbrev baseIndex : Nat := 169757

def mode (b : Nat) : Orbit.Mode := ⟨80,12,170780+b⟩

def cost (k : Nat) : Nat :=
  let l := Nat.add 524288 (Nat.sub 180224 (Nat.add 169761 k))
  let p := Nat.mul (Nat.mul (Nat.mul 3584913000 3141592654) scale) (Nat.pow 524288 64)
  let q := Nat.mul (Nat.mul 1000000000 37500000000) (Nat.pow l 64)
  Nat.add (Nat.div p q) 1

def atCell (packed k : Nat) : Nat :=
  Nat.land (Nat.shiftRight packed (Nat.mul k 20)) 1048575

def amount (s : Nat) (z : Nat × Nat) : Nat :=
  let u := Nat.mul D Q48
  let n := Nat.add z.2 (Nat.mul count u)
  let r := Nat.add (Nat.sub z.1 n) (Nat.sub n z.1)
  Nat.add (Nat.mul (Nat.mul 2 scale) r) (Nat.mul s u)

def accept (a s : Nat) (z : Nat × Nat) : Bool :=
  Nat.ble (amount s z) (Nat.mul a (Nat.mul D Q48))

def cell (w b h k : Nat) : Bool :=
  let a := atCell h k
  let s := cost (Nat.add b k)
  [0,1,2,3,4,5,6,7].all fun i => accept a s (dot w k (matrix i))

def run (w b h : Nat) : Nat → Nat → Bool
  | _,0 => true
  | k,n+1 => cell w b h k && run w b h (Nat.add k 1) n

/-- Used only to propose an integer. No proof depends on the correctness
of this procedure, as the complete result must pass run. -/
def proposal (w b n : Nat) : Nat := Id.run do
  let mut h := 0
  for k in [:n] do
    let mut a := 0
    for i in [:8] do
      let v := amount (cost (b+k)) (dot w k (matrix i))
      a := max a ((v + D*Q48 - 1) / (D*Q48))
    h := h ||| (a <<< (20*k))
  return h

end Psi094.Profile
