import Psi094.Orbit.Kernel

/-! Eight equally spaced sample sites, central cell. The integers in
each row give one Bernstein control value. Their common denominator
is 529200. Each entry is split into its nonnegative and negative parts. -/
namespace Psi094.Bezier
open Buthe.StageTwo.Opt.OSKernel
set_option autoImplicit false

abbrev D : Nat := 529200
abbrev scale : Nat := 1000000
abbrev target : Nat := 811830
abbrev count : Nat := 1517
abbrev ncell : Nat := 4736

def matrix : Nat → List (Nat × Nat)
  | 0 => [(0,0),(0,0),(0,0),(529200,0),(0,0),(0,0),(0,0),(0,0)]
  | 1 => [(0,720),(7560,0),(0,45360),(510300,0),(75600,0),(0,22680),(5040,0),(0,540)]
  | 2 => [(0,1300),(13230,0),(0,71820),(457100,0),(170100,0),(0,47250),(10220,0),(0,1080)]
  | 3 => [(0,1572),(15519,0),(0,78372),(374745,0),(274260,0),(0,68103),(14196,0),(0,1473)]
  | 4 => [(0,1473),(14196,0),(0,68103),(274260,0),(374745,0),(0,78372),(15519,0),(0,1572)]
  | 5 => [(0,1080),(10220,0),(0,47250),(170100,0),(457100,0),(0,71820),(13230,0),(0,1300)]
  | 6 => [(0,540),(5040,0),(0,22680),(75600,0),(510300,0),(0,45360),(7560,0),(0,720)]
  | 7 => [(0,0),(0,0),(0,0),(0,0),(529200,0),(0,0),(0,0),(0,0)]
  | _ => []

def sample (w k : Nat) : Nat :=
  Nat.land (Nat.shiftRight w (Nat.mul Orbit.slot k)) (Nat.sub Orbit.lane 1)

def dot (w : Nat) : Nat → List (Nat × Nat) → Nat × Nat
  | _,[] => (0,0)
  | k,a::as =>
    let v := sample w k
    let h := dot w (Nat.add k 1) as
    (Nat.add (Nat.mul a.1 v) h.1, Nat.add (Nat.mul a.2 v) h.2)

def cost (k : Nat) : Nat :=
  let l := Nat.add 262144 (Nat.sub 90112 (Nat.add 84881 k))
  let p := Nat.mul (Nat.mul (Nat.mul 3584913000 3141592654) scale) (Nat.pow 262144 64)
  let q := Nat.mul (Nat.mul 1000000000 37500000000) (Nat.pow l 64)
  Nat.add (Nat.div p q) 1

def accept (s : Nat) (z : Nat × Nat) : Bool :=
  let u := Nat.mul D Q48
  let n := Nat.add z.2 (Nat.mul count u)
  let r := Nat.add (Nat.sub z.1 n) (Nat.sub n z.1)
  Nat.ble (Nat.add (Nat.mul (Nat.mul 2 scale) r) (Nat.mul s u)) (Nat.mul target u)

def cell (w k : Nat) : Bool :=
  [0,1,2,3,4,5,6,7].all fun i => accept (cost k) (dot w k (matrix i))

def run (w : Nat) : Nat → Nat → Bool
  | _,0 => true
  | k,n+1 => cell w k && run w (Nat.add k 1) n

end Psi094.Bezier
