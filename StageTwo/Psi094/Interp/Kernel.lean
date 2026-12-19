import Opt.OSFFTKernel

/-! Exact 16-point interpolation of the centered complex grid. The same
    integer denominator applies to every point in a cell. The division
    below only proposes weights. Their sum and every scaled coefficient
    are checked independently, as are both coordinates of the result. -/
namespace Psi094.Interp
open Buthe.StageTwo.Opt.OSKernel
set_option autoImplicit false

abbrev D : Nat := 30875750394662119650102001964105836061063866573436120473287684465029191380762624000
abbrev den : Nat := 1048576
abbrev stride : Nat := 49152

def δ (o j : Nat) : Int := Int.ofNat (Nat.mul stride j) - Int.ofNat o

def choose15 (i : Nat) : Int :=
  [1,-15,105,-455,1365,-3003,5005,-6435,6435,-5005,3003,-1365,455,-105,15,-1].getD i 0

def common (o : Nat) : Int := ((List.range 16).map (δ o)).prod

def raw (o : Nat) (p : Int) (i : Nat) : Int := (p / δ o i) * choose15 i

def intSum (v : Nat → Int) := ((List.range 16).map v).sum
def mass (v : Nat → Int) := ((List.range 16).map fun i => (v i).natAbs).sum

def verifyWeights (o : Nat) (p : Int) (v : Nat → Int) : Bool :=
  Nat.ble (Nat.mul p.natAbs 400000) (Nat.mul den D) &&
  Nat.ble (Nat.mul 4 (mass v)) (Nat.mul 7 D) &&
  (intSum v == Int.ofNat D) &&
  (List.range 16).all fun j => v j * δ o j == p * choose15 j

def sample (s : List CN48) (i : Nat) := s.getD i ⟨0,0⟩

def dot (v : Nat → Int) (f : Nat → Nat) : Int := intSum fun i => v i * Int.ofNat (f i)

def checkRounding (z : Int) (q : Nat) : Bool :=
  Nat.ble (Int.ofNat q * Int.ofNat D - z).natAbs D

def approx (v : Nat → Int) (s : List CN48) : CN48 :=
  let a := dot v (fun i => (sample s i).re)
  let b := dot v (fun i => (sample s i).im)
  ⟨(a / Int.ofNat D).toNat,(b / Int.ofNat D).toNat⟩

def accepts (o : Nat) (p : Int) (v : Nat → Int) (s : List CN48) (z : CN48) : Bool :=
  Nat.beq s.length 16 && verifyWeights o p v &&
  checkRounding (dot v (fun i => (sample s i).re)) z.re &&
  checkRounding (dot v (fun i => (sample s i).im)) z.im

def allowance (eps : Nat) : Nat :=
  Nat.add (Nat.shiftRight (Nat.mul 7 eps) 2) 14000

end Psi094.Interp
