import Psi094.Profile.Data

/-! The pole sweep for 22 ≤ log x ≤ 44. Each tile contains 4096 sample
positions. Overlaps preserve the eight-point stencil on the edges. -/
namespace Psi094.Arc
open Buthe.StageTwo.Opt.OSKernel
open Psi094.Bezier (dot matrix D scale)
open Psi094.Profile (amount accept atCell)
set_option autoImplicit false

abbrev span : Nat := 3920
abbrev tiles : Nat := 23
abbrev ncell : Nat := 90160
abbrev anchor : Nat := 90112

def mode (b : Nat) : Orbit.Mode := ⟨80,12,Nat.add 92156 b⟩

def cell (w h k : Nat) : Bool :=
  let a := atCell h k
  [0,1,2,3,4,5,6,7].all fun i => accept a 0 (dot w k (matrix i))

def run (w h : Nat) : Nat → Nat → Bool
  | _,0 => true
  | k,n+1 => cell w h k && run w h (Nat.add k 1) n

def proposal (w : Nat) : Nat := Id.run do
  let mut h := 0
  for k in [:span] do
    let mut a := 0
    for i in [:8] do
      let v := amount 0 (dot w k (matrix i))
      a := max a ((v + D*Q48 - 1) / (D*Q48))
    h := h ||| (a <<< (20*k))
  return h

theorem pick {s n w h k : Nat} (hr : run w h s n = true) (hl : s ≤ k) (hu : k < s+n) :
    cell w h k = true := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [run,Bool.and_eq_true] at hr
    by_cases he : k=s
    · exact he.symm ▸ hr.1
    · exact ih (s:=s+1) hr.2 (by omega) (by omega)

end Psi094.Arc
