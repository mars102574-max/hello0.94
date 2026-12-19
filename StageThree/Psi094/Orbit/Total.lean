import Psi094.Orbit.Chunks.C00
import Psi094.Orbit.Chunks.C01
import Psi094.Orbit.Chunks.C02
import Psi094.Orbit.Chunks.C03
import Psi094.Orbit.Chunks.C04
import Psi094.Orbit.Chunks.C05
import Psi094.Orbit.Chunks.C06
import Psi094.Orbit.Chunks.C07
import Psi094.Orbit.Chunks.C08
import Psi094.Orbit.Chunks.C09
import Psi094.Orbit.Chunks.C10
import Psi094.Orbit.Chunks.C11
import Psi094.Orbit.Chunks.C12
import Psi094.Orbit.Chunks.C13
import Psi094.Orbit.Chunks.C14
import Psi094.Orbit.Chunks.C15
import Psi094.Orbit.Chunks.C16
import Psi094.Orbit.Chunks.C17
import Psi094.Orbit.Chunks.C18
import Psi094.Orbit.Chunks.C19
import Psi094.Orbit.Chunks.C20
import Psi094.Orbit.Chunks.C21
import Psi094.Orbit.Chunks.C22
import Psi094.Orbit.Chunks.C23

namespace Psi094.Orbit.Pilot
open Data
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 500000

def total : Nat := [value00,value01,value02,value03,value04,value05,value06,value07,value08,value09,value10,value11,value12,value13,value14,value15,value16,value17,value18,value19,value20,value21,value22,value23].sum

theorem append (gs hs : List Nat) :
    rows low 12 (gs ++ hs) = rows low 12 gs + rows low 12 hs := by
  induction gs with
  | nil => simp [rows]
  | cons g gs ih =>
    simp only [List.cons_append,rows,ih]
    exact (Nat.add_assoc _ _ _).symm

theorem flatten (bs : List (List Nat)) :
    rows low 12 bs.flatten = (bs.map (rows low 12)).sum := by
  induction bs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.flatten_cons,List.map_cons,List.sum_cons,append,ih]

theorem correct : rows low 12 numerators = total := by
  rw [numerators,flatten]
  simp only [blocks,List.map_cons,List.map_nil,total,
    Nat.eq_of_beq_eq_true ok00,
    Nat.eq_of_beq_eq_true ok01,
    Nat.eq_of_beq_eq_true ok02,
    Nat.eq_of_beq_eq_true ok03,
    Nat.eq_of_beq_eq_true ok04,
    Nat.eq_of_beq_eq_true ok05,
    Nat.eq_of_beq_eq_true ok06,
    Nat.eq_of_beq_eq_true ok07,
    Nat.eq_of_beq_eq_true ok08,
    Nat.eq_of_beq_eq_true ok09,
    Nat.eq_of_beq_eq_true ok10,
    Nat.eq_of_beq_eq_true ok11,
    Nat.eq_of_beq_eq_true ok12,
    Nat.eq_of_beq_eq_true ok13,
    Nat.eq_of_beq_eq_true ok14,
    Nat.eq_of_beq_eq_true ok15,
    Nat.eq_of_beq_eq_true ok16,
    Nat.eq_of_beq_eq_true ok17,
    Nat.eq_of_beq_eq_true ok18,
    Nat.eq_of_beq_eq_true ok19,
    Nat.eq_of_beq_eq_true ok20,
    Nat.eq_of_beq_eq_true ok21,
    Nat.eq_of_beq_eq_true ok22,
    Nat.eq_of_beq_eq_true ok23]

#print axioms correct
end Psi094.Orbit.Pilot
