import Init
namespace Psi094.Weight
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384

abbrev unit80 : Nat := 1208925819614629174706176
def denomI (n : Nat) : Nat :=
  Nat.sub (Nat.mul 4 (Nat.pow (Nat.add n 2) 2)) 1

def pieceI (n k : Nat) :=
  let j := Nat.add k 2
  Nat.div (Nat.mul unit80 (Nat.pow 4 j)) (Nat.pow (denomI n) j)

def momentI (N k : Nat) := ((List.range N).map fun n => pieceI n k).sum

def constants : List Nat := [
  111011575475741231648013,
  25165515300588755061270,
  6343469597338667340486,
  1655183443152495286515,
  437501292437785152073,
  116239093114642183822,
  30949106425879144182,
  8247666870067105383,
  2198760917661577826,
  586265955488233938,
  156329568600612104,
  41686969295495983,
  11116420552007563,
  2964366863745868,
  790496464820386]

def dyad (k : Nat) := constants.getD k 0
theorem dyad_eq : ∀ k : Fin 15, dyad k.val = momentI 1024 k.val := by decide +kernel
theorem dyad_le : ∀ k : Fin 15, dyad k.val ≤ unit80 := by decide +kernel

#print axioms dyad_eq
end Psi094.Weight
