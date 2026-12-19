import Direct300.Schedule

namespace Direct300.S5945

def slice : Slice := ⟨20787180508, 20790518178, 69210453552, 69222097499, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208605 := by decide +kernel

def plan : Schedule 20787180508 20790518178 69210453552 69222097499 :=
  .leaf slice bounds.1

end Direct300.S5945
