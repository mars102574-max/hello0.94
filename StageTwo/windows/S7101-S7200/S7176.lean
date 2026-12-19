import Direct300.Schedule

namespace Direct300.S7176

def slice : Slice := ⟨24878598031, 24881908568, 83544155270, 83555799219, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206909 := by decide +kernel

def plan : Schedule 24878598031 24881908568 83544155270 83555799219 :=
  .leaf slice bounds.1

end Direct300.S7176
