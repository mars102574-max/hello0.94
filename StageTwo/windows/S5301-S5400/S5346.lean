import Direct300.Schedule

namespace Direct300.S5346

def slice : Slice := ⟨18783353478, 18786706653, 62235727859, 62247371806, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209574 := by decide +kernel

def plan : Schedule 18783353478 18786706653 62235727859 62247371806 :=
  .leaf slice bounds.1

end Direct300.S5346
