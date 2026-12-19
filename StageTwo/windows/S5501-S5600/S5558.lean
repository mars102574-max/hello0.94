import Direct300.Schedule

namespace Direct300.S5558

def slice : Slice := ⟨19493621748, 19496969229, 64704245134, 64715889080, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 209218 := by decide +kernel

def plan : Schedule 19493621748 19496969229 64704245134 64715889080 :=
  .leaf slice bounds.1

end Direct300.S5558
