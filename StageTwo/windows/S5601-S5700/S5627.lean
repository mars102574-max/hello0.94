import Direct300.Schedule

namespace Direct300.S5627

def slice : Slice := ⟨19724536554, 19727882233, 65507677640, 65519321589, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209105 := by decide +kernel

def plan : Schedule 19724536554 19727882233 65507677640 65519321589 :=
  .leaf slice bounds.1

end Direct300.S5627
