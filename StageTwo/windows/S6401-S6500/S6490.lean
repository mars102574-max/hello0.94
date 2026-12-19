import Direct300.Schedule

namespace Direct300.S6490

def slice : Slice := ⟨22602701664, 22606026635, 75556405976, 75568049927, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207811 := by decide +kernel

def plan : Schedule 22602701664 22606026635 75556405976 75568049927 :=
  .leaf slice bounds.1

end Direct300.S6490
