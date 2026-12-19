import Direct300.Schedule

namespace Direct300.S8407

def slice : Slice := ⟨28939638593, 28942926635, 97877856989, 97889500938, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205503 := by decide +kernel

def plan : Schedule 28939638593 28942926635 97877856989 97889500938 :=
  .leaf slice bounds.1

end Direct300.S8407
