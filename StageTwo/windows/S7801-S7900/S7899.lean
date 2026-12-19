import Direct300.Schedule

namespace Direct300.S7899

def slice : Slice := ⟨27267093867, 27270390729, 91962730691, 91974374640, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206054 := by decide +kernel

def plan : Schedule 27267093867 27270390729 91962730691 91974374640 :=
  .leaf slice bounds.1

end Direct300.S7899
