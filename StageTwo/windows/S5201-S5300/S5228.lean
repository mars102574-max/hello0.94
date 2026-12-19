import Direct300.Schedule

namespace Direct300.S5228

def slice : Slice := ⟨18387484581, 18390841033, 60861741829, 60873385778, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209779 := by decide +kernel

def plan : Schedule 18387484581 18390841033 60861741829 60873385778 :=
  .leaf slice bounds.1

end Direct300.S5228
