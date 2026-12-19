import Direct300.Schedule

namespace Direct300.S5119

def slice : Slice := ⟨18021461510, 18024821061, 59592551342, 59604195291, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209972 := by decide +kernel

def plan : Schedule 18021461510 18024821061 59592551342 59604195291 :=
  .leaf slice bounds.1

end Direct300.S5119
