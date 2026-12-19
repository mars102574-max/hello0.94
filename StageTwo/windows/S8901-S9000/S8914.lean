import Direct300.Schedule

namespace Direct300.S8914

def slice : Slice := ⟨30604567727, 30607847524, 103781339339, 103792983288, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204988 := by decide +kernel

def plan : Schedule 30604567727 30607847524 103781339339 103792983288 :=
  .leaf slice bounds.1

end Direct300.S8914
