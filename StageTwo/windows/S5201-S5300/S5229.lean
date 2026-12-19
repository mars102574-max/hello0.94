import Direct300.Schedule

namespace Direct300.S5229

def slice : Slice := ⟨18390841033, 18394197457, 60873385778, 60885029727, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209777 := by decide +kernel

def plan : Schedule 18390841033 18394197457 60873385778 60885029727 :=
  .leaf slice bounds.1

end Direct300.S5229
