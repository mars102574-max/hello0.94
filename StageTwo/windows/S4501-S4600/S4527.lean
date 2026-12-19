import Direct300.Schedule

namespace Direct300.S4527

def slice : Slice := ⟨16027334659, 16030712397, 52699333295, 52710977244, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211109 := by decide +kernel

def plan : Schedule 16027334659 16030712397 52699333295 52710977244 :=
  .leaf slice bounds.1

end Direct300.S4527
