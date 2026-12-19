import Direct300.Schedule

namespace Direct300.S6623

def slice : Slice := ⟨23044729040, 23048051086, 77105051248, 77116695197, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207628 := by decide +kernel

def plan : Schedule 23044729040 23048051086 77105051248 77116695197 :=
  .leaf slice bounds.1

end Direct300.S6623
