import Direct300.Schedule

namespace Direct300.S9173

def slice : Slice := ⟨31453514147, 31456789926, 106797122234, 106808766183, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204737 := by decide +kernel

def plan : Schedule 31453514147 31456789926 106797122234 106808766183 :=
  .leaf slice bounds.1

end Direct300.S9173
