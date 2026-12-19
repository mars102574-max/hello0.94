import Direct300.Schedule

namespace Direct300.S9312

def slice : Slice := ⟨31908701736, 31911975409, 108415631202, 108427275151, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204605 := by decide +kernel

def plan : Schedule 31908701736 31911975409 108415631202 108427275151 :=
  .leaf slice bounds.1

end Direct300.S9312
