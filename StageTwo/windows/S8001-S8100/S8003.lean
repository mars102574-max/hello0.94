import Direct300.Schedule

namespace Direct300.S8003

def slice : Slice := ⟨27609871758, 27613166765, 93173701428, 93185345377, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205938 := by decide +kernel

def plan : Schedule 27609871758 27613166765 93173701428 93185345377 :=
  .leaf slice bounds.1

end Direct300.S8003
