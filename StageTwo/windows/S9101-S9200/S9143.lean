import Direct300.Schedule

namespace Direct300.S9143

def slice : Slice := ⟨31355233662, 31358509901, 106447803750, 106459447701, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204765 := by decide +kernel

def plan : Schedule 31355233662 31358509901 106447803750 106459447701 :=
  .leaf slice bounds.1

end Direct300.S9143
