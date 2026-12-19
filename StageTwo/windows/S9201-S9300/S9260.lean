import Direct300.Schedule

namespace Direct300.S9260

def slice : Slice := ⟨31738449980, 31741724437, 107810145831, 107821789781, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204654 := by decide +kernel

def plan : Schedule 31738449980 31741724437 107810145831 107821789781 :=
  .leaf slice bounds.1

end Direct300.S9260
