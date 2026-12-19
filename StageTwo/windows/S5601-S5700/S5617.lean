import Direct300.Schedule

namespace Direct300.S5617

def slice : Slice := ⟨19691078335, 19694424274, 65391238146, 65402882095, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209122 := by decide +kernel

def plan : Schedule 19691078335 19694424274 65391238146 65402882095 :=
  .leaf slice bounds.1

end Direct300.S5617
