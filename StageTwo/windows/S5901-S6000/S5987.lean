import Direct300.Schedule

namespace Direct300.S5987

def slice : Slice := ⟨20927341680, 20930678328, 69699499426, 69711143376, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208541 := by decide +kernel

def plan : Schedule 20927341680 20930678328 69699499426 69711143376 :=
  .leaf slice bounds.1

end Direct300.S5987
