import Direct300.Schedule

namespace Direct300.S7784

def slice : Slice := ⟨26887834297, 26891133241, 90623676510, 90635320460, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206184 := by decide +kernel

def plan : Schedule 26887834297 26891133241 90623676510 90635320460 :=
  .leaf slice bounds.1

end Direct300.S7784
