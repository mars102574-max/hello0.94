import Direct300.Schedule

namespace Direct300.S7767

def slice : Slice := ⟨26831749453, 26835048708, 90425729370, 90437373320, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206204 := by decide +kernel

def plan : Schedule 26831749453 26835048708 90425729370 90437373320 :=
  .leaf slice bounds.1

end Direct300.S7767
