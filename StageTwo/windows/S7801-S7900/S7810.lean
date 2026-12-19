import Direct300.Schedule

namespace Direct300.S7810

def slice : Slice := ⟨26973600918, 26976899388, 90926419193, 90938063141, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206155 := by decide +kernel

def plan : Schedule 26973600918 26976899388 90926419193 90938063141 :=
  .leaf slice bounds.1

end Direct300.S7810
