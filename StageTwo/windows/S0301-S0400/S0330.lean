import Direct300.Schedule

namespace Direct300.S0330

def slice : Slice := ⟨1326180974, 1330002932, 3834623121, 3846283388, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 238873 := by decide +kernel

def plan : Schedule 1326180974 1330002932 3834623121 3846283388 :=
  .leaf slice bounds.1

end Direct300.S0330
