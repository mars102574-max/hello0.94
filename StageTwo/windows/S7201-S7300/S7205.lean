import Direct300.Schedule

namespace Direct300.S7205

def slice : Slice := ⟨24974595525, 24977905485, 83881829804, 83893473752, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206873 := by decide +kernel

def plan : Schedule 24974595525 24977905485 83881829804 83893473752 :=
  .leaf slice bounds.1

end Direct300.S7205
