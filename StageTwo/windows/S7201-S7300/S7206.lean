import Direct300.Schedule

namespace Direct300.S7206

def slice : Slice := ⟨24977905485, 24981215425, 83893473752, 83905117700, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206872 := by decide +kernel

def plan : Schedule 24977905485 24981215425 83893473752 83905117700 :=
  .leaf slice bounds.1

end Direct300.S7206
