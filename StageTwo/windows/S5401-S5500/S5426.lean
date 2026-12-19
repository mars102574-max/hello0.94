import Direct300.Schedule

namespace Direct300.S5426

def slice : Slice := ⟨19051521303, 19054872301, 63167243811, 63178887759, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209438 := by decide +kernel

def plan : Schedule 19051521303 19054872301 63167243811 63178887759 :=
  .leaf slice bounds.1

end Direct300.S5426
