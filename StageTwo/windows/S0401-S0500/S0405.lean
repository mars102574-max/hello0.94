import Direct300.Schedule

namespace Direct300.S0405

def slice : Slice := ⟨1611325912, 1615100301, 4709058203, 4720690172, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 235900 := by decide +kernel

def plan : Schedule 1611325912 1615100301 4709058203 4720690172 :=
  .leaf slice bounds.1

end Direct300.S0405
