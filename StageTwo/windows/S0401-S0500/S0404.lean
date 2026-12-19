import Direct300.Schedule

namespace Direct300.S0404

def slice : Slice := ⟨1607551067, 1611325912, 4697426235, 4709058203, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 235928 := by decide +kernel

def plan : Schedule 1607551067 1611325912 4697426235 4709058203 :=
  .leaf slice bounds.1

end Direct300.S0404
