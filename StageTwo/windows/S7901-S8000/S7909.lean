import Direct300.Schedule

namespace Direct300.S7909

def slice : Slice := ⟨27300061679, 27303358361, 92079170185, 92090814133, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206043 := by decide +kernel

def plan : Schedule 27300061679 27303358361 92079170185 92090814133 :=
  .leaf slice bounds.1

end Direct300.S7909
