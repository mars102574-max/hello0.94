import Direct300.Schedule

namespace Direct300.S1612

def slice : Slice := ⟨5989061293, 5992600136, 18754296172, 18765941184, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 221178 := by decide +kernel

def plan : Schedule 5989061293 5992600136 18754296172 18765941184 :=
  .leaf slice bounds.1

end Direct300.S1612
