import Direct300.Schedule

namespace Direct300.S1634

def slice : Slice := ⟨6066892578, 6070429213, 19010486379, 19022131391, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 221040 := by decide +kernel

def plan : Schedule 6066892578 6070429213 19010486379 19022131391 :=
  .leaf slice bounds.1

end Direct300.S1634
