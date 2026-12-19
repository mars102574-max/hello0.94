import Direct300.Schedule

namespace Direct300.S1633

def slice : Slice := ⟨6063355845, 6066892578, 18998841373, 19010486379, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 221046 := by decide +kernel

def plan : Schedule 6063355845 6066892578 18998841373 19010486379 :=
  .leaf slice bounds.1

end Direct300.S1633
