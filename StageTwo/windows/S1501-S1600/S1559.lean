import Direct300.Schedule

namespace Direct300.S1559

def slice : Slice := ⟨5801356199, 5804900498, 18137110675, 18148755684, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221519 := by decide +kernel

def plan : Schedule 5801356199 5804900498 18137110675 18148755684 :=
  .leaf slice bounds.1

end Direct300.S1559
