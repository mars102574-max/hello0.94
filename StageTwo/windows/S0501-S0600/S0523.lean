import Direct300.Schedule

namespace Direct300.S0523

def slice : Slice := ⟨2053845794, 2057573519, 6081630618, 6093262587, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 232983 := by decide +kernel

def plan : Schedule 2053845794 2057573519 6081630618 6093262587 :=
  .leaf slice bounds.1

end Direct300.S0523
