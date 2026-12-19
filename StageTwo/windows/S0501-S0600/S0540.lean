import Direct300.Schedule

namespace Direct300.S0540

def slice : Slice := ⟨2117170767, 2120892733, 6279374103, 6291006072, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 232623 := by decide +kernel

def plan : Schedule 2117170767 2120892733 6279374103 6291006072 :=
  .leaf slice bounds.1

end Direct300.S0540
