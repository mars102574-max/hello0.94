import Direct300.Schedule

namespace Direct300.S0539

def slice : Slice := ⟨2113448467, 2117170767, 6267742131, 6279374103, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 232644 := by decide +kernel

def plan : Schedule 2113448467 2117170767 6267742131 6279374103 :=
  .leaf slice bounds.1

end Direct300.S0539
