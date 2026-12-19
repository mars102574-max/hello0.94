import Direct300.Schedule

namespace Direct300.S1758

def slice : Slice := ⟨6504695583, 6508220350, 20454467549, 20466112560, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 220298 := by decide +kernel

def plan : Schedule 6504695583 6508220350 20454467549 20466112560 :=
  .leaf slice bounds.1

end Direct300.S1758
