import Direct300.Schedule

namespace Direct300.S1757

def slice : Slice := ⟨6501170725, 6504695583, 20442822542, 20454467549, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 220304 := by decide +kernel

def plan : Schedule 6501170725 6504695583 20442822542 20454467549 :=
  .leaf slice bounds.1

end Direct300.S1757
