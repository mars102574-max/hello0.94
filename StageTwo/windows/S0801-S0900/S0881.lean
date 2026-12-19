import Direct300.Schedule

namespace Direct300.S0881

def slice : Slice := ⟨3370433814, 3374069749, 10245875743, 10257507712, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 227246 := by decide +kernel

def plan : Schedule 3370433814 3374069749 10245875743 10257507712 :=
  .leaf slice bounds.1

end Direct300.S0881
