import Direct300.Schedule

namespace Direct300.S0880

def slice : Slice := ⟨3366797683, 3370433814, 10234243772, 10245875743, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 227259 := by decide +kernel

def plan : Schedule 3366797683 3370433814 10234243772 10245875743 :=
  .leaf slice bounds.1

end Direct300.S0880
