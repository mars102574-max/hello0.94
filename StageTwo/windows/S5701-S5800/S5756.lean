import Direct300.Schedule

namespace Direct300.S5756

def slice : Slice := ⟨20155916666, 20159259038, 67009747114, 67021391062, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208899 := by decide +kernel

def plan : Schedule 20155916666 20159259038 67009747114 67021391062 :=
  .leaf slice bounds.1

end Direct300.S5756
