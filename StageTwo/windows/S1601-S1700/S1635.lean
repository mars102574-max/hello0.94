import Direct300.Schedule

namespace Direct300.S1635

def slice : Slice := ⟨6070429213, 6073965747, 19022131391, 19033776398, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 221034 := by decide +kernel

def plan : Schedule 6070429213 6073965747 19022131391 19033776398 :=
  .leaf slice bounds.1

end Direct300.S1635
