import Direct300.Schedule

namespace Direct300.S1602

def slice : Slice := ⟨5953667298, 5957207154, 18637846081, 18649491088, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 221241 := by decide +kernel

def plan : Schedule 5953667298 5957207154 18637846081 18649491088 :=
  .leaf slice bounds.1

end Direct300.S1602
