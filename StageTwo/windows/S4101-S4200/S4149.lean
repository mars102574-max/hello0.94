import Direct300.Schedule

namespace Direct300.S4149

def slice : Slice := ⟨14748052772, 14751443839, 48297685093, 48309330101, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211942 := by decide +kernel

def plan : Schedule 14748052772 14751443839 48297685093 48309330101 :=
  .leaf slice bounds.1

end Direct300.S4149
