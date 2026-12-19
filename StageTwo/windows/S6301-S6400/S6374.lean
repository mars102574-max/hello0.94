import Direct300.Schedule

namespace Direct300.S6374

def slice : Slice := ⟨22216853274, 22220180848, 74205707847, 74217351796, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207974 := by decide +kernel

def plan : Schedule 22216853274 22220180848 74205707847 74217351796 :=
  .leaf slice bounds.1

end Direct300.S6374
