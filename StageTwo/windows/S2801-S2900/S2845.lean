import Direct300.Schedule

namespace Direct300.S2845

def slice : Slice := ⟨10291137814, 10294586384, 33112592799, 33124237809, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215536 := by decide +kernel

def plan : Schedule 10291137814 10294586384 33112592799 33124237809 :=
  .leaf slice bounds.1

end Direct300.S2845
