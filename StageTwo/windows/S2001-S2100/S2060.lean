import Direct300.Schedule

namespace Direct300.S2060

def slice : Slice := ⟨7565233530, 7568732842, 23971260398, 23982905407, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218707 := by decide +kernel

def plan : Schedule 7565233530 7568732842 23971260398 23982905407 :=
  .leaf slice bounds.1

end Direct300.S2060
