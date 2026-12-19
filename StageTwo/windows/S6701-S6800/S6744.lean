import Direct300.Schedule

namespace Direct300.S6744

def slice : Slice := ⟨23446539841, 23449859282, 78513969128, 78525613076, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207466 := by decide +kernel

def plan : Schedule 23446539841 23449859282 78513969128 78525613076 :=
  .leaf slice bounds.1

end Direct300.S6744
