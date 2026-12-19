import Direct300.Schedule

namespace Direct300.S6745

def slice : Slice := ⟨23449859282, 23453178702, 78525613076, 78537257025, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207464 := by decide +kernel

def plan : Schedule 23449859282 23453178702 78525613076 78537257025 :=
  .leaf slice bounds.1

end Direct300.S6745
