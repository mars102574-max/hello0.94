import Direct300.Schedule

namespace Direct300.S6746

def slice : Slice := ⟨23453178702, 23456498101, 78537257025, 78548900976, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207463 := by decide +kernel

def plan : Schedule 23453178702 23456498101 78537257025 78548900976 :=
  .leaf slice bounds.1

end Direct300.S6746
