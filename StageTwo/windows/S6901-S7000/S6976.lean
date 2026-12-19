import Direct300.Schedule

namespace Direct300.S6976

def slice : Slice := ⟨24216085872, 24219400457, 81215365390, 81227009339, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207162 := by decide +kernel

def plan : Schedule 24216085872 24219400457 81215365390 81227009339 :=
  .leaf slice bounds.1

end Direct300.S6976
