import Direct300.Schedule

namespace Direct300.S1281

def slice : Slice := ⟨4811682577, 4815259272, 14899798052, 14911443062, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223544 := by decide +kernel

def plan : Schedule 4811682577 4815259272 14899798052 14911443062 :=
  .leaf slice bounds.1

end Direct300.S1281
