import Direct300.Schedule

namespace Direct300.S6441

def slice : Slice := ⟨22439750811, 22443076875, 74985852457, 74997496407, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207879 := by decide +kernel

def plan : Schedule 22439750811 22443076875 74985852457 74997496407 :=
  .leaf slice bounds.1

end Direct300.S6441
