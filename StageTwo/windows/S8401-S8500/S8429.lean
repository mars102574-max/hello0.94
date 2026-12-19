import Direct300.Schedule

namespace Direct300.S8429

def slice : Slice := ⟨29011971637, 29015259310, 98134023876, 98145667826, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205480 := by decide +kernel

def plan : Schedule 29011971637 29015259310 98134023876 98145667826 :=
  .leaf slice bounds.1

end Direct300.S8429
