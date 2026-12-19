import Direct300.Schedule

namespace Direct300.S6683

def slice : Slice := ⟨23244013470, 23247334219, 77803688212, 77815332164, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207547 := by decide +kernel

def plan : Schedule 23244013470 23247334219 77803688212 77815332164 :=
  .leaf slice bounds.1

end Direct300.S6683
