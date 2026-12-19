import Direct300.Schedule

namespace Direct300.S6630

def slice : Slice := ⟨23067982909, 23071304804, 77186558893, 77198202845, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207619 := by decide +kernel

def plan : Schedule 23067982909 23071304804 77186558893 77198202845 :=
  .leaf slice bounds.1

end Direct300.S6630
