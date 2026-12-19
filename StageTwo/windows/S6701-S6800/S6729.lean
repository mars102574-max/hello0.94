import Direct300.Schedule

namespace Direct300.S6729

def slice : Slice := ⟨23396745661, 23400065422, 78339309887, 78350953835, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207486 := by decide +kernel

def plan : Schedule 23396745661 23400065422 78339309887 78350953835 :=
  .leaf slice bounds.1

end Direct300.S6729
