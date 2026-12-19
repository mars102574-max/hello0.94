import Direct300.Schedule

namespace Direct300.S6829

def slice : Slice := ⟨23728616577, 23731934219, 79503704825, 79515348776, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207353 := by decide +kernel

def plan : Schedule 23728616577 23731934219 79503704825 79515348776 :=
  .leaf slice bounds.1

end Direct300.S6829
