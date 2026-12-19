import Direct300.Schedule

namespace Direct300.S7190

def slice : Slice := ⟨24924943737, 24928253995, 83707170561, 83718814510, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206892 := by decide +kernel

def plan : Schedule 24924943737 24928253995 83707170561 83718814510 :=
  .leaf slice bounds.1

end Direct300.S7190
