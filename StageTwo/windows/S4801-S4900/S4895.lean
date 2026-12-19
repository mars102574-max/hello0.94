import Direct300.Schedule

namespace Direct300.S4895

def slice : Slice := ⟨17268185682, 17271551832, 56984306674, 56995950623, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210385 := by decide +kernel

def plan : Schedule 17268185682 17271551832 56984306674 56995950623 :=
  .leaf slice bounds.1

end Direct300.S4895
