import Direct300.Schedule

namespace Direct300.S5343

def slice : Slice := ⟨18773293786, 18776647044, 62200796010, 62212439959, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209579 := by decide +kernel

def plan : Schedule 18773293786 18776647044 62200796010 62212439959 :=
  .leaf slice bounds.1

end Direct300.S5343
