import Direct300.Schedule

namespace Direct300.S5342

def slice : Slice := ⟨18769940501, 18773293786, 62189152060, 62200796010, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209581 := by decide +kernel

def plan : Schedule 18769940501 18773293786 62189152060 62200796010 :=
  .leaf slice bounds.1

end Direct300.S5342
