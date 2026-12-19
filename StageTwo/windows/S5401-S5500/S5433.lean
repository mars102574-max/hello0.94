import Direct300.Schedule

namespace Direct300.S5433

def slice : Slice := ⟨19074977726, 19078328536, 63248751455, 63260395405, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209426 := by decide +kernel

def plan : Schedule 19074977726 19078328536 63248751455 63260395405 :=
  .leaf slice bounds.1

end Direct300.S5433
