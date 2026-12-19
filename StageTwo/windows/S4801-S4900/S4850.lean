import Direct300.Schedule

namespace Direct300.S4850

def slice : Slice := ⟨17116677577, 17120045092, 56460328952, 56471972901, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210470 := by decide +kernel

def plan : Schedule 17116677577 17120045092 56460328952 56471972901 :=
  .leaf slice bounds.1

end Direct300.S4850
