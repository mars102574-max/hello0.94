import Direct300.Schedule

namespace Direct300.S4851

def slice : Slice := ⟨17120045092, 17123412577, 56471972901, 56483616850, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210468 := by decide +kernel

def plan : Schedule 17120045092 17123412577 56471972901 56483616850 :=
  .leaf slice bounds.1

end Direct300.S4851
