import Direct300.Schedule

namespace Direct300.S4705

def slice : Slice := ⟨16628061526, 16631433536, 54771956289, 54783600238, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210751 := by decide +kernel

def plan : Schedule 16628061526 16631433536 54771956289 54783600238 :=
  .leaf slice bounds.1

end Direct300.S4705
