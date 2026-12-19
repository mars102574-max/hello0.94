import Direct300.Schedule

namespace Direct300.S4669

def slice : Slice := ⟨16506648117, 16510021266, 54352774109, 54364418058, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210822 := by decide +kernel

def plan : Schedule 16506648117 16510021266 54352774109 54364418058 :=
  .leaf slice bounds.1

end Direct300.S4669
