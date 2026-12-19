import Direct300.Schedule

namespace Direct300.S4628

def slice : Slice := ⟨16368321548, 16371696006, 53875372183, 53887016132, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210904 := by decide +kernel

def plan : Schedule 16368321548 16371696006 53875372183 53887016132 :=
  .leaf slice bounds.1

end Direct300.S4628
