import Direct300.Schedule

namespace Direct300.S4629

def slice : Slice := ⟨16371696006, 16375070433, 53887016132, 53898660084, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210902 := by decide +kernel

def plan : Schedule 16371696006 16375070433 53887016132 53898660084 :=
  .leaf slice bounds.1

end Direct300.S4629
