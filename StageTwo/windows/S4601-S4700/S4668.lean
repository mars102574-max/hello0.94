import Direct300.Schedule

namespace Direct300.S4668

def slice : Slice := ⟨16503274936, 16506648117, 54341130160, 54352774109, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210824 := by decide +kernel

def plan : Schedule 16503274936 16506648117 54341130160 54352774109 :=
  .leaf slice bounds.1

end Direct300.S4668
