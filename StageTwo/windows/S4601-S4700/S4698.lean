import Direct300.Schedule

namespace Direct300.S4698

def slice : Slice := ⟨16604456573, 16607828804, 54690448643, 54702092594, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210765 := by decide +kernel

def plan : Schedule 16604456573 16607828804 54690448643 54702092594 :=
  .leaf slice bounds.1

end Direct300.S4698
