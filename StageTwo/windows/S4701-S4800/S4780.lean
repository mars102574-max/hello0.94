import Direct300.Schedule

namespace Direct300.S4780

def slice : Slice := ⟨16880875325, 16884244992, 55645252495, 55656896445, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210605 := by decide +kernel

def plan : Schedule 16880875325 16884244992 55645252495 55656896445 :=
  .leaf slice bounds.1

end Direct300.S4780
