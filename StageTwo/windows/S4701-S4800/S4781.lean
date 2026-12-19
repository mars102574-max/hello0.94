import Direct300.Schedule

namespace Direct300.S4781

def slice : Slice := ⟨16884244992, 16887614627, 55656896445, 55668540391, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 210603 := by decide +kernel

def plan : Schedule 16884244992 16887614627 55656896445 55668540391 :=
  .leaf slice bounds.1

end Direct300.S4781
