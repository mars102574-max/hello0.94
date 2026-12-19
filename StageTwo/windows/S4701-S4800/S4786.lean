import Direct300.Schedule

namespace Direct300.S4786

def slice : Slice := ⟨16901092861, 16904462342, 55715116191, 55726760140, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210593 := by decide +kernel

def plan : Schedule 16901092861 16904462342 55715116191 55726760140 :=
  .leaf slice bounds.1

end Direct300.S4786
