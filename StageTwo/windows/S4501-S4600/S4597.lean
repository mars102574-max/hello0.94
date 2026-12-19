import Direct300.Schedule

namespace Direct300.S4597

def slice : Slice := ⟨16263697385, 16267072841, 53514409754, 53526053701, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210966 := by decide +kernel

def plan : Schedule 16263697385 16267072841 53514409754 53526053701 :=
  .leaf slice bounds.1

end Direct300.S4597
