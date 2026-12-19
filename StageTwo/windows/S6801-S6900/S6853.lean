import Direct300.Schedule

namespace Direct300.S6853

def slice : Slice := ⟨23808234171, 23811551308, 79783159614, 79794803561, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207322 := by decide +kernel

def plan : Schedule 23808234171 23811551308 79783159614 79794803561 :=
  .leaf slice bounds.1

end Direct300.S6853
