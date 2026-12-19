import Direct300.Schedule

namespace Direct300.S4701

def slice : Slice := ⟨16614573170, 16617945307, 54725380489, 54737024442, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 210759 := by decide +kernel

def plan : Schedule 16614573170 16617945307 54725380489 54737024442 :=
  .leaf slice bounds.1

end Direct300.S4701
