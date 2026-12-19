import Direct300.Schedule

namespace Direct300.S4700

def slice : Slice := ⟨16611201003, 16614573170, 54713736542, 54725380489, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210761 := by decide +kernel

def plan : Schedule 16611201003 16614573170 54713736542 54725380489 :=
  .leaf slice bounds.1

end Direct300.S4700
