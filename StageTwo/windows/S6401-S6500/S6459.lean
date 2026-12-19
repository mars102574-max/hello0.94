import Direct300.Schedule

namespace Direct300.S6459

def slice : Slice := ⟨22499616538, 22502942199, 75195443547, 75207087495, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207854 := by decide +kernel

def plan : Schedule 22499616538 22502942199 75195443547 75207087495 :=
  .leaf slice bounds.1

end Direct300.S6459
