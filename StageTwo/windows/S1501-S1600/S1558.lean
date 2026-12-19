import Direct300.Schedule

namespace Direct300.S1558

def slice : Slice := ⟨5797811795, 5801356199, 18125465665, 18137110675, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 221526 := by decide +kernel

def plan : Schedule 5797811795 5801356199 18125465665 18137110675 :=
  .leaf slice bounds.1

end Direct300.S1558
