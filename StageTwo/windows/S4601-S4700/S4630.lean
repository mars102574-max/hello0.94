import Direct300.Schedule

namespace Direct300.S4630

def slice : Slice := ⟨16375070433, 16378444827, 53898660084, 53910304032, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210900 := by decide +kernel

def plan : Schedule 16375070433 16378444827 53898660084 53910304032 :=
  .leaf slice bounds.1

end Direct300.S4630
