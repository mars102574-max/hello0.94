import Direct300.Schedule

namespace Direct300.S0642

def slice : Slice := ⟨2495203509, 2498894620, 7465835001, 7477466973, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 230695 := by decide +kernel

def plan : Schedule 2495203509 2498894620 7465835001 7477466973 :=
  .leaf slice bounds.1

end Direct300.S0642
