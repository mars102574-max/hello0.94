import Direct300.Schedule

namespace Direct300.S0837

def slice : Slice := ⟨3210255946, 3213900704, 9734069080, 9745701046, 11631966⟩

theorem bounds : slice.Valid ∧ slice.pages = 227798 := by decide +kernel

def plan : Schedule 3210255946 3213900704 9734069080 9745701046 :=
  .leaf slice bounds.1

end Direct300.S0837
