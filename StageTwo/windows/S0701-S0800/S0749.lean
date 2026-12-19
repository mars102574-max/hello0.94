import Direct300.Schedule

namespace Direct300.S0749

def slice : Slice := ⟨2888676592, 2892340626, 8710455751, 8722087723, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 229003 := by decide +kernel

def plan : Schedule 2888676592 2892340626 8710455751 8722087723 :=
  .leaf slice bounds.1

end Direct300.S0749
