import Direct300.Schedule

namespace Direct300.S0586

def slice : Slice := ⟨2288046766, 2291754091, 6814444705, 6826076675, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 231708 := by decide +kernel

def plan : Schedule 2288046766 2291754091 6814444705 6826076675 :=
  .leaf slice bounds.1

end Direct300.S0586
