import Direct300.Schedule

namespace Direct300.S0685

def slice : Slice := ⟨2653678219, 2657357894, 7966009696, 7977641666, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 229980 := by decide +kernel

def plan : Schedule 2653678219 2657357894 7966009696 7977641666 :=
  .leaf slice bounds.1

end Direct300.S0685
