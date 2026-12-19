import Direct300.Schedule

namespace Direct300.S0686

def slice : Slice := ⟨2657357894, 2661037314, 7977641666, 7989273638, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 229964 := by decide +kernel

def plan : Schedule 2657357894 2661037314 7977641666 7989273638 :=
  .leaf slice bounds.1

end Direct300.S0686
