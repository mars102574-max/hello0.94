import Direct300.Schedule

namespace Direct300.S0458

def slice : Slice := ⟨1810767934, 1814519739, 5325552592, 5337184562, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 234488 := by decide +kernel

def plan : Schedule 1810767934 1814519739 5325552592 5337184562 :=
  .leaf slice bounds.1

end Direct300.S0458
