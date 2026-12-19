import Direct300.Schedule

namespace Direct300.S0569

def slice : Slice := ⟨2224975146, 2228687730, 6616701221, 6628333190, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 232037 := by decide +kernel

def plan : Schedule 2224975146 2228687730 6616701221 6628333190 :=
  .leaf slice bounds.1

end Direct300.S0569
