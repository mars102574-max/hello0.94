import Direct300.Schedule

namespace Direct300.S0570

def slice : Slice := ⟨2228687730, 2232400000, 6628333190, 6639965159, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 232017 := by decide +kernel

def plan : Schedule 2228687730 2232400000 6628333190 6639965159 :=
  .leaf slice bounds.1

end Direct300.S0570
