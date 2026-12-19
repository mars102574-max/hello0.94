import Direct300.Schedule

namespace Direct300.S6597

def slice : Slice := ⟨22958348187, 22961670800, 76802308564, 76813952514, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207664 := by decide +kernel

def plan : Schedule 22958348187 22961670800 76802308564 76813952514 :=
  .leaf slice bounds.1

end Direct300.S6597
