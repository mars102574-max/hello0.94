import Direct300.Schedule

namespace Direct300.S7250

def slice : Slice := ⟨25123524134, 25126833204, 84405807527, 84417451476, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206817 := by decide +kernel

def plan : Schedule 25123524134 25126833204 84405807527 84417451476 :=
  .leaf slice bounds.1

end Direct300.S7250
