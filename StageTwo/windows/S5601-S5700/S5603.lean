import Direct300.Schedule

namespace Direct300.S5603

def slice : Slice := ⟨19644232459, 19647578762, 65228222855, 65239866803, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209144 := by decide +kernel

def plan : Schedule 19644232459 19647578762 65228222855 65239866803 :=
  .leaf slice bounds.1

end Direct300.S5603
