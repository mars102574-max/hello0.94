import Direct300.Schedule

namespace Direct300.S6175

def slice : Slice := ⟨21554209770, 21557541932, 71888561916, 71900205863, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208261 := by decide +kernel

def plan : Schedule 21554209770 21557541932 71888561916 71900205863 :=
  .leaf slice bounds.1

end Direct300.S6175
