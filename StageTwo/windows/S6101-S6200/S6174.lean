import Direct300.Schedule

namespace Direct300.S6174

def slice : Slice := ⟨21550877583, 21554209770, 71876917965, 71888561916, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208262 := by decide +kernel

def plan : Schedule 21550877583 21554209770 71876917965 71888561916 :=
  .leaf slice bounds.1

end Direct300.S6174
