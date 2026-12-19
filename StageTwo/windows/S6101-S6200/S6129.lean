import Direct300.Schedule

namespace Direct300.S6129

def slice : Slice := ⟨21400904848, 21404238094, 71352940242, 71364584190, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208328 := by decide +kernel

def plan : Schedule 21400904848 21404238094 71352940242 71364584190 :=
  .leaf slice bounds.1

end Direct300.S6129
