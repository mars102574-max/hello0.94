import Direct300.Schedule

namespace Direct300.S6173

def slice : Slice := ⟨21547545373, 21550877583, 71865274014, 71876917965, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208264 := by decide +kernel

def plan : Schedule 21547545373 21550877583 71865274014 71876917965 :=
  .leaf slice bounds.1

end Direct300.S6173
