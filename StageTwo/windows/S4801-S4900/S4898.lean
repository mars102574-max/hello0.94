import Direct300.Schedule

namespace Direct300.S4898

def slice : Slice := ⟨17278284042, 17281650102, 57019238524, 57030882475, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210379 := by decide +kernel

def plan : Schedule 17278284042 17281650102 57019238524 57030882475 :=
  .leaf slice bounds.1

end Direct300.S4898
