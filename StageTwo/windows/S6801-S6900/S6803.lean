import Direct300.Schedule

namespace Direct300.S6803

def slice : Slice := ⟨23642350511, 23645668700, 79200962142, 79212606090, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207387 := by decide +kernel

def plan : Schedule 23642350511 23645668700 79200962142 79212606090 :=
  .leaf slice bounds.1

end Direct300.S6803
