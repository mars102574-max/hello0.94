import Direct300.Schedule

namespace Direct300.S6466

def slice : Slice := ⟨22522895697, 22526221202, 75276951190, 75288595140, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207845 := by decide +kernel

def plan : Schedule 22522895697 22526221202 75276951190 75288595140 :=
  .leaf slice bounds.1

end Direct300.S6466
