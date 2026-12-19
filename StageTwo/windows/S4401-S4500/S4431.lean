import Direct300.Schedule

namespace Direct300.S4431

def slice : Slice := ⟨15702917627, 15706298557, 51581514150, 51593158102, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 211309 := by decide +kernel

def plan : Schedule 15702917627 15706298557 51581514150 51593158102 :=
  .leaf slice bounds.1

end Direct300.S4431
