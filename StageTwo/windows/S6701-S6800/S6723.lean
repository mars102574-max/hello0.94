import Direct300.Schedule

namespace Direct300.S6723

def slice : Slice := ⟨23376826643, 23380146532, 78269446190, 78281090137, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207494 := by decide +kernel

def plan : Schedule 23376826643 23380146532 78269446190 78281090137 :=
  .leaf slice bounds.1

end Direct300.S6723
