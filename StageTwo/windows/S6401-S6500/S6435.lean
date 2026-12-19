import Direct300.Schedule

namespace Direct300.S6435

def slice : Slice := ⟨22419793956, 22423120154, 74915988761, 74927632708, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207888 := by decide +kernel

def plan : Schedule 22419793956 22423120154 74915988761 74927632708 :=
  .leaf slice bounds.1

end Direct300.S6435
