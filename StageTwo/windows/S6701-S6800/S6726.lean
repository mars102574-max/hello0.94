import Direct300.Schedule

namespace Direct300.S6726

def slice : Slice := ⟨23386786248, 23390106073, 78304378038, 78316021985, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207490 := by decide +kernel

def plan : Schedule 23386786248 23390106073 78304378038 78316021985 :=
  .leaf slice bounds.1

end Direct300.S6726
