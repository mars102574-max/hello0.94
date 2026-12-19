import Direct300.Schedule

namespace Direct300.S6013

def slice : Slice := ⟨21014086651, 21017422669, 70002242113, 70013886060, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208502 := by decide +kernel

def plan : Schedule 21014086651 21017422669 70002242113 70013886060 :=
  .leaf slice bounds.1

end Direct300.S6013
