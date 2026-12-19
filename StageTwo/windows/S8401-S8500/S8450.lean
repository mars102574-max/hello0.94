import Direct300.Schedule

namespace Direct300.S8450

def slice : Slice := ⟨29081009256, 29084296577, 98378546814, 98390190761, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205458 := by decide +kernel

def plan : Schedule 29081009256 29084296577 98378546814 98390190761 :=
  .leaf slice bounds.1

end Direct300.S8450
