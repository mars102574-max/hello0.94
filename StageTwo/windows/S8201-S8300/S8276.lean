import Direct300.Schedule

namespace Direct300.S8276

def slice : Slice := ⟨28508759143, 28512049402, 96352499618, 96364143565, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205642 := by decide +kernel

def plan : Schedule 28508759143 28512049402 96352499618 96364143565 :=
  .leaf slice bounds.1

end Direct300.S8276
