import Direct300.Schedule

namespace Direct300.S6244

def slice : Slice := ⟨21784074189, 21787404743, 72691994424, 72703638375, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208160 := by decide +kernel

def plan : Schedule 21784074189 21787404743 72691994424 72703638375 :=
  .leaf slice bounds.1

end Direct300.S6244
