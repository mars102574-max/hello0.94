import Direct300.Schedule

namespace Direct300.S1374

def slice : Slice := ⟨5143773462, 5147338530, 15982783930, 15994428939, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222817 := by decide +kernel

def plan : Schedule 5143773462 5147338530 15982783930 15994428939 :=
  .leaf slice bounds.1

end Direct300.S1374
