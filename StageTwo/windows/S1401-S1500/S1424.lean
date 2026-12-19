import Direct300.Schedule

namespace Direct300.S1424

def slice : Slice := ⟨5321881328, 5325440494, 16565034402, 16576679409, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 222448 := by decide +kernel

def plan : Schedule 5321881328 5325440494 16565034402 16576679409 :=
  .leaf slice bounds.1

end Direct300.S1424
