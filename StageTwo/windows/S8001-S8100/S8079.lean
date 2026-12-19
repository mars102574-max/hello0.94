import Direct300.Schedule

namespace Direct300.S8079

def slice : Slice := ⟨27860241999, 27863535667, 94058641585, 94070285533, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205855 := by decide +kernel

def plan : Schedule 27860241999 27863535667 94058641585 94070285533 :=
  .leaf slice bounds.1

end Direct300.S8079
