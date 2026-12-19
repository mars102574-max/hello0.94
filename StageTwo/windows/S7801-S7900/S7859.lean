import Direct300.Schedule

namespace Direct300.S7859

def slice : Slice := ⟨27135204632, 27138502215, 91496972712, 91508616664, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206099 := by decide +kernel

def plan : Schedule 27135204632 27138502215 91496972712 91508616664 :=
  .leaf slice bounds.1

end Direct300.S7859
