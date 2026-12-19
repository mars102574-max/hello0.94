import Direct300.Schedule

namespace Direct300.S0411

def slice : Slice := ⟨1633965439, 1637737114, 4778850021, 4790481992, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 235730 := by decide +kernel

def plan : Schedule 1633965439 1637737114 4778850021 4790481992 :=
  .leaf slice bounds.1

end Direct300.S0411
