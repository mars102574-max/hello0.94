import Direct300.Schedule

namespace Direct300.S6941

def slice : Slice := ⟨24100062426, 24103377732, 80807827161, 80819471110, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207207 := by decide +kernel

def plan : Schedule 24100062426 24103377732 80807827161 80819471110 :=
  .leaf slice bounds.1

end Direct300.S6941
