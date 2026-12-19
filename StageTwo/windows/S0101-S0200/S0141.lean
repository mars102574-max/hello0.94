import Direct300.Schedule

namespace Direct300.S0141

def slice : Slice := ⟨590526324, 594512257, 1631455690, 1643104203, 11648513⟩

theorem bounds : slice.Valid ∧ slice.pages = 249121 := by decide +kernel

def plan : Schedule 590526324 594512257 1631455690 1643104203 :=
  .leaf slice bounds.1

end Direct300.S0141
