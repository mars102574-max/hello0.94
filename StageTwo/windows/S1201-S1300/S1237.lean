import Direct300.Schedule

namespace Direct300.S1237

def slice : Slice := ⟨4654177740, 4657760261, 14387417638, 14399062648, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223908 := by decide +kernel

def plan : Schedule 4654177740 4657760261 14387417638 14399062648 :=
  .leaf slice bounds.1

end Direct300.S1237
