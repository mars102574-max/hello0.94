import Direct300.Schedule

namespace Direct300.S2616

def slice : Slice := ⟨9499937356, 9503398975, 30445885642, 30457530649, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 216352 := by decide +kernel

def plan : Schedule 9499937356 9503398975 30445885642 30457530649 :=
  .leaf slice bounds.1

end Direct300.S2616
