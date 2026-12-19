import Direct300.Schedule

namespace Direct300.S5336

def slice : Slice := ⟨18749820211, 18753173662, 62119288362, 62130932314, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209591 := by decide +kernel

def plan : Schedule 18749820211 18753173662 62119288362 62130932314 :=
  .leaf slice bounds.1

end Direct300.S5336
