import Direct300.Schedule

namespace Direct300.S1775

def slice : Slice := ⟨6564604147, 6568127357, 20652432713, 20664077718, 11645005⟩

theorem bounds : slice.Valid ∧ slice.pages = 220201 := by decide +kernel

def plan : Schedule 6564604147 6568127357 20652432713 20664077718 :=
  .leaf slice bounds.1

end Direct300.S1775
