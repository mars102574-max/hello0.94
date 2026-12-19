import Direct300.Schedule

namespace Direct300.S2800

def slice : Slice := ⟨10135895478, 10139346520, 32588567374, 32600212384, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215691 := by decide +kernel

def plan : Schedule 10135895478 10139346520 32588567374 32600212384 :=
  .leaf slice bounds.1

end Direct300.S2800
