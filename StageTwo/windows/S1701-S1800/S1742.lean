import Direct300.Schedule

namespace Direct300.S1742

def slice : Slice := ⟨6448286766, 6451813011, 20268147400, 20279792407, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 220391 := by decide +kernel

def plan : Schedule 6448286766 6451813011 20268147400 20279792407 :=
  .leaf slice bounds.1

end Direct300.S1742
