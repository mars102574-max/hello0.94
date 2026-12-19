import Direct300.Schedule

namespace Direct300.S1743

def slice : Slice := ⟨6451813011, 6455339164, 20279792407, 20291437418, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 220385 := by decide +kernel

def plan : Schedule 6451813011 6455339164 20279792407 20291437418 :=
  .leaf slice bounds.1

end Direct300.S1743
