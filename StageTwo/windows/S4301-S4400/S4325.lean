import Direct300.Schedule

namespace Direct300.S4325

def slice : Slice := ⟨15344332503, 15347717353, 50347206754, 50358851762, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211554 := by decide +kernel

def plan : Schedule 15344332503 15347717353 50347206754 50358851762 :=
  .leaf slice bounds.1

end Direct300.S4325
