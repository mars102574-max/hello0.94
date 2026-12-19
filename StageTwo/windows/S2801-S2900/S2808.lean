import Direct300.Schedule

namespace Direct300.S2808

def slice : Slice := ⟨10163502262, 10166952862, 32681727449, 32693372461, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 215663 := by decide +kernel

def plan : Schedule 10163502262 10166952862 32681727449 32693372461 :=
  .leaf slice bounds.1

end Direct300.S2808
