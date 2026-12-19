import Direct300.Schedule

namespace Direct300.S2537

def slice : Slice := ⟨9226278767, 9229745179, 29525929896, 29537574906, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216651 := by decide +kernel

def plan : Schedule 9226278767 9229745179 29525929896 29537574906 :=
  .leaf slice bounds.1

end Direct300.S2537
