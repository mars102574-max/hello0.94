import Direct300.Schedule

namespace Direct300.S5332

def slice : Slice := ⟨18736406135, 18739759696, 62072712564, 62084356517, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 209598 := by decide +kernel

def plan : Schedule 18736406135 18739759696 62072712564 62084356517 :=
  .leaf slice bounds.1

end Direct300.S5332
