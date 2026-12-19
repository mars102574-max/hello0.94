import Direct300.Schedule

namespace Direct300.S2385

def slice : Slice := ⟨8698650646, 8702126754, 27755888462, 27767533471, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217257 := by decide +kernel

def plan : Schedule 8698650646 8702126754 27755888462 27767533471 :=
  .leaf slice bounds.1

end Direct300.S2385
