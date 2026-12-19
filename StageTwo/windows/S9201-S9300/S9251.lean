import Direct300.Schedule

namespace Direct300.S9251

def slice : Slice := ⟨31708979187, 31712253780, 107705350288, 107716994237, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204663 := by decide +kernel

def plan : Schedule 31708979187 31712253780 107705350288 107716994237 :=
  .leaf slice bounds.1

end Direct300.S9251
