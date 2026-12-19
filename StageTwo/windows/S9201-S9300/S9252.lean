import Direct300.Schedule

namespace Direct300.S9252

def slice : Slice := ⟨31712253780, 31715528358, 107716994237, 107728638188, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204662 := by decide +kernel

def plan : Schedule 31712253780 31715528358 107716994237 107728638188 :=
  .leaf slice bounds.1

end Direct300.S9252
