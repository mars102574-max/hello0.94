import Direct300.Schedule

namespace Direct300.S2372

def slice : Slice := ⟨8653455224, 8656932193, 27604503338, 27616148350, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 217311 := by decide +kernel

def plan : Schedule 8653455224 8656932193 27604503338 27616148350 :=
  .leaf slice bounds.1

end Direct300.S2372
