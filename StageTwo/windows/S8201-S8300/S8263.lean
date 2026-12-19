import Direct300.Schedule

namespace Direct300.S8263

def slice : Slice := ⟨28465984210, 28469274692, 96201128274, 96212772224, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205656 := by decide +kernel

def plan : Schedule 28465984210 28469274692 96201128274 96212772224 :=
  .leaf slice bounds.1

end Direct300.S8263
