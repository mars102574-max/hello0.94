import Direct300.Schedule

namespace Direct300.S6195

def slice : Slice := ⟨21620848574, 21624180269, 72121440901, 72133084853, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208231 := by decide +kernel

def plan : Schedule 21620848574 21624180269 72121440901 72133084853 :=
  .leaf slice bounds.1

end Direct300.S6195
