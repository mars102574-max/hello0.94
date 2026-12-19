import Direct300.Schedule

namespace Direct300.S6200

def slice : Slice := ⟨21637506813, 21640838391, 72179660650, 72191304600, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208224 := by decide +kernel

def plan : Schedule 21637506813 21640838391 72179660650 72191304600 :=
  .leaf slice bounds.1

end Direct300.S6200
