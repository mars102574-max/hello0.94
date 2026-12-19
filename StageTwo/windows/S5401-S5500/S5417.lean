import Direct300.Schedule

namespace Direct300.S5417

def slice : Slice := ⟨19021361099, 19024712341, 63062448264, 63074092214, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209453 := by decide +kernel

def plan : Schedule 19021361099 19024712341 63062448264 63074092214 :=
  .leaf slice bounds.1

end Direct300.S5417
