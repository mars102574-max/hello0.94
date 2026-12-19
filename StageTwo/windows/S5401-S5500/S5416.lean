import Direct300.Schedule

namespace Direct300.S5416

def slice : Slice := ⟨19018009831, 19021361099, 63050804317, 63062448264, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209455 := by decide +kernel

def plan : Schedule 19018009831 19021361099 63050804317 63062448264 :=
  .leaf slice bounds.1

end Direct300.S5416
