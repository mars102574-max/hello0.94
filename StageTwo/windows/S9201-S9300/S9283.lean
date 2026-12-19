import Direct300.Schedule

namespace Direct300.S9283

def slice : Slice := ⟨31813758669, 31817032779, 108077956668, 108089600618, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204632 := by decide +kernel

def plan : Schedule 31813758669 31817032779 108077956668 108089600618 :=
  .leaf slice bounds.1

end Direct300.S9283
