import Direct300.Schedule

namespace Direct300.S6656

def slice : Slice := ⟨23154345115, 23157666446, 77489301577, 77500945527, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207584 := by decide +kernel

def plan : Schedule 23154345115 23157666446 77489301577 77500945527 :=
  .leaf slice bounds.1

end Direct300.S6656
