import Direct300.Schedule

namespace Direct300.S9257

def slice : Slice := ⟨31728626518, 31731901021, 107775213982, 107786857934, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204657 := by decide +kernel

def plan : Schedule 31728626518 31731901021 107775213982 107786857934 :=
  .leaf slice bounds.1

end Direct300.S9257
