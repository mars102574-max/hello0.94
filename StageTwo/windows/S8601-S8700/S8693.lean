import Direct300.Schedule

namespace Direct300.S8693

def slice : Slice := ⟨29879342564, 29882625891, 101208026519, 101219670469, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205208 := by decide +kernel

def plan : Schedule 29879342564 29882625891 101208026519 101219670469 :=
  .leaf slice bounds.1

end Direct300.S8693
