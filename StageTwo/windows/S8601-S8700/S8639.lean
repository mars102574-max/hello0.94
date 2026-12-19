import Direct300.Schedule

namespace Direct300.S8639

def slice : Slice := ⟨29702018824, 29705303028, 100579253250, 100590897199, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205263 := by decide +kernel

def plan : Schedule 29702018824 29705303028 100579253250 100590897199 :=
  .leaf slice bounds.1

end Direct300.S8639
