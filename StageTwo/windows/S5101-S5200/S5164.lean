import Direct300.Schedule

namespace Direct300.S5164

def slice : Slice := ⟨18172612920, 18175971183, 60116529065, 60128173014, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209892 := by decide +kernel

def plan : Schedule 18172612920 18175971183 60116529065 60128173014 :=
  .leaf slice bounds.1

end Direct300.S5164
