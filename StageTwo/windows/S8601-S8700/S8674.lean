import Direct300.Schedule

namespace Direct300.S8674

def slice : Slice := ⟨29816956278, 29820239913, 100986791481, 100998435431, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205228 := by decide +kernel

def plan : Schedule 29816956278 29820239913 100986791481 100998435431 :=
  .leaf slice bounds.1

end Direct300.S8674
