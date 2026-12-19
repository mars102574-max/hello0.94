import Direct300.Schedule

namespace Direct300.S9186

def slice : Slice := ⟨31496098084, 31499373665, 106948493574, 106960137525, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204724 := by decide +kernel

def plan : Schedule 31496098084 31499373665 106948493574 106960137525 :=
  .leaf slice bounds.1

end Direct300.S9186
