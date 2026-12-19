import Direct300.Schedule

namespace Direct300.S4714

def slice : Slice := ⟨16658408482, 16661780209, 54876751831, 54888395782, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210733 := by decide +kernel

def plan : Schedule 16658408482 16661780209 54876751831 54888395782 :=
  .leaf slice bounds.1

end Direct300.S4714
