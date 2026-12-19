import Direct300.Schedule

namespace Direct300.S4735

def slice : Slice := ⟨16729208149, 16732579217, 55121274769, 55132918719, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210692 := by decide +kernel

def plan : Schedule 16729208149 16732579217 55121274769 55132918719 :=
  .leaf slice bounds.1

end Direct300.S4735
