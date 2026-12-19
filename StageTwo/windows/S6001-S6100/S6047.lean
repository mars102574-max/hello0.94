import Direct300.Schedule

namespace Direct300.S6047

def slice : Slice := ⟨21127497761, 21130832961, 70398136389, 70409780339, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208450 := by decide +kernel

def plan : Schedule 21127497761 21130832961 70398136389 70409780339 :=
  .leaf slice bounds.1

end Direct300.S6047
