import Direct300.Schedule

namespace Direct300.S6171

def slice : Slice := ⟨21540880883, 21544213140, 71841986116, 71853630066, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208267 := by decide +kernel

def plan : Schedule 21540880883 21544213140 71841986116 71853630066 :=
  .leaf slice bounds.1

end Direct300.S6171
