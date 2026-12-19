import Direct300.Schedule

namespace Direct300.S4487

def slice : Slice := ⟨15892198111, 15895577169, 52233575320, 52245219266, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 211192 := by decide +kernel

def plan : Schedule 15892198111 15895577169 52233575320 52245219266 :=
  .leaf slice bounds.1

end Direct300.S4487
