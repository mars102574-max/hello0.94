import Direct300.Schedule

namespace Direct300.S6227

def slice : Slice := ⟨21727451224, 21730782172, 72494047285, 72505691233, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208185 := by decide +kernel

def plan : Schedule 21727451224 21730782172 72494047285 72505691233 :=
  .leaf slice bounds.1

end Direct300.S6227
