import Direct300.Schedule

namespace Direct300.S6199

def slice : Slice := ⟨21634175212, 21637506813, 72168016700, 72179660650, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208226 := by decide +kernel

def plan : Schedule 21634175212 21637506813 72168016700 72179660650 :=
  .leaf slice bounds.1

end Direct300.S6199
