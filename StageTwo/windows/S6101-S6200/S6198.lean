import Direct300.Schedule

namespace Direct300.S6198

def slice : Slice := ⟨21630843588, 21634175212, 72156372752, 72168016700, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208227 := by decide +kernel

def plan : Schedule 21630843588 21634175212 72156372752 72168016700 :=
  .leaf slice bounds.1

end Direct300.S6198
