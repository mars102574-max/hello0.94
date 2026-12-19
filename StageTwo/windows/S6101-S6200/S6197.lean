import Direct300.Schedule

namespace Direct300.S6197

def slice : Slice := ⟨21627511940, 21630843588, 72144728802, 72156372752, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208228 := by decide +kernel

def plan : Schedule 21627511940 21630843588 72144728802 72156372752 :=
  .leaf slice bounds.1

end Direct300.S6197
