import Direct300.Schedule

namespace Direct300.S8563

def slice : Slice := ⟨29452371475, 29455656924, 99694313095, 99705957045, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205341 := by decide +kernel

def plan : Schedule 29452371475 29455656924 99694313095 99705957045 :=
  .leaf slice bounds.1

end Direct300.S8563
