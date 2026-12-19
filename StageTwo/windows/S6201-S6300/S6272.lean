import Direct300.Schedule

namespace Direct300.S6272

def slice : Slice := ⟨21877320949, 21880650855, 73018025007, 73029668957, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208120 := by decide +kernel

def plan : Schedule 21877320949 21880650855 73018025007 73029668957 :=
  .leaf slice bounds.1

end Direct300.S6272
