import Direct300.Schedule

namespace Direct300.S7999

def slice : Slice := ⟨27596691553, 27599986631, 93127125632, 93138769582, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205943 := by decide +kernel

def plan : Schedule 27596691553 27599986631 93127125632 93138769582 :=
  .leaf slice bounds.1

end Direct300.S7999
