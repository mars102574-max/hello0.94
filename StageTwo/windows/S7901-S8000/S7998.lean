import Direct300.Schedule

namespace Direct300.S7998

def slice : Slice := ⟨27593396457, 27596691553, 93115481683, 93127125632, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205944 := by decide +kernel

def plan : Schedule 27593396457 27596691553 93115481683 93127125632 :=
  .leaf slice bounds.1

end Direct300.S7998
