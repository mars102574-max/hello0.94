import Direct300.Schedule

namespace Direct300.S4727

def slice : Slice := ⟨16702238479, 16705609797, 55028123175, 55039767123, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210708 := by decide +kernel

def plan : Schedule 16702238479 16705609797 55028123175 55039767123 :=
  .leaf slice bounds.1

end Direct300.S4727
