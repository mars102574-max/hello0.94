import Direct300.Schedule

namespace Direct300.S6580

def slice : Slice := ⟨22901860420, 22905183405, 76604361423, 76616005374, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207687 := by decide +kernel

def plan : Schedule 22901860420 22905183405 76604361423 76616005374 :=
  .leaf slice bounds.1

end Direct300.S6580
