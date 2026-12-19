import Direct300.Schedule

namespace Direct300.S6222

def slice : Slice := ⟨21710796132, 21714127197, 72435827535, 72447471486, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208192 := by decide +kernel

def plan : Schedule 21710796132 21714127197 72435827535 72447471486 :=
  .leaf slice bounds.1

end Direct300.S6222
