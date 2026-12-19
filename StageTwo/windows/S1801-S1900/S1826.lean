import Direct300.Schedule

namespace Direct300.S1826

def slice : Slice := ⟨6744173027, 6747691667, 21246328192, 21257973202, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219915 := by decide +kernel

def plan : Schedule 6744173027 6747691667 21246328192 21257973202 :=
  .leaf slice bounds.1

end Direct300.S1826
