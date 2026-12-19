import Direct300.Schedule

namespace Direct300.S8145

def slice : Slice := ⟨28077586604, 28080879120, 94827142245, 94838786193, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205783 := by decide +kernel

def plan : Schedule 28077586604 28080879120 94827142245 94838786193 :=
  .leaf slice bounds.1

end Direct300.S8145
