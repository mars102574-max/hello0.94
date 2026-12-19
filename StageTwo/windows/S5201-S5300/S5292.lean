import Direct300.Schedule

namespace Direct300.S5292

def slice : Slice := ⟨18602241104, 18605595769, 61606954591, 61618598539, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209667 := by decide +kernel

def plan : Schedule 18602241104 18605595769 61606954591 61618598539 :=
  .leaf slice bounds.1

end Direct300.S5292
