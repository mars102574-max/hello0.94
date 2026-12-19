import Direct300.Schedule

namespace Direct300.S8218

def slice : Slice := ⟨28317894779, 28321186033, 95677150550, 95688794500, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205704 := by decide +kernel

def plan : Schedule 28317894779 28321186033 95677150550 95688794500 :=
  .leaf slice bounds.1

end Direct300.S8218
