import Direct300.Schedule

namespace Direct300.S8219

def slice : Slice := ⟨28321186033, 28324477270, 95688794500, 95700438450, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205703 := by decide +kernel

def plan : Schedule 28321186033 28324477270 95688794500 95700438450 :=
  .leaf slice bounds.1

end Direct300.S8219
