import Direct300.Schedule

namespace Direct300.S4416

def slice : Slice := ⟨15652199644, 15655581079, 51406854910, 51418498860, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211340 := by decide +kernel

def plan : Schedule 15652199644 15655581079 51406854910 51418498860 :=
  .leaf slice bounds.1

end Direct300.S4416
