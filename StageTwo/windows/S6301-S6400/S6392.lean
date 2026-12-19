import Direct300.Schedule

namespace Direct300.S6392

def slice : Slice := ⟨22276746143, 22280073310, 74415298936, 74426942886, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207948 := by decide +kernel

def plan : Schedule 22276746143 22280073310 74415298936 74426942886 :=
  .leaf slice bounds.1

end Direct300.S6392
