import Direct300.Schedule

namespace Direct300.S4489

def slice : Slice := ⟨15898956195, 15902335187, 52256863218, 52268507166, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211187 := by decide +kernel

def plan : Schedule 15898956195 15902335187 52256863218 52268507166 :=
  .leaf slice bounds.1

end Direct300.S4489
