import Direct300.Schedule

namespace Direct300.S6130

def slice : Slice := ⟨21404238094, 21407571317, 71364584190, 71376228140, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208327 := by decide +kernel

def plan : Schedule 21404238094 21407571317 71364584190 71376228140 :=
  .leaf slice bounds.1

end Direct300.S6130
