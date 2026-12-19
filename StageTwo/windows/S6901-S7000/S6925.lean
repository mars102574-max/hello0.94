import Direct300.Schedule

namespace Direct300.S6925

def slice : Slice := ⟨24047014712, 24050330349, 80621523969, 80633167917, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207228 := by decide +kernel

def plan : Schedule 24047014712 24050330349 80621523969 80633167917 :=
  .leaf slice bounds.1

end Direct300.S6925
