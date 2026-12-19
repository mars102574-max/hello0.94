import Direct300.Schedule

namespace Direct300.S6827

def slice : Slice := ⟨23721981232, 23725298915, 79480416928, 79492060876, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207356 := by decide +kernel

def plan : Schedule 23721981232 23725298915 79480416928 79492060876 :=
  .leaf slice bounds.1

end Direct300.S6827
