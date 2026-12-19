import Direct300.Schedule

namespace Direct300.S5037

def slice : Slice := ⟨17745879905, 17749241834, 58637747493, 58649391439, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 210121 := by decide +kernel

def plan : Schedule 17745879905 17749241834 58637747493 58649391439 :=
  .leaf slice bounds.1

end Direct300.S5037
