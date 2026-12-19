import Direct300.Schedule

namespace Direct300.S0641

def slice : Slice := ⟨2491512123, 2495203509, 7454203032, 7465835001, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 230712 := by decide +kernel

def plan : Schedule 2491512123 2495203509 7454203032 7465835001 :=
  .leaf slice bounds.1

end Direct300.S0641
