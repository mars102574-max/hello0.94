import Direct300.Schedule

namespace Direct300.S0367

def slice : Slice := ⟨1467225912, 1471027853, 4266052974, 4277713241, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 237622 := by decide +kernel

def plan : Schedule 1467225912 1471027853 4266052974 4277713241 :=
  .leaf slice bounds.1

end Direct300.S0367
