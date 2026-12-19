import Direct300.Schedule

namespace Direct300.S5510

def slice : Slice := ⟨19332911604, 19336260354, 64145335560, 64156979510, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209297 := by decide +kernel

def plan : Schedule 19332911604 19336260354 64145335560 64156979510 :=
  .leaf slice bounds.1

end Direct300.S5510
