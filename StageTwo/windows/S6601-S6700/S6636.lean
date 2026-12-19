import Direct300.Schedule

namespace Direct300.S6636

def slice : Slice := ⟨23087913950, 23091235714, 77256422591, 77268066539, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207611 := by decide +kernel

def plan : Schedule 23087913950 23091235714 77256422591 77268066539 :=
  .leaf slice bounds.1

end Direct300.S6636
