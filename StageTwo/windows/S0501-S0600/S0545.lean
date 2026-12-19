import Direct300.Schedule

namespace Direct300.S0545

def slice : Slice := ⟨2135777278, 2139497588, 6337533950, 6349165920, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 232520 := by decide +kernel

def plan : Schedule 2135777278 2139497588 6337533950 6349165920 :=
  .leaf slice bounds.1

end Direct300.S0545
