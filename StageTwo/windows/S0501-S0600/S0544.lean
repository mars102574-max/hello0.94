import Direct300.Schedule

namespace Direct300.S0544

def slice : Slice := ⟨2132056638, 2135777278, 6325901980, 6337533950, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 232540 := by decide +kernel

def plan : Schedule 2132056638 2135777278 6325901980 6337533950 :=
  .leaf slice bounds.1

end Direct300.S0544
