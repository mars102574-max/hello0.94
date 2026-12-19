import Direct300.Schedule

namespace Direct300.S1814

def slice : Slice := ⟨6701942448, 6705462150, 21106588079, 21118233087, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 219982 := by decide +kernel

def plan : Schedule 6701942448 6705462150 21106588079 21118233087 :=
  .leaf slice bounds.1

end Direct300.S1814
