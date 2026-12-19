import Direct300.Schedule

namespace Direct300.S1968

def slice : Slice := ⟨7242960223, 7246466834, 22899919530, 22911564540, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219164 := by decide +kernel

def plan : Schedule 7242960223 7246466834 22899919530 22911564540 :=
  .leaf slice bounds.1

end Direct300.S1968
