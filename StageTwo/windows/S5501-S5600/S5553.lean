import Direct300.Schedule

namespace Direct300.S5553

def slice : Slice := ⟨19476883945, 19480231558, 64646025385, 64657669333, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209226 := by decide +kernel

def plan : Schedule 19476883945 19480231558 64646025385 64657669333 :=
  .leaf slice bounds.1

end Direct300.S5553
