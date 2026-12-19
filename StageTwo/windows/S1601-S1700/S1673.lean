import Direct300.Schedule

namespace Direct300.S1673

def slice : Slice := ⟨6204748118, 6208280917, 19464641748, 19476286759, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 220800 := by decide +kernel

def plan : Schedule 6204748118 6208280917 19464641748 19476286759 :=
  .leaf slice bounds.1

end Direct300.S1673
