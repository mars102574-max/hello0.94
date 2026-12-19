import Direct300.Schedule

namespace Direct300.S1674

def slice : Slice := ⟨6208280917, 6211813619, 19476286759, 19487931769, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220794 := by decide +kernel

def plan : Schedule 6208280917 6211813619 19476286759 19487931769 :=
  .leaf slice bounds.1

end Direct300.S1674
