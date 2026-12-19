import Direct300.Schedule

namespace Direct300.S1881

def slice : Slice := ⟨6937568550, 6941082414, 21886803709, 21898448719, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219617 := by decide +kernel

def plan : Schedule 6937568550 6941082414 21886803709 21898448719 :=
  .leaf slice bounds.1

end Direct300.S1881
