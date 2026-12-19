import Direct300.Schedule

namespace Direct300.S1880

def slice : Slice := ⟨6934054601, 6937568550, 21875158699, 21886803709, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219622 := by decide +kernel

def plan : Schedule 6934054601 6937568550 21875158699 21886803709 :=
  .leaf slice bounds.1

end Direct300.S1880
