import Direct300.Schedule

namespace Direct300.S7363

def slice : Slice := ⟨25497325028, 25500631889, 85721573809, 85733217757, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206679 := by decide +kernel

def plan : Schedule 25497325028 25500631889 85721573809 85733217757 :=
  .leaf slice bounds.1

end Direct300.S7363
