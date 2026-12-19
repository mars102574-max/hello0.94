import Direct300.Schedule

namespace Direct300.S6579

def slice : Slice := ⟨22898537413, 22901860420, 76592717473, 76604361423, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207688 := by decide +kernel

def plan : Schedule 22898537413 22901860420 76592717473 76604361423 :=
  .leaf slice bounds.1

end Direct300.S6579
