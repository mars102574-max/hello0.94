import Direct300.Schedule

namespace Direct300.S5313

def slice : Slice := ⟨18672683256, 18676037340, 61851477525, 61863121475, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209631 := by decide +kernel

def plan : Schedule 18672683256 18676037340 61851477525 61863121475 :=
  .leaf slice bounds.1

end Direct300.S5313
