import Direct300.Schedule

namespace Direct300.S6949

def slice : Slice := ⟨24126584298, 24129899439, 80900978756, 80912622706, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207197 := by decide +kernel

def plan : Schedule 24126584298 24129899439 80900978756 80912622706 :=
  .leaf slice bounds.1

end Direct300.S6949
