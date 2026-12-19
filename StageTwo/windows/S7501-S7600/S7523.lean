import Direct300.Schedule

namespace Direct300.S7523

def slice : Slice := ⟨26026178198, 26029481994, 87584605712, 87596249662, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206488 := by decide +kernel

def plan : Schedule 26026178198 26029481994 87584605712 87596249662 :=
  .leaf slice bounds.1

end Direct300.S7523
