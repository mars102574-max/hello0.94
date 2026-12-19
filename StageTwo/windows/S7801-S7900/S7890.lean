import Direct300.Schedule

namespace Direct300.S7890

def slice : Slice := ⟨27237421301, 27240718324, 91857935147, 91869579093, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206064 := by decide +kernel

def plan : Schedule 27237421301 27240718324 91857935147 91869579093 :=
  .leaf slice bounds.1

end Direct300.S7890
