import Direct300.Schedule

namespace Direct300.S7586

def slice : Slice := ⟨26234280470, 26237583078, 88318174526, 88329818476, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206413 := by decide +kernel

def plan : Schedule 26234280470 26237583078 88318174526 88329818476 :=
  .leaf slice bounds.1

end Direct300.S7586
