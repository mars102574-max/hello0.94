import Direct300.Schedule

namespace Direct300.S7587

def slice : Slice := ⟨26237583078, 26240885668, 88329818476, 88341462426, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206412 := by decide +kernel

def plan : Schedule 26237583078 26240885668 88329818476 88341462426 :=
  .leaf slice bounds.1

end Direct300.S7587
