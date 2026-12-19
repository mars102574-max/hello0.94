import Direct300.Schedule

namespace Direct300.S6297

def slice : Slice := ⟨21960561698, 21963891029, 73309123741, 73320767690, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208084 := by decide +kernel

def plan : Schedule 21960561698 21963891029 73309123741 73320767690 :=
  .leaf slice bounds.1

end Direct300.S6297
