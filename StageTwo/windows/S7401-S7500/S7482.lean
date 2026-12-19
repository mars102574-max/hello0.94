import Direct300.Schedule

namespace Direct300.S7482

def slice : Slice := ⟨25890706226, 25894010801, 87107203787, 87118847738, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206536 := by decide +kernel

def plan : Schedule 25890706226 25894010801 87107203787 87118847738 :=
  .leaf slice bounds.1

end Direct300.S7482
