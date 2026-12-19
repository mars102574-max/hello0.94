import Direct300.Schedule

namespace Direct300.S7224

def slice : Slice := ⟨25037481379, 25040790963, 84103064840, 84114708790, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206849 := by decide +kernel

def plan : Schedule 25037481379 25040790963 84103064840 84114708790 :=
  .leaf slice bounds.1

end Direct300.S7224
