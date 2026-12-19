import Direct300.Schedule

namespace Direct300.S5474

def slice : Slice := ⟨19212338883, 19215688592, 63726153383, 63737797331, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209357 := by decide +kernel

def plan : Schedule 19212338883 19215688592 63726153383 63737797331 :=
  .leaf slice bounds.1

end Direct300.S5474
