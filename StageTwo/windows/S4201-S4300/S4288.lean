import Direct300.Schedule

namespace Direct300.S4288

def slice : Slice := ⟨15219068688, 15222454822, 49916341404, 49927986413, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211634 := by decide +kernel

def plan : Schedule 15219068688 15222454822 49916341404 49927986413 :=
  .leaf slice bounds.1

end Direct300.S4288
