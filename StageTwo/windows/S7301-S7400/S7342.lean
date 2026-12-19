import Direct300.Schedule

namespace Direct300.S7342

def slice : Slice := ⟨25427876456, 25431183725, 85477050872, 85488694822, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206705 := by decide +kernel

def plan : Schedule 25427876456 25431183725 85477050872 85488694822 :=
  .leaf slice bounds.1

end Direct300.S7342
