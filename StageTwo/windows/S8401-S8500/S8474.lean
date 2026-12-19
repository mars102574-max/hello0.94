import Direct300.Schedule

namespace Direct300.S8474

def slice : Slice := ⟨29159900376, 29163187298, 98658001598, 98669645548, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205433 := by decide +kernel

def plan : Schedule 29159900376 29163187298 98658001598 98669645548 :=
  .leaf slice bounds.1

end Direct300.S8474
