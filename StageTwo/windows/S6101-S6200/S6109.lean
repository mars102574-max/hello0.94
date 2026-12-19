import Direct300.Schedule

namespace Direct300.S6109

def slice : Slice := ⟨21334234947, 21337568667, 71120061255, 71131705203, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208358 := by decide +kernel

def plan : Schedule 21334234947 21337568667 71120061255 71131705203 :=
  .leaf slice bounds.1

end Direct300.S6109
