import Direct300.Schedule

namespace Direct300.S6108

def slice : Slice := ⟨21330901203, 21334234947, 71108417306, 71120061255, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208359 := by decide +kernel

def plan : Schedule 21330901203 21334234947 71108417306 71120061255 :=
  .leaf slice bounds.1

end Direct300.S6108
