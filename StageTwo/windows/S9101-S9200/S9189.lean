import Direct300.Schedule

namespace Direct300.S9189

def slice : Slice := ⟨31505924781, 31509200316, 106983425424, 106995069374, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204721 := by decide +kernel

def plan : Schedule 31505924781 31509200316 106983425424 106995069374 :=
  .leaf slice bounds.1

end Direct300.S9189
