import Direct300.Schedule

namespace Direct300.S9188

def slice : Slice := ⟨31502649230, 31505924781, 106971781473, 106983425424, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204722 := by decide +kernel

def plan : Schedule 31502649230 31505924781 106971781473 106983425424 :=
  .leaf slice bounds.1

end Direct300.S9188
