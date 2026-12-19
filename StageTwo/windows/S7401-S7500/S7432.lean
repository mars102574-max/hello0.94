import Direct300.Schedule

namespace Direct300.S7432

def slice : Slice := ⟨25725453143, 25728758674, 86525006318, 86536650269, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206596 := by decide +kernel

def plan : Schedule 25725453143 25728758674 86525006318 86536650269 :=
  .leaf slice bounds.1

end Direct300.S7432
