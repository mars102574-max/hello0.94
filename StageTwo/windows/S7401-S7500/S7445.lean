import Direct300.Schedule

namespace Direct300.S7445

def slice : Slice := ⟨25768423546, 25771728827, 86676377661, 86688021609, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206581 := by decide +kernel

def plan : Schedule 25768423546 25771728827 86676377661 86688021609 :=
  .leaf slice bounds.1

end Direct300.S7445
