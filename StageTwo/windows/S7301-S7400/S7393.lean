import Direct300.Schedule

namespace Direct300.S7393

def slice : Slice := ⟨25596522451, 25599828732, 86070892292, 86082536240, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206643 := by decide +kernel

def plan : Schedule 25596522451 25599828732 86070892292 86082536240 :=
  .leaf slice bounds.1

end Direct300.S7393
