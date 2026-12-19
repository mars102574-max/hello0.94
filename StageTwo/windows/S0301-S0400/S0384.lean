import Direct300.Schedule

namespace Direct300.S0384

def slice : Slice := ⟨1531790581, 1535584056, 4464277501, 4475937769, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 237093 := by decide +kernel

def plan : Schedule 1531790581 1535584056 4464277501 4475937769 :=
  .leaf slice bounds.1

end Direct300.S0384
