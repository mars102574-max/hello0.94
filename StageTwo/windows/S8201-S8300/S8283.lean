import Direct300.Schedule

namespace Direct300.S8283

def slice : Slice := ⟨28531790603, 28535080743, 96434007263, 96445651210, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205634 := by decide +kernel

def plan : Schedule 28531790603 28535080743 96434007263 96445651210 :=
  .leaf slice bounds.1

end Direct300.S8283
