import Direct300.Schedule

namespace Direct300.S8282

def slice : Slice := ⟨28528500445, 28531790603, 96422363311, 96434007263, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205635 := by decide +kernel

def plan : Schedule 28528500445 28531790603 96422363311 96434007263 :=
  .leaf slice bounds.1

end Direct300.S8282
