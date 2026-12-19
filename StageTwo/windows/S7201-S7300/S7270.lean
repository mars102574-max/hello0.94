import Direct300.Schedule

namespace Direct300.S7270

def slice : Slice := ⟨25189701797, 25193010473, 84638686515, 84650330462, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206793 := by decide +kernel

def plan : Schedule 25189701797 25193010473 84638686515 84650330462 :=
  .leaf slice bounds.1

end Direct300.S7270
