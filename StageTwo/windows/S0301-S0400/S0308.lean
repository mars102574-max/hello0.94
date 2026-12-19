import Direct300.Schedule

namespace Direct300.S0308

def slice : Slice := ⟨1241948977, 1245784043, 3578097264, 3589757531, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 239692 := by decide +kernel

def plan : Schedule 1241948977 1245784043 3578097264 3589757531 :=
  .leaf slice bounds.1

end Direct300.S0308
