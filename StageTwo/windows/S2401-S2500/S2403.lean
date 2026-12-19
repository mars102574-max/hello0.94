import Direct300.Schedule

namespace Direct300.S2403

def slice : Slice := ⟨8761210523, 8764685448, 27965498633, 27977143641, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217183 := by decide +kernel

def plan : Schedule 8761210523 8764685448 27965498633 27977143641 :=
  .leaf slice bounds.1

end Direct300.S2403
