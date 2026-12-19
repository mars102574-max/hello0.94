import Direct300.Schedule

namespace Direct300.S2404

def slice : Slice := ⟨8764685448, 8768160308, 27977143641, 27988788651, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217179 := by decide +kernel

def plan : Schedule 8764685448 8768160308 27977143641 27988788651 :=
  .leaf slice bounds.1

end Direct300.S2404
