import Direct300.Schedule

namespace Direct300.S8211

def slice : Slice := ⟨28294855519, 28298146893, 95595642906, 95607286854, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205711 := by decide +kernel

def plan : Schedule 28294855519 28298146893 95595642906 95607286854 :=
  .leaf slice bounds.1

end Direct300.S8211
