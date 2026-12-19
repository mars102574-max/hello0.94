import Direct300.Schedule

namespace Direct300.S8262

def slice : Slice := ⟨28462693711, 28465984210, 96189484325, 96201128274, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205657 := by decide +kernel

def plan : Schedule 28462693711 28465984210 96189484325 96201128274 :=
  .leaf slice bounds.1

end Direct300.S8262
