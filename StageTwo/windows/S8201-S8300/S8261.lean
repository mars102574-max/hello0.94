import Direct300.Schedule

namespace Direct300.S8261

def slice : Slice := ⟨28459403195, 28462693711, 96177840377, 96189484325, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205658 := by decide +kernel

def plan : Schedule 28459403195 28462693711 96177840377 96189484325 :=
  .leaf slice bounds.1

end Direct300.S8261
