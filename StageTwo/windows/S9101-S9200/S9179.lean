import Direct300.Schedule

namespace Direct300.S9179

def slice : Slice := ⟨31473168592, 31476444280, 106866985929, 106878629879, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204731 := by decide +kernel

def plan : Schedule 31473168592 31476444280 106866985929 106878629879 :=
  .leaf slice bounds.1

end Direct300.S9179
