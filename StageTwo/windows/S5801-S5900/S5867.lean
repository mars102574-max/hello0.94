import Direct300.Schedule

namespace Direct300.S5867

def slice : Slice := ⟨20526766514, 20530106105, 68302225499, 68313869448, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208725 := by decide +kernel

def plan : Schedule 20526766514 20530106105 68302225499 68313869448 :=
  .leaf slice bounds.1

end Direct300.S5867
