import Direct300.Schedule

namespace Direct300.S1170

def slice : Slice := ⟨4413931633, 4417519448, 13607514963, 13619146930, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 224239 := by decide +kernel

def plan : Schedule 4413931633 4417519448 13607514963 13619146930 :=
  .leaf slice bounds.1

end Direct300.S1170
