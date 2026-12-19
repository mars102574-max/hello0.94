import Direct300.Schedule

namespace Direct300.S0159

def slice : Slice := ⟨662059281, 666020629, 1841128934, 1852777448, 11648514⟩

theorem bounds : slice.Valid ∧ slice.pages = 247585 := by decide +kernel

def plan : Schedule 662059281 666020629 1841128934 1852777448 :=
  .leaf slice bounds.1

end Direct300.S0159
