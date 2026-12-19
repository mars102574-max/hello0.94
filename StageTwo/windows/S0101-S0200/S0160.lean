import Direct300.Schedule

namespace Direct300.S0160

def slice : Slice := ⟨666020629, 669980703, 1852777448, 1864425961, 11648513⟩

theorem bounds : slice.Valid ∧ slice.pages = 247505 := by decide +kernel

def plan : Schedule 666020629 669980703 1852777448 1864425961 :=
  .leaf slice bounds.1

end Direct300.S0160
