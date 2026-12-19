import Direct300.Schedule

namespace Direct300.S0131

def slice : Slice := ⟨550584383, 554585521, 1514970554, 1526619067, 11648513⟩

theorem bounds : slice.Valid ∧ slice.pages = 250072 := by decide +kernel

def plan : Schedule 550584383 554585521 1514970554 1526619067 :=
  .leaf slice bounds.1

end Direct300.S0131
