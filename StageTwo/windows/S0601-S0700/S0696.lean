import Direct300.Schedule

namespace Direct300.S0696

def slice : Slice := ⟨2694140609, 2697817485, 8093961362, 8105593331, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 229805 := by decide +kernel

def plan : Schedule 2694140609 2697817485 8093961362 8105593331 :=
  .leaf slice bounds.1

end Direct300.S0696
