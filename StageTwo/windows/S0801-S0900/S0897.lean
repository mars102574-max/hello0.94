import Direct300.Schedule

namespace Direct300.S0897

def slice : Slice := ⟨3428585521, 3432218366, 10431987257, 10443619226, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 227053 := by decide +kernel

def plan : Schedule 3428585521 3432218366 10431987257 10443619226 :=
  .leaf slice bounds.1

end Direct300.S0897
