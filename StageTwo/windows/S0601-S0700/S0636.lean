import Direct300.Schedule

namespace Direct300.S0636

def slice : Slice := ⟨2473051040, 2476743812, 7396043184, 7407675154, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 230799 := by decide +kernel

def plan : Schedule 2473051040 2476743812 7396043184 7407675154 :=
  .leaf slice bounds.1

end Direct300.S0636
