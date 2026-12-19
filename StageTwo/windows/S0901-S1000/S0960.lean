import Direct300.Schedule

namespace Direct300.S0960

def slice : Slice := ⟨3657090429, 3660711667, 11164801341, 11176433311, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 226328 := by decide +kernel

def plan : Schedule 3657090429 3660711667 11164801341 11176433311 :=
  .leaf slice bounds.1

end Direct300.S0960
