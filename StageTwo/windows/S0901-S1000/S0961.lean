import Direct300.Schedule

namespace Direct300.S0961

def slice : Slice := ⟨3660711667, 3664332728, 11176433311, 11188065282, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 226317 := by decide +kernel

def plan : Schedule 3660711667 3664332728 11176433311 11188065282 :=
  .leaf slice bounds.1

end Direct300.S0961
