import Direct300.Schedule

namespace Direct300.S0535

def slice : Slice := ⟨2098555924, 2102279563, 6221214254, 6232846223, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 232728 := by decide +kernel

def plan : Schedule 2098555924 2102279563 6221214254 6232846223 :=
  .leaf slice bounds.1

end Direct300.S0535
