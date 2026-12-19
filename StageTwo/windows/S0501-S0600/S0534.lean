import Direct300.Schedule

namespace Direct300.S0534

def slice : Slice := ⟨2094831948, 2098555924, 6209582284, 6221214254, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 232749 := by decide +kernel

def plan : Schedule 2094831948 2098555924 6209582284 6221214254 :=
  .leaf slice bounds.1

end Direct300.S0534
