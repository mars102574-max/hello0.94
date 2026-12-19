import Direct300.Schedule

namespace Direct300.S0572

def slice : Slice := ⟨2236111957, 2239823601, 6651597129, 6663229099, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 231978 := by decide +kernel

def plan : Schedule 2236111957 2239823601 6651597129 6663229099 :=
  .leaf slice bounds.1

end Direct300.S0572
