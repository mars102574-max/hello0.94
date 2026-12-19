import Direct300.Schedule

namespace Direct300.S0533

def slice : Slice := ⟨2091107635, 2094831948, 6197950315, 6209582284, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 232770 := by decide +kernel

def plan : Schedule 2091107635 2094831948 6197950315 6209582284 :=
  .leaf slice bounds.1

end Direct300.S0533
