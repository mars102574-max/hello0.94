import Direct300.Schedule

namespace Direct300.S1937

def slice : Slice := ⟨7134214705, 7137723859, 22538924239, 22550569247, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 219323 := by decide +kernel

def plan : Schedule 7134214705 7137723859 22538924239 22550569247 :=
  .leaf slice bounds.1

end Direct300.S1937
