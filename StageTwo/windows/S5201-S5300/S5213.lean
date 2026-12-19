import Direct300.Schedule

namespace Direct300.S5213

def slice : Slice := ⟨18337134422, 18340491297, 60687082585, 60698726537, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209805 := by decide +kernel

def plan : Schedule 18337134422 18340491297 60687082585 60698726537 :=
  .leaf slice bounds.1

end Direct300.S5213
