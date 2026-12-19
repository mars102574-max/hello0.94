import Direct300.Schedule

namespace Direct300.S7021

def slice : Slice := ⟨24365221895, 24368535559, 81739343110, 81750987062, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207104 := by decide +kernel

def plan : Schedule 24365221895 24368535559 81739343110 81750987062 :=
  .leaf slice bounds.1

end Direct300.S7021
