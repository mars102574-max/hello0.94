import Direct300.Schedule

namespace Direct300.S6957

def slice : Slice := ⟨24153104848, 24156419825, 80994130349, 81005774301, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207187 := by decide +kernel

def plan : Schedule 24153104848 24156419825 80994130349 81005774301 :=
  .leaf slice bounds.1

end Direct300.S6957
