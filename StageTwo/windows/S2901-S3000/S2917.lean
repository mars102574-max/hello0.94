import Direct300.Schedule

namespace Direct300.S2917

def slice : Slice := ⟨10539296899, 10542741601, 33951033478, 33962678487, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215294 := by decide +kernel

def plan : Schedule 10539296899 10542741601 33951033478 33962678487 :=
  .leaf slice bounds.1

end Direct300.S2917
