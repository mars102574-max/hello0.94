import Direct300.Schedule

namespace Direct300.S1418

def slice : Slice := ⟨5300523891, 5304083754, 16495164344, 16506809353, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222492 := by decide +kernel

def plan : Schedule 5300523891 5304083754 16495164344 16506809353 :=
  .leaf slice bounds.1

end Direct300.S1418
