import Direct300.Schedule

namespace Direct300.S1728

def slice : Slice := ⟨6398909541, 6402437093, 20105117268, 20116762276, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 220472 := by decide +kernel

def plan : Schedule 6398909541 6402437093 20105117268 20116762276 :=
  .leaf slice bounds.1

end Direct300.S1728
