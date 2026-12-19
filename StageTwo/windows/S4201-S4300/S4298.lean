import Direct300.Schedule

namespace Direct300.S4298

def slice : Slice := ⟨15252928462, 15256314247, 50032791501, 50044436506, 11645005⟩

theorem bounds : slice.Valid ∧ slice.pages = 211612 := by decide +kernel

def plan : Schedule 15252928462 15256314247 50032791501 50044436506 :=
  .leaf slice bounds.1

end Direct300.S4298
