import Direct300.Schedule

namespace Direct300.S4297

def slice : Slice := ⟨15249542641, 15252928462, 50021146490, 50032791501, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211614 := by decide +kernel

def plan : Schedule 15249542641 15252928462 50021146490 50032791501 :=
  .leaf slice bounds.1

end Direct300.S4297
