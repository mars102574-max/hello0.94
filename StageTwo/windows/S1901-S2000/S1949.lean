import Direct300.Schedule

namespace Direct300.S1949

def slice : Slice := ⟨7176319106, 7179827271, 22678664350, 22690309361, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219261 := by decide +kernel

def plan : Schedule 7176319106 7179827271 22678664350 22690309361 :=
  .leaf slice bounds.1

end Direct300.S1949
