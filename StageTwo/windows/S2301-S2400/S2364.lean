import Direct300.Schedule

namespace Direct300.S2364

def slice : Slice := ⟨8625637085, 8629114585, 27511343265, 27522988273, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217344 := by decide +kernel

def plan : Schedule 8625637085 8629114585 27511343265 27522988273 :=
  .leaf slice bounds.1

end Direct300.S2364
