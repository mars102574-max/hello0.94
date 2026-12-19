import Direct300.Schedule

namespace Direct300.S2839

def slice : Slice := ⟨10270445251, 10273894148, 33042722743, 33054367754, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215557 := by decide +kernel

def plan : Schedule 10270445251 10273894148 33042722743 33054367754 :=
  .leaf slice bounds.1

end Direct300.S2839
