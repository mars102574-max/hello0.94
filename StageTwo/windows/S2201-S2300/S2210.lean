import Direct300.Schedule

namespace Direct300.S2210

def slice : Slice := ⟨8089287392, 8092775533, 25718011811, 25729656822, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218009 := by decide +kernel

def plan : Schedule 8089287392 8092775533 25718011811 25729656822 :=
  .leaf slice bounds.1

end Direct300.S2210
