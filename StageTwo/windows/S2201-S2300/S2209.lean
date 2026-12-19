import Direct300.Schedule

namespace Direct300.S2209

def slice : Slice := ⟨8085799179, 8089287392, 25706366802, 25718011811, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218014 := by decide +kernel

def plan : Schedule 8085799179 8089287392 25706366802 25718011811 :=
  .leaf slice bounds.1

end Direct300.S2209
