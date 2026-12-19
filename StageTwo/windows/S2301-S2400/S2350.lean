import Direct300.Schedule

namespace Direct300.S2350

def slice : Slice := ⟨8576945069, 8580423505, 27348313132, 27359958141, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217403 := by decide +kernel

def plan : Schedule 8576945069 8580423505 27348313132 27359958141 :=
  .leaf slice bounds.1

end Direct300.S2350
