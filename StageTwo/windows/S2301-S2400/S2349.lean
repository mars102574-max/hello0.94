import Direct300.Schedule

namespace Direct300.S2349

def slice : Slice := ⟨8573466566, 8576945069, 27336668123, 27348313132, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217407 := by decide +kernel

def plan : Schedule 8573466566 8576945069 27336668123 27348313132 :=
  .leaf slice bounds.1

end Direct300.S2349
