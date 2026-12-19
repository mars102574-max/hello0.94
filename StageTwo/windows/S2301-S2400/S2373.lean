import Direct300.Schedule

namespace Direct300.S2373

def slice : Slice := ⟨8656932193, 8660409095, 27616148350, 27627793359, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217307 := by decide +kernel

def plan : Schedule 8656932193 8660409095 27616148350 27627793359 :=
  .leaf slice bounds.1

end Direct300.S2373
