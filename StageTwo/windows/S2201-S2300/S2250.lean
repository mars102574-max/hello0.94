import Direct300.Schedule

namespace Direct300.S2250

def slice : Slice := ⟨8228757475, 8232242776, 26183812190, 26195457199, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217832 := by decide +kernel

def plan : Schedule 8228757475 8232242776 26183812190 26195457199 :=
  .leaf slice bounds.1

end Direct300.S2250
