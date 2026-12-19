import Direct300.Schedule

namespace Direct300.S6148

def slice : Slice := ⟨21464232490, 21467565288, 71574175281, 71585819231, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208300 := by decide +kernel

def plan : Schedule 21464232490 21467565288 71574175281 71585819231 :=
  .leaf slice bounds.1

end Direct300.S6148
