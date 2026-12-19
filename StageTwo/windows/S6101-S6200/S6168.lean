import Direct300.Schedule

namespace Direct300.S6168

def slice : Slice := ⟨21530883972, 21534216299, 71807054268, 71818698217, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208271 := by decide +kernel

def plan : Schedule 21530883972 21534216299 71807054268 71818698217 :=
  .leaf slice bounds.1

end Direct300.S6168
