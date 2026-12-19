import Direct300.Schedule

namespace Direct300.S5734

def slice : Slice := ⟨20082378054, 20085720985, 66753580226, 66765224176, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208934 := by decide +kernel

def plan : Schedule 20082378054 20085720985 66753580226 66765224176 :=
  .leaf slice bounds.1

end Direct300.S5734
