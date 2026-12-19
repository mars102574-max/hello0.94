import Direct300.Schedule

namespace Direct300.S5058

def slice : Slice := ⟨17816474290, 17819835607, 58882270428, 58893914379, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210083 := by decide +kernel

def plan : Schedule 17816474290 17819835607 58882270428 58893914379 :=
  .leaf slice bounds.1

end Direct300.S5058
