import Direct300.Schedule

namespace Direct300.S5139

def slice : Slice := ⟨18088647072, 18092006049, 59825430332, 59837074282, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209937 := by decide +kernel

def plan : Schedule 18088647072 18092006049 59825430332 59837074282 :=
  .leaf slice bounds.1

end Direct300.S5139
