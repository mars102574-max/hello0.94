import Direct300.Schedule

namespace Direct300.S5138

def slice : Slice := ⟨18085288066, 18088647072, 59813786381, 59825430332, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209938 := by decide +kernel

def plan : Schedule 18085288066 18088647072 59813786381 59825430332 :=
  .leaf slice bounds.1

end Direct300.S5138
