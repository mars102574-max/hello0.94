import Direct300.Schedule

namespace Direct300.S0462

def slice : Slice := ⟨1825772770, 1829522988, 5372080473, 5383712441, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 234389 := by decide +kernel

def plan : Schedule 1825772770 1829522988 5372080473 5383712441 :=
  .leaf slice bounds.1

end Direct300.S0462
