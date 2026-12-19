import Direct300.Schedule

namespace Direct300.S1885

def slice : Slice := ⟨6951623492, 6955137014, 21933383746, 21945028756, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219596 := by decide +kernel

def plan : Schedule 6951623492 6955137014 21933383746 21945028756 :=
  .leaf slice bounds.1

end Direct300.S1885
