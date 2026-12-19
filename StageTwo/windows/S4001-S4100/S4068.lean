import Direct300.Schedule

namespace Direct300.S4068

def slice : Slice := ⟨14473255463, 14476649488, 47354439330, 47366084338, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212127 := by decide +kernel

def plan : Schedule 14473255463 14476649488 47354439330 47366084338 :=
  .leaf slice bounds.1

end Direct300.S4068
