import Direct300.Schedule

namespace Direct300.S4260

def slice : Slice := ⟨15124242745, 15127629859, 49590281140, 49601926150, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211695 := by decide +kernel

def plan : Schedule 15124242745 15127629859 49590281140 49601926150 :=
  .leaf slice bounds.1

end Direct300.S4260
