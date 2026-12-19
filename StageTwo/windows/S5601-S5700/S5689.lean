import Direct300.Schedule

namespace Direct300.S5689

def slice : Slice := ⟨19931919780, 19935263859, 66229602504, 66241246452, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209005 := by decide +kernel

def plan : Schedule 19931919780 19935263859 66229602504 66241246452 :=
  .leaf slice bounds.1

end Direct300.S5689
