import Direct300.Schedule

namespace Direct300.S7679

def slice : Slice := ⟨26541343107, 26544643982, 89401061821, 89412705772, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206305 := by decide +kernel

def plan : Schedule 26541343107 26544643982 89401061821 89412705772 :=
  .leaf slice bounds.1

end Direct300.S7679
