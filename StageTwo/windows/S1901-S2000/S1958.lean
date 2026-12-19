import Direct300.Schedule

namespace Direct300.S1958

def slice : Slice := ⟨7207889632, 7211397059, 22783469436, 22795114446, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219215 := by decide +kernel

def plan : Schedule 7207889632 7211397059 22783469436 22795114446 :=
  .leaf slice bounds.1

end Direct300.S1958
