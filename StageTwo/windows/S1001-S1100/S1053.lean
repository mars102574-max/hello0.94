import Direct300.Schedule

namespace Direct300.S1053

def slice : Slice := ⟨3993131238, 3996736779, 12246574516, 12258206485, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 225347 := by decide +kernel

def plan : Schedule 3993131238 3996736779 12246574516 12258206485 :=
  .leaf slice bounds.1

end Direct300.S1053
