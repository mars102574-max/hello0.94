import Direct300.Schedule

namespace Direct300.S1052

def slice : Slice := ⟨3989525536, 3993131238, 12234942547, 12246574516, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 225357 := by decide +kernel

def plan : Schedule 3989525536 3993131238 12234942547 12246574516 :=
  .leaf slice bounds.1

end Direct300.S1052
