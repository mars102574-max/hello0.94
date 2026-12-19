import Direct300.Schedule

namespace Direct300.S1049

def slice : Slice := ⟨3978707465, 3982313650, 12200046638, 12211678608, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 225387 := by decide +kernel

def plan : Schedule 3978707465 3982313650 12200046638 12211678608 :=
  .leaf slice bounds.1

end Direct300.S1049
