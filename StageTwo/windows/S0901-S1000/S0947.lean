import Direct300.Schedule

namespace Direct300.S0947

def slice : Slice := ⟨3609998094, 3613621658, 11013585737, 11025217708, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 226473 := by decide +kernel

def plan : Schedule 3609998094 3613621658 11013585737 11025217708 :=
  .leaf slice bounds.1

end Direct300.S0947
