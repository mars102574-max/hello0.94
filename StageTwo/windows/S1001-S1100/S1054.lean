import Direct300.Schedule

namespace Direct300.S1054

def slice : Slice := ⟨3996736779, 4000342160, 12258206485, 12269838456, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 225337 := by decide +kernel

def plan : Schedule 3996736779 4000342160 12258206485 12269838456 :=
  .leaf slice bounds.1

end Direct300.S1054
