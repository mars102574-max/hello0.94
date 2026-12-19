import Direct300.Schedule

namespace Direct300.S4004

def slice : Slice := ⟨14255960601, 14259357010, 46609158726, 46620803737, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212276 := by decide +kernel

def plan : Schedule 14255960601 14259357010 46609158726 46620803737 :=
  .leaf slice bounds.1

end Direct300.S4004
