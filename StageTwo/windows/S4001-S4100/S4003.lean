import Direct300.Schedule

namespace Direct300.S4003

def slice : Slice := ⟨14252564155, 14255960601, 46597513717, 46609158726, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212278 := by decide +kernel

def plan : Schedule 14252564155 14255960601 46597513717 46609158726 :=
  .leaf slice bounds.1

end Direct300.S4003
