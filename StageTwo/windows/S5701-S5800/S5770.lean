import Direct300.Schedule

namespace Direct300.S5770

def slice : Slice := ⟨20202707580, 20206049599, 67172762405, 67184406357, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208877 := by decide +kernel

def plan : Schedule 20202707580 20206049599 67172762405 67184406357 :=
  .leaf slice bounds.1

end Direct300.S5770
