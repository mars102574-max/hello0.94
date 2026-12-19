import Direct300.Schedule

namespace Direct300.S1756

def slice : Slice := ⟨6497645774, 6501170725, 20431177531, 20442822542, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 220310 := by decide +kernel

def plan : Schedule 6497645774 6501170725 20431177531 20442822542 :=
  .leaf slice bounds.1

end Direct300.S1756
