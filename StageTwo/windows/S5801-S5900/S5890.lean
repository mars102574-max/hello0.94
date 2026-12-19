import Direct300.Schedule

namespace Direct300.S5890

def slice : Slice := ⟨20603570846, 20606909868, 68570036335, 68581680284, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208689 := by decide +kernel

def plan : Schedule 20603570846 20606909868 68570036335 68581680284 :=
  .leaf slice bounds.1

end Direct300.S5890
