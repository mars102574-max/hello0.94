import Direct300.Schedule

namespace Direct300.S5186

def slice : Slice := ⟨18246488136, 18249845774, 60372695952, 60384339904, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209853 := by decide +kernel

def plan : Schedule 18246488136 18249845774 60372695952 60384339904 :=
  .leaf slice bounds.1

end Direct300.S5186
