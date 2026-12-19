import Direct300.Schedule

namespace Direct300.S5196

def slice : Slice := ⟨18280063239, 18283420593, 60489135448, 60500779396, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209835 := by decide +kernel

def plan : Schedule 18280063239 18283420593 60489135448 60500779396 :=
  .leaf slice bounds.1

end Direct300.S5196
