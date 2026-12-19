import Direct300.Schedule

namespace Direct300.S4138

def slice : Slice := ⟨14710748645, 14714140110, 48169589990, 48181234999, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211967 := by decide +kernel

def plan : Schedule 14710748645 14714140110 48169589990 48181234999 :=
  .leaf slice bounds.1

end Direct300.S4138
