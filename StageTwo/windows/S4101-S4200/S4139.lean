import Direct300.Schedule

namespace Direct300.S4139

def slice : Slice := ⟨14714140110, 14717531539, 48181234999, 48192880007, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211965 := by decide +kernel

def plan : Schedule 14714140110 14717531539 48181234999 48192880007 :=
  .leaf slice bounds.1

end Direct300.S4139
