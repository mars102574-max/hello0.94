import Direct300.Schedule

namespace Direct300.S9130

def slice : Slice := ⟨31312641171, 31315917608, 106296432410, 106308076358, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204778 := by decide +kernel

def plan : Schedule 31312641171 31315917608 106296432410 106308076358 :=
  .leaf slice bounds.1

end Direct300.S9130
