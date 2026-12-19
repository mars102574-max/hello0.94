import Direct300.Schedule

namespace Direct300.S9129

def slice : Slice := ⟨31309364718, 31312641171, 106284788461, 106296432410, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204779 := by decide +kernel

def plan : Schedule 31309364718 31312641171 106284788461 106296432410 :=
  .leaf slice bounds.1

end Direct300.S9129
