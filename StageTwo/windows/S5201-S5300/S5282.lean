import Direct300.Schedule

namespace Direct300.S5282

def slice : Slice := ⟨18568692925, 18572047868, 61490515096, 61502159045, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209684 := by decide +kernel

def plan : Schedule 18568692925 18572047868 61490515096 61502159045 :=
  .leaf slice bounds.1

end Direct300.S5282
