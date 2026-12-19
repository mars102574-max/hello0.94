import Direct300.Schedule

namespace Direct300.S5995

def slice : Slice := ⟨20954034184, 20957370637, 69792651024, 69804294970, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 208529 := by decide +kernel

def plan : Schedule 20954034184 20957370637 69792651024 69804294970 :=
  .leaf slice bounds.1

end Direct300.S5995
