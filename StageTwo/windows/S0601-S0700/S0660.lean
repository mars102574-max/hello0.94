import Direct300.Schedule

namespace Direct300.S0660

def slice : Slice := ⟨2561601745, 2565287970, 7675210456, 7686842427, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 230390 := by decide +kernel

def plan : Schedule 2561601745 2565287970 7675210456 7686842427 :=
  .leaf slice bounds.1

end Direct300.S0660
