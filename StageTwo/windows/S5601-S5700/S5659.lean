import Direct300.Schedule

namespace Direct300.S5659

def slice : Slice := ⟨19831585440, 19834930291, 65880284022, 65891927970, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209054 := by decide +kernel

def plan : Schedule 19831585440 19834930291 65880284022 65891927970 :=
  .leaf slice bounds.1

end Direct300.S5659
