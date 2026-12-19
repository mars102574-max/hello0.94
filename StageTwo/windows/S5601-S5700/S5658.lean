import Direct300.Schedule

namespace Direct300.S5658

def slice : Slice := ⟨19828240563, 19831585440, 65868640073, 65880284022, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209055 := by decide +kernel

def plan : Schedule 19828240563 19831585440 65868640073 65880284022 :=
  .leaf slice bounds.1

end Direct300.S5658
