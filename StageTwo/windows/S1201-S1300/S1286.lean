import Direct300.Schedule

namespace Direct300.S1286

def slice : Slice := ⟨4829564753, 4833140799, 14958023101, 14969668109, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 223503 := by decide +kernel

def plan : Schedule 4829564753 4833140799 14958023101 14969668109 :=
  .leaf slice bounds.1

end Direct300.S1286
