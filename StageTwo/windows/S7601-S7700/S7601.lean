import Direct300.Schedule

namespace Direct300.S7601

def slice : Slice := ⟨26283817625, 26287119952, 88492833767, 88504477717, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206396 := by decide +kernel

def plan : Schedule 26283817625 26287119952 88492833767 88504477717 :=
  .leaf slice bounds.1

end Direct300.S7601
