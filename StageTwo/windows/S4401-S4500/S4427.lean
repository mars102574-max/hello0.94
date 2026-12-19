import Direct300.Schedule

namespace Direct300.S4427

def slice : Slice := ⟨15689393573, 15692774637, 51534938354, 51546582302, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211317 := by decide +kernel

def plan : Schedule 15689393573 15692774637 51534938354 51546582302 :=
  .leaf slice bounds.1

end Direct300.S4427
