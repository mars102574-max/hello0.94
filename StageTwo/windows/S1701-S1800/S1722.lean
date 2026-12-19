import Direct300.Schedule

namespace Direct300.S1722

def slice : Slice := ⟨6377742257, 6381270373, 20035247209, 20046892221, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 220508 := by decide +kernel

def plan : Schedule 6377742257 6381270373 20035247209 20046892221 :=
  .leaf slice bounds.1

end Direct300.S1722
