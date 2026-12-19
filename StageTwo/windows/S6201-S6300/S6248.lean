import Direct300.Schedule

namespace Direct300.S6248

def slice : Slice := ⟨21797396265, 21800726726, 72738570221, 72750214170, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208154 := by decide +kernel

def plan : Schedule 21797396265 21800726726 72738570221 72750214170 :=
  .leaf slice bounds.1

end Direct300.S6248
