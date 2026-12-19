import Direct300.Schedule

namespace Direct300.S2062

def slice : Slice := ⟨7572232076, 7575731233, 23994550415, 24006195425, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218698 := by decide +kernel

def plan : Schedule 7572232076 7575731233 23994550415 24006195425 :=
  .leaf slice bounds.1

end Direct300.S2062
