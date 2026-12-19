import Direct300.Schedule

namespace Direct300.S2998

def slice : Slice := ⟨10818147736, 10821588209, 34894279243, 34905924253, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215030 := by decide +kernel

def plan : Schedule 10818147736 10821588209 34894279243 34905924253 :=
  .leaf slice bounds.1

end Direct300.S2998
