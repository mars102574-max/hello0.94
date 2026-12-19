import Direct300.Schedule

namespace Direct300.S2167

def slice : Slice := ⟨7939229019, 7942720276, 25217276407, 25228921417, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218204 := by decide +kernel

def plan : Schedule 7939229019 7942720276 25217276407 25228921417 :=
  .leaf slice bounds.1

end Direct300.S2167
