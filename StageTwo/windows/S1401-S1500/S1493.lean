import Direct300.Schedule

namespace Direct300.S1493

def slice : Slice := ⟨5567196934, 5570748319, 17368540050, 17380185061, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 221962 := by decide +kernel

def plan : Schedule 5567196934 5570748319 17368540050 17380185061 :=
  .leaf slice bounds.1

end Direct300.S1493
