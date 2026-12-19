import Direct300.Schedule

namespace Direct300.S2171

def slice : Slice := ⟨7953193607, 7956684571, 25263856444, 25275501453, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218186 := by decide +kernel

def plan : Schedule 7953193607 7956684571 25263856444 25275501453 :=
  .leaf slice bounds.1

end Direct300.S2171
