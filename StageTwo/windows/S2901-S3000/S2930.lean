import Direct300.Schedule

namespace Direct300.S2930

def slice : Slice := ⟨10584073896, 10587517911, 34102418599, 34114063610, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215251 := by decide +kernel

def plan : Schedule 10584073896 10587517911 34102418599 34114063610 :=
  .leaf slice bounds.1

end Direct300.S2930
