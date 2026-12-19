import Direct300.Schedule

namespace Direct300.S0261

def slice : Slice := ⟨1060959727, 1064826619, 3030064750, 3041725017, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 241681 := by decide +kernel

def plan : Schedule 1060959727 1064826619 3030064750 3041725017 :=
  .leaf slice bounds.1

end Direct300.S0261
