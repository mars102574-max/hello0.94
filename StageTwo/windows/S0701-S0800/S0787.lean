import Direct300.Schedule

namespace Direct300.S0787

def slice : Slice := ⟨3027749081, 3031404503, 9152470599, 9164102568, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 228464 := by decide +kernel

def plan : Schedule 3027749081 3031404503 9152470599 9164102568 :=
  .leaf slice bounds.1

end Direct300.S0787
