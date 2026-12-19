import Direct300.Schedule

namespace Direct300.S0627

def slice : Slice := ⟨2439803496, 2443498793, 7291355460, 7302987429, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 230957 := by decide +kernel

def plan : Schedule 2439803496 2443498793 7291355460 7302987429 :=
  .leaf slice bounds.1

end Direct300.S0627
