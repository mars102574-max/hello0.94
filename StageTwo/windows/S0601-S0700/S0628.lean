import Direct300.Schedule

namespace Direct300.S0628

def slice : Slice := ⟨2443498793, 2447193807, 7302987429, 7314619396, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 230939 := by decide +kernel

def plan : Schedule 2443498793 2447193807 7302987429 7314619396 :=
  .leaf slice bounds.1

end Direct300.S0628
