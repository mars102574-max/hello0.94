import Direct300.Schedule

namespace Direct300.S0090

def slice : Slice := ⟨383961171, 387974320, 1034469231, 1045923507, 11454276⟩

theorem bounds : slice.Valid ∧ slice.pages = 250822 := by decide +kernel

def plan : Schedule 383961171 387974320 1034469231 1045923507 :=
  .leaf slice bounds.1

end Direct300.S0090
