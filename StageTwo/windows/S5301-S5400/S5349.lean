import Direct300.Schedule

namespace Direct300.S5349

def slice : Slice := ⟨18793412922, 18796766016, 62270659705, 62282303656, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209569 := by decide +kernel

def plan : Schedule 18793412922 18796766016 62270659705 62282303656 :=
  .leaf slice bounds.1

end Direct300.S5349
