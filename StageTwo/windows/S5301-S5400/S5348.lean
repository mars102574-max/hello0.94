import Direct300.Schedule

namespace Direct300.S5348

def slice : Slice := ⟨18790059801, 18793412922, 62259015754, 62270659705, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209571 := by decide +kernel

def plan : Schedule 18790059801 18793412922 62259015754 62270659705 :=
  .leaf slice bounds.1

end Direct300.S5348
