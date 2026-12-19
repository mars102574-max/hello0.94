import Direct300.Schedule

namespace Direct300.S7209

def slice : Slice := ⟨24987835247, 24991145128, 83928405601, 83940049552, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206868 := by decide +kernel

def plan : Schedule 24987835247 24991145128 83928405601 83940049552 :=
  .leaf slice bounds.1

end Direct300.S7209
