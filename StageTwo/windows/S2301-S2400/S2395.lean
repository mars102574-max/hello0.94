import Direct300.Schedule

namespace Direct300.S2395

def slice : Slice := ⟨8733408762, 8736884211, 27872338558, 27883983564, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 217216 := by decide +kernel

def plan : Schedule 8733408762 8736884211 27872338558 27883983564 :=
  .leaf slice bounds.1

end Direct300.S2395
