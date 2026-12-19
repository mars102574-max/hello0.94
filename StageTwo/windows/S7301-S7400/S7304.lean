import Direct300.Schedule

namespace Direct300.S7304

def slice : Slice := ⟨25302185794, 25305493804, 85034580794, 85046224743, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206751 := by decide +kernel

def plan : Schedule 25302185794 25305493804 85034580794 85046224743 :=
  .leaf slice bounds.1

end Direct300.S7304
