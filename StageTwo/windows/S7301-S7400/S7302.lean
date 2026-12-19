import Direct300.Schedule

namespace Direct300.S7302

def slice : Slice := ⟨25295569715, 25298877764, 85011292895, 85022936843, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206754 := by decide +kernel

def plan : Schedule 25295569715 25298877764 85011292895 85022936843 :=
  .leaf slice bounds.1

end Direct300.S7302
