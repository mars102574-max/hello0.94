import Direct300.Schedule

namespace Direct300.S7303

def slice : Slice := ⟨25298877764, 25302185794, 85022936843, 85034580794, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206752 := by decide +kernel

def plan : Schedule 25298877764 25302185794 85022936843 85034580794 :=
  .leaf slice bounds.1

end Direct300.S7303
