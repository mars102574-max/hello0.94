import Direct300.Schedule

namespace Direct300.S8380

def slice : Slice := ⟨28850855112, 28854143608, 97563470354, 97575114305, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205531 := by decide +kernel

def plan : Schedule 28850855112 28854143608 97563470354 97575114305 :=
  .leaf slice bounds.1

end Direct300.S8380
