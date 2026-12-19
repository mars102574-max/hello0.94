import Direct300.Schedule

namespace Direct300.S7248

def slice : Slice := ⟨25116905934, 25120215044, 84382519627, 84394163578, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206820 := by decide +kernel

def plan : Schedule 25116905934 25120215044 84382519627 84394163578 :=
  .leaf slice bounds.1

end Direct300.S7248
