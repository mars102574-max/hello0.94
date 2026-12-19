import Direct300.Schedule

namespace Direct300.S7573

def slice : Slice := ⟨26191344853, 26194647706, 88166803183, 88178447134, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206429 := by decide +kernel

def plan : Schedule 26191344853 26194647706 88166803183 88178447134 :=
  .leaf slice bounds.1

end Direct300.S7573
