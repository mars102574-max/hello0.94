import Direct300.Schedule

namespace Direct300.S7574

def slice : Slice := ⟨26194647706, 26197950539, 88178447134, 88190091081, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206428 := by decide +kernel

def plan : Schedule 26194647706 26197950539 88178447134 88190091081 :=
  .leaf slice bounds.1

end Direct300.S7574
