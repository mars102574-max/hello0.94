import Direct300.Schedule

namespace Direct300.S7561

def slice : Slice := ⟨26151709156, 26155012234, 88027075791, 88038719740, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206443 := by decide +kernel

def plan : Schedule 26151709156 26155012234 88027075791 88038719740 :=
  .leaf slice bounds.1

end Direct300.S7561
