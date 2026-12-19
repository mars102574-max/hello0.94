import Direct300.Schedule

namespace Direct300.S7562

def slice : Slice := ⟨26155012234, 26158315294, 88038719740, 88050363692, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206442 := by decide +kernel

def plan : Schedule 26155012234 26158315294 88038719740 88050363692 :=
  .leaf slice bounds.1

end Direct300.S7562
