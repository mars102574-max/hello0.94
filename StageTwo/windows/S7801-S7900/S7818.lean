import Direct300.Schedule

namespace Direct300.S7818

def slice : Slice := ⟨26999988173, 27003286498, 91019570790, 91031214739, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206146 := by decide +kernel

def plan : Schedule 26999988173 27003286498 91019570790 91031214739 :=
  .leaf slice bounds.1

end Direct300.S7818
