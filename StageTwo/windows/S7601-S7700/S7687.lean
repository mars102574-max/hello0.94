import Direct300.Schedule

namespace Direct300.S7687

def slice : Slice := ⟨26567749584, 26571050311, 89494213414, 89505857365, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206296 := by decide +kernel

def plan : Schedule 26567749584 26571050311 89494213414 89505857365 :=
  .leaf slice bounds.1

end Direct300.S7687
