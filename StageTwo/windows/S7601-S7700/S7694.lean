import Direct300.Schedule

namespace Direct300.S7694

def slice : Slice := ⟨26590854281, 26594154878, 89575721063, 89587365012, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206288 := by decide +kernel

def plan : Schedule 26590854281 26594154878 89575721063 89587365012 :=
  .leaf slice bounds.1

end Direct300.S7694
