import Direct300.Schedule

namespace Direct300.S7093

def slice : Slice := ⟨24603753677, 24607065879, 82577707469, 82589351418, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207013 := by decide +kernel

def plan : Schedule 24603753677 24607065879 82577707469 82589351418 :=
  .leaf slice bounds.1

end Direct300.S7093
