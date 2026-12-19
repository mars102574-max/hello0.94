import Direct300.Schedule

namespace Direct300.S6519

def slice : Slice := ⟨22699116796, 22702441123, 75894080510, 75905724459, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207771 := by decide +kernel

def plan : Schedule 22699116796 22702441123 75894080510 75905724459 :=
  .leaf slice bounds.1

end Direct300.S6519
