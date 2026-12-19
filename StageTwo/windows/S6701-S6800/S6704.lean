import Direct300.Schedule

namespace Direct300.S6704

def slice : Slice := ⟨23313744668, 23317064965, 78048211152, 78059855101, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207519 := by decide +kernel

def plan : Schedule 23313744668 23317064965 78048211152 78059855101 :=
  .leaf slice bounds.1

end Direct300.S6704
