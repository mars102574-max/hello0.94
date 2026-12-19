import Direct300.Schedule

namespace Direct300.S6102

def slice : Slice := ⟨21310898240, 21314232126, 71038553609, 71050197556, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208368 := by decide +kernel

def plan : Schedule 21310898240 21314232126 71038553609 71050197556 :=
  .leaf slice bounds.1

end Direct300.S6102
