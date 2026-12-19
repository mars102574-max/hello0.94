import Direct300.Schedule

namespace Direct300.S6469

def slice : Slice := ⟨22532872145, 22536197583, 75311883039, 75323526988, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207840 := by decide +kernel

def plan : Schedule 22532872145 22536197583 75311883039 75323526988 :=
  .leaf slice bounds.1

end Direct300.S6469
