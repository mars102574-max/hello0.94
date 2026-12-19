import Direct300.Schedule

namespace Direct300.S8277

def slice : Slice := ⟨28512049402, 28515339645, 96364143565, 96375787514, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205641 := by decide +kernel

def plan : Schedule 28512049402 28515339645 96364143565 96375787514 :=
  .leaf slice bounds.1

end Direct300.S8277
