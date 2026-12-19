import Direct300.Schedule

namespace Direct300.S6101

def slice : Slice := ⟨21307564330, 21310898240, 71026909661, 71038553609, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208370 := by decide +kernel

def plan : Schedule 21307564330 21310898240 71026909661 71038553609 :=
  .leaf slice bounds.1

end Direct300.S6101
