import Direct300.Schedule

namespace Direct300.S8467

def slice : Slice := ⟨29136891458, 29140178496, 98576493954, 98588137902, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205440 := by decide +kernel

def plan : Schedule 29136891458 29140178496 98576493954 98588137902 :=
  .leaf slice bounds.1

end Direct300.S8467
