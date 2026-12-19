import Direct300.Schedule

namespace Direct300.S8466

def slice : Slice := ⟨29133604403, 29136891458, 98564850004, 98576493954, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205441 := by decide +kernel

def plan : Schedule 29133604403 29136891458 98564850004 98576493954 :=
  .leaf slice bounds.1

end Direct300.S8466
