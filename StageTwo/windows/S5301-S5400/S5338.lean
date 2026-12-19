import Direct300.Schedule

namespace Direct300.S5338

def slice : Slice := ⟨18756527084, 18759880480, 62142576261, 62154220213, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209588 := by decide +kernel

def plan : Schedule 18756527084 18759880480 62142576261 62154220213 :=
  .leaf slice bounds.1

end Direct300.S5338
