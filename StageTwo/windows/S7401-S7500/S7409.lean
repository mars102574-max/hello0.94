import Direct300.Schedule

namespace Direct300.S7409

def slice : Slice := ⟨25649420635, 25652726608, 86257195481, 86268839430, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206624 := by decide +kernel

def plan : Schedule 25649420635 25652726608 86257195481 86268839430 :=
  .leaf slice bounds.1

end Direct300.S7409
