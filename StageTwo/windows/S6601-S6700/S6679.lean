import Direct300.Schedule

namespace Direct300.S6679

def slice : Slice := ⟨23230730262, 23234051096, 77757112416, 77768756363, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207553 := by decide +kernel

def plan : Schedule 23230730262 23234051096 77757112416 77768756363 :=
  .leaf slice bounds.1

end Direct300.S6679
