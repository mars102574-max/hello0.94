import Direct300.Schedule

namespace Direct300.S7407

def slice : Slice := ⟨25642808632, 25646114643, 86233907583, 86245551531, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206626 := by decide +kernel

def plan : Schedule 25642808632 25646114643 86233907583 86245551531 :=
  .leaf slice bounds.1

end Direct300.S7407
