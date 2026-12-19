import Direct300.Schedule

namespace Direct300.S7406

def slice : Slice := ⟨25639502602, 25642808632, 86222263634, 86233907583, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206627 := by decide +kernel

def plan : Schedule 25639502602 25642808632 86222263634 86233907583 :=
  .leaf slice bounds.1

end Direct300.S7406
