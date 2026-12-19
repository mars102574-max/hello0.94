import Direct300.Schedule

namespace Direct300.S6182

def slice : Slice := ⟨21577534417, 21580866416, 71970069560, 71981713511, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208250 := by decide +kernel

def plan : Schedule 21577534417 21580866416 71970069560 71981713511 :=
  .leaf slice bounds.1

end Direct300.S6182
