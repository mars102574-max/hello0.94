import Direct300.Schedule

namespace Direct300.S9065

def slice : Slice := ⟨31099639710, 31102917150, 105539575697, 105551219648, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204840 := by decide +kernel

def plan : Schedule 31099639710 31102917150 105539575697 105551219648 :=
  .leaf slice bounds.1

end Direct300.S9065
