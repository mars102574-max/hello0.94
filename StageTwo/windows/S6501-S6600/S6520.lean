import Direct300.Schedule

namespace Direct300.S6520

def slice : Slice := ⟨22702441123, 22705765429, 75905724459, 75917368410, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207770 := by decide +kernel

def plan : Schedule 22702441123 22705765429 75905724459 75917368410 :=
  .leaf slice bounds.1

end Direct300.S6520
