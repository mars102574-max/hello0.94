import Direct300.Schedule

namespace Direct300.S7346

def slice : Slice := ⟨25441105416, 25444412607, 85523626670, 85535270618, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206700 := by decide +kernel

def plan : Schedule 25441105416 25444412607 85523626670 85535270618 :=
  .leaf slice bounds.1

end Direct300.S7346
