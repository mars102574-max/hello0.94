import Direct300.Schedule

namespace Direct300.S6566

def slice : Slice := ⟨22855336331, 22858659623, 76441346131, 76452990081, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207706 := by decide +kernel

def plan : Schedule 22855336331 22858659623 76441346131 76452990081 :=
  .leaf slice bounds.1

end Direct300.S6566
