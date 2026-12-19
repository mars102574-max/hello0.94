import Direct300.Schedule

namespace Direct300.S0633

def slice : Slice := ⟨2461971051, 2465664660, 7361147277, 7372779246, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 230851 := by decide +kernel

def plan : Schedule 2461971051 2465664660 7361147277 7372779246 :=
  .leaf slice bounds.1

end Direct300.S0633
