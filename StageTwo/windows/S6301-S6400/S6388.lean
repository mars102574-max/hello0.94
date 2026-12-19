import Direct300.Schedule

namespace Direct300.S6388

def slice : Slice := ⟨22263437250, 22266764507, 74368723138, 74380367086, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207954 := by decide +kernel

def plan : Schedule 22263437250 22266764507 74368723138 74380367086 :=
  .leaf slice bounds.1

end Direct300.S6388
