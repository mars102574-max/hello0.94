import Direct300.Schedule

namespace Direct300.S6119

def slice : Slice := ⟨21367571082, 21370904565, 71236500748, 71248144697, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208343 := by decide +kernel

def plan : Schedule 21367571082 21370904565 71236500748 71248144697 :=
  .leaf slice bounds.1

end Direct300.S6119
