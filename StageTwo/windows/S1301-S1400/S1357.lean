import Direct300.Schedule

namespace Direct300.S1357

def slice : Slice := ⟨5083148806, 5086715934, 15784818769, 15796463778, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222946 := by decide +kernel

def plan : Schedule 5083148806 5086715934 15784818769 15796463778 :=
  .leaf slice bounds.1

end Direct300.S1357
