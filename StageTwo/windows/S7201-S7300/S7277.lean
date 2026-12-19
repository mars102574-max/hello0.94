import Direct300.Schedule

namespace Direct300.S7277

def slice : Slice := ⟨25212862120, 25216170659, 84720194159, 84731838108, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206784 := by decide +kernel

def plan : Schedule 25212862120 25216170659 84720194159 84731838108 :=
  .leaf slice bounds.1

end Direct300.S7277
