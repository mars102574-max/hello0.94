import Direct300.Schedule

namespace Direct300.S7234

def slice : Slice := ⟨25070576327, 25073885713, 84219504337, 84231148285, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206837 := by decide +kernel

def plan : Schedule 25070576327 25073885713 84219504337 84231148285 :=
  .leaf slice bounds.1

end Direct300.S7234
