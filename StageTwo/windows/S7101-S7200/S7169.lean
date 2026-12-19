import Direct300.Schedule

namespace Direct300.S7169

def slice : Slice := ⟨24855423713, 24858734390, 83462647623, 83474291573, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206918 := by decide +kernel

def plan : Schedule 24855423713 24858734390 83462647623 83474291573 :=
  .leaf slice bounds.1

end Direct300.S7169
