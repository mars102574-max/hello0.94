import Direct300.Schedule

namespace Direct300.S8622

def slice : Slice := ⟨29646184861, 29649469343, 100381306109, 100392950061, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205281 := by decide +kernel

def plan : Schedule 29646184861 29649469343 100381306109 100392950061 :=
  .leaf slice bounds.1

end Direct300.S8622
