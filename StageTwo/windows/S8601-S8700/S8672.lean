import Direct300.Schedule

namespace Direct300.S8672

def slice : Slice := ⟨29810388960, 29813672627, 100963503582, 100975147530, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205230 := by decide +kernel

def plan : Schedule 29810388960 29813672627 100963503582 100975147530 :=
  .leaf slice bounds.1

end Direct300.S8672
