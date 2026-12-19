import Direct300.Schedule

namespace Direct300.S4844

def slice : Slice := ⟨17096471844, 17099839542, 56390465256, 56402109204, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210482 := by decide +kernel

def plan : Schedule 17096471844 17099839542 56390465256 56402109204 :=
  .leaf slice bounds.1

end Direct300.S4844
