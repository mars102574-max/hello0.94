import Direct300.Schedule

namespace Direct300.S6151

def slice : Slice := ⟨21474230813, 21477563540, 71609107131, 71620751079, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208296 := by decide +kernel

def plan : Schedule 21474230813 21477563540 71609107131 71620751079 :=
  .leaf slice bounds.1

end Direct300.S6151
