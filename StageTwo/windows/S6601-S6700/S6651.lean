import Direct300.Schedule

namespace Direct300.S6651

def slice : Slice := ⟨23137738136, 23141059575, 77431081831, 77442725780, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207590 := by decide +kernel

def plan : Schedule 23137738136 23141059575 77431081831 77442725780 :=
  .leaf slice bounds.1

end Direct300.S6651
