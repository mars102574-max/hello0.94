import Direct300.Schedule

namespace Direct300.S2772

def slice : Slice := ⟨10039243729, 10042696331, 32262507110, 32274152120, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215788 := by decide +kernel

def plan : Schedule 10039243729 10042696331 32262507110 32274152120 :=
  .leaf slice bounds.1

end Direct300.S2772
