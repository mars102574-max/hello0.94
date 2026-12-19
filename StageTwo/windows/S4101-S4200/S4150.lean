import Direct300.Schedule

namespace Direct300.S4150

def slice : Slice := ⟨14751443839, 14754834871, 48309330101, 48320975114, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 211940 := by decide +kernel

def plan : Schedule 14751443839 14754834871 48309330101 48320975114 :=
  .leaf slice bounds.1

end Direct300.S4150
