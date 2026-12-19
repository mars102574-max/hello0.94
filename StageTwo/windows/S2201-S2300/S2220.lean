import Direct300.Schedule

namespace Direct300.S2220

def slice : Slice := ⟨8124165581, 8127653007, 25834461905, 25846106915, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217965 := by decide +kernel

def plan : Schedule 8124165581 8127653007 25834461905 25846106915 :=
  .leaf slice bounds.1

end Direct300.S2220
