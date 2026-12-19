import Direct300.Schedule

namespace Direct300.S1794

def slice : Slice := ⟨6631529647, 6635051139, 20873687889, 20885332899, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220094 := by decide +kernel

def plan : Schedule 6631529647 6635051139 20873687889 20885332899 :=
  .leaf slice bounds.1

end Direct300.S1794
