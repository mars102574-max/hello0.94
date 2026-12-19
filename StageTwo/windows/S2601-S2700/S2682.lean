import Direct300.Schedule

namespace Direct300.S2682

def slice : Slice := ⟨9728277405, 9731735140, 31214456262, 31226101272, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216109 := by decide +kernel

def plan : Schedule 9728277405 9731735140 31214456262 31226101272 :=
  .leaf slice bounds.1

end Direct300.S2682
