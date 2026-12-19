import Direct300.Schedule

namespace Direct300.S2066

def slice : Slice := ⟨7586228241, 7589727089, 24041130453, 24052775463, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218678 := by decide +kernel

def plan : Schedule 7586228241 7589727089 24041130453 24052775463 :=
  .leaf slice bounds.1

end Direct300.S2066
