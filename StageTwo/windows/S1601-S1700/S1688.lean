import Direct300.Schedule

namespace Direct300.S1688

def slice : Slice := ⟨6257729936, 6261261285, 19639316891, 19650961899, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 220710 := by decide +kernel

def plan : Schedule 6257729936 6261261285 19639316891 19650961899 :=
  .leaf slice bounds.1

end Direct300.S1688
