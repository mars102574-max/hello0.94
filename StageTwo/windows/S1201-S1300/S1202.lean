import Direct300.Schedule

namespace Direct300.S1202

def slice : Slice := ⟨4528703580, 4532290899, 13979842306, 13991487316, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 224208 := by decide +kernel

def plan : Schedule 4528703580 4532290899 13979842306 13991487316 :=
  .leaf slice bounds.1

end Direct300.S1202
