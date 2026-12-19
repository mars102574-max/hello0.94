import Direct300.Schedule

namespace Direct300.S1200

def slice : Slice := ⟨4521528524, 4525116122, 13956552290, 13968197300, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 224225 := by decide +kernel

def plan : Schedule 4521528524 4525116122 13956552290 13968197300 :=
  .leaf slice bounds.1

end Direct300.S1200
