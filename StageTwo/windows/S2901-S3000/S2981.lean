import Direct300.Schedule

namespace Direct300.S2981

def slice : Slice := ⟨10759651812, 10763093162, 34696314081, 34707959091, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215085 := by decide +kernel

def plan : Schedule 10759651812 10763093162 34696314081 34707959091 :=
  .leaf slice bounds.1

end Direct300.S2981
