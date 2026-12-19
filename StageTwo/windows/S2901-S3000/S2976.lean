import Direct300.Schedule

namespace Direct300.S2976

def slice : Slice := ⟨10742444285, 10745885894, 34638089033, 34649734043, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215101 := by decide +kernel

def plan : Schedule 10742444285 10745885894 34638089033 34649734043 :=
  .leaf slice bounds.1

end Direct300.S2976
