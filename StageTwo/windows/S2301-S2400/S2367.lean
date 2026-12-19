import Direct300.Schedule

namespace Direct300.S2367

def slice : Slice := ⟨8636069386, 8639546687, 27546278293, 27557923303, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217332 := by decide +kernel

def plan : Schedule 8636069386 8639546687 27546278293 27557923303 :=
  .leaf slice bounds.1

end Direct300.S2367
