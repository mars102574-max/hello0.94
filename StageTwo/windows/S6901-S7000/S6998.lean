import Direct300.Schedule

namespace Direct300.S6998

def slice : Slice := ⟨24289001999, 24292316133, 81471532275, 81483176226, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207134 := by decide +kernel

def plan : Schedule 24289001999 24292316133 81471532275 81483176226 :=
  .leaf slice bounds.1

end Direct300.S6998
