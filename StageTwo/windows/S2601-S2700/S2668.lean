import Direct300.Schedule

namespace Direct300.S2668

def slice : Slice := ⟨9679863010, 9683321560, 31051426130, 31063071140, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216160 := by decide +kernel

def plan : Schedule 9679863010 9683321560 31051426130 31063071140 :=
  .leaf slice bounds.1

end Direct300.S2668
