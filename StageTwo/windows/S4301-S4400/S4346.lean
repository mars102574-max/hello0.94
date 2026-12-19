import Direct300.Schedule

namespace Direct300.S4346

def slice : Slice := ⟨15415407116, 15418791243, 50591751950, 50603396960, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211508 := by decide +kernel

def plan : Schedule 15415407116 15418791243 50591751950 50603396960 :=
  .leaf slice bounds.1

end Direct300.S4346
