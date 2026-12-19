import Direct300.Schedule

namespace Direct300.S4396

def slice : Slice := ⟨15584563844, 15587945956, 51173975921, 51185619872, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211382 := by decide +kernel

def plan : Schedule 15584563844 15587945956 51173975921 51185619872 :=
  .leaf slice bounds.1

end Direct300.S4396
