import Direct300.Schedule

namespace Direct300.S1057

def slice : Slice := ⟨4007552441, 4011157341, 12293102395, 12304734363, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 225307 := by decide +kernel

def plan : Schedule 4007552441 4011157341 12293102395 12304734363 :=
  .leaf slice bounds.1

end Direct300.S1057
