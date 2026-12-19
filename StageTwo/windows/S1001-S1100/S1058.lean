import Direct300.Schedule

namespace Direct300.S1058

def slice : Slice := ⟨4011157341, 4014762082, 12304734363, 12316366335, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 225297 := by decide +kernel

def plan : Schedule 4011157341 4014762082 12304734363 12316366335 :=
  .leaf slice bounds.1

end Direct300.S1058
