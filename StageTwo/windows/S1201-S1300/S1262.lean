import Direct300.Schedule

namespace Direct300.S1262

def slice : Slice := ⟨4743700557, 4747279741, 14678542873, 14690187884, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 223699 := by decide +kernel

def plan : Schedule 4743700557 4747279741 14678542873 14690187884 :=
  .leaf slice bounds.1

end Direct300.S1262
