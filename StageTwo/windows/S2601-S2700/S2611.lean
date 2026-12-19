import Direct300.Schedule

namespace Direct300.S2611

def slice : Slice := ⟨9482628363, 9486090281, 30387660594, 30399305603, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216370 := by decide +kernel

def plan : Schedule 9482628363 9486090281 30387660594 30399305603 :=
  .leaf slice bounds.1

end Direct300.S2611
