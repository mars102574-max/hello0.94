import Direct300.Schedule

namespace Direct300.S4216

def slice : Slice := ⟨14975174849, 14978563516, 49077900726, 49089545734, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211792 := by decide +kernel

def plan : Schedule 14975174849 14978563516 49077900726 49089545734 :=
  .leaf slice bounds.1

end Direct300.S4216
