import Direct300.Schedule

namespace Direct300.S6408

def slice : Slice := ⟨22329978101, 22333304907, 74601602125, 74613246076, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207926 := by decide +kernel

def plan : Schedule 22329978101 22333304907 74601602125 74613246076 :=
  .leaf slice bounds.1

end Direct300.S6408
