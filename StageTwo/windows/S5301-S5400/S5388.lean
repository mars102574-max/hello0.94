import Direct300.Schedule

namespace Direct300.S5388

def slice : Slice := ⟨18924163300, 18927515329, 62724773731, 62736417682, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209502 := by decide +kernel

def plan : Schedule 18924163300 18927515329 62724773731 62736417682 :=
  .leaf slice bounds.1

end Direct300.S5388
