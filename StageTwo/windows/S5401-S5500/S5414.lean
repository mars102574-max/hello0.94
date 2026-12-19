import Direct300.Schedule

namespace Direct300.S5414

def slice : Slice := ⟨19011307212, 19014658535, 63027516418, 63039160368, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209458 := by decide +kernel

def plan : Schedule 19011307212 19014658535 63027516418 63039160368 :=
  .leaf slice bounds.1

end Direct300.S5414
