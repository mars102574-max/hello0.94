import Direct300.Schedule

namespace Direct300.S3891

def slice : Slice := ⟨13871922011, 13875322730, 45293272659, 45304917669, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212545 := by decide +kernel

def plan : Schedule 13871922011 13875322730 45293272659 45304917669 :=
  .leaf slice bounds.1

end Direct300.S3891
