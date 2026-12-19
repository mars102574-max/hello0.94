import Direct300.Schedule

namespace Direct300.S3715

def slice : Slice := ⟨13272781860, 13276189571, 43243751000, 43255396010, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212982 := by decide +kernel

def plan : Schedule 13272781860 13276189571 43243751000 43255396010 :=
  .leaf slice bounds.1

end Direct300.S3715
