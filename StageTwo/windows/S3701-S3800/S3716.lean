import Direct300.Schedule

namespace Direct300.S3716

def slice : Slice := ⟨13276189571, 13279597241, 43255396010, 43267041020, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212980 := by decide +kernel

def plan : Schedule 13276189571 13279597241 43255396010 43267041020 :=
  .leaf slice bounds.1

end Direct300.S3716
