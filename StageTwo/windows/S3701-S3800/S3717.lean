import Direct300.Schedule

namespace Direct300.S3717

def slice : Slice := ⟨13279597241, 13283004871, 43267041020, 43278686031, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212977 := by decide +kernel

def plan : Schedule 13279597241 13283004871 43267041020 43278686031 :=
  .leaf slice bounds.1

end Direct300.S3717
