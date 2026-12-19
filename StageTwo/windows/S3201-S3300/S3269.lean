import Direct300.Schedule

namespace Direct300.S3269

def slice : Slice := ⟨11748692682, 11752119859, 38050076796, 38061721804, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214199 := by decide +kernel

def plan : Schedule 11748692682 11752119859 38050076796 38061721804 :=
  .leaf slice bounds.1

end Direct300.S3269
