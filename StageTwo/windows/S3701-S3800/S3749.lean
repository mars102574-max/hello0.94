import Direct300.Schedule

namespace Direct300.S3749

def slice : Slice := ⟨13388621247, 13392027579, 43639681323, 43651326331, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212896 := by decide +kernel

def plan : Schedule 13388621247 13392027579 43639681323 43651326331 :=
  .leaf slice bounds.1

end Direct300.S3749
