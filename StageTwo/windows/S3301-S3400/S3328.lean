import Direct300.Schedule

namespace Direct300.S3328

def slice : Slice := ⟨11950816537, 11954240978, 38737132354, 38748777362, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214028 := by decide +kernel

def plan : Schedule 11950816537 11954240978 38737132354 38748777362 :=
  .leaf slice bounds.1

end Direct300.S3328
