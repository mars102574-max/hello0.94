import Direct300.Schedule

namespace Direct300.S3327

def slice : Slice := ⟨11947392049, 11950816537, 38725487342, 38737132354, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214031 := by decide +kernel

def plan : Schedule 11947392049 11950816537 38725487342 38737132354 :=
  .leaf slice bounds.1

end Direct300.S3327
