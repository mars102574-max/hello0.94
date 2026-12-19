import Direct300.Schedule

namespace Direct300.S3261

def slice : Slice := ⟨11721273578, 11724701130, 37956916721, 37968561730, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214222 := by decide +kernel

def plan : Schedule 11721273578 11724701130 37956916721 37968561730 :=
  .leaf slice bounds.1

end Direct300.S3261
