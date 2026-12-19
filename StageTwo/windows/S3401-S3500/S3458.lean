import Direct300.Schedule

namespace Direct300.S3458

def slice : Slice := ⟨12395614222, 12399032818, 40250983578, 40262628589, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213663 := by decide +kernel

def plan : Schedule 12395614222 12399032818 40250983578 40262628589 :=
  .leaf slice bounds.1

end Direct300.S3458
