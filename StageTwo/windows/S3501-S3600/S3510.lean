import Direct300.Schedule

namespace Direct300.S3510

def slice : Slice := ⟨12573323096, 12576739419, 40856524070, 40868169078, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213521 := by decide +kernel

def plan : Schedule 12573323096 12576739419 40856524070 40868169078 :=
  .leaf slice bounds.1

end Direct300.S3510
