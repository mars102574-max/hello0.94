import Direct300.Schedule

namespace Direct300.S3553

def slice : Slice := ⟨12720186051, 12723600524, 41357259474, 41368904486, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213405 := by decide +kernel

def plan : Schedule 12720186051 12723600524 41357259474 41368904486 :=
  .leaf slice bounds.1

end Direct300.S3553
