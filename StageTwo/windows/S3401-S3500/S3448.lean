import Direct300.Schedule

namespace Direct300.S3448

def slice : Slice := ⟨12361425842, 12364844879, 40134533483, 40146178494, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213690 := by decide +kernel

def plan : Schedule 12361425842 12364844879 40134533483 40146178494 :=
  .leaf slice bounds.1

end Direct300.S3448
