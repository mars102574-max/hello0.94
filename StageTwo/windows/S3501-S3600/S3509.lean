import Direct300.Schedule

namespace Direct300.S3509

def slice : Slice := ⟨12569906729, 12573323096, 40844879061, 40856524070, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213523 := by decide +kernel

def plan : Schedule 12569906729 12573323096 40844879061 40856524070 :=
  .leaf slice bounds.1

end Direct300.S3509
