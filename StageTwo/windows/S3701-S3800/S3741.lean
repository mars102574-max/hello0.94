import Direct300.Schedule

namespace Direct300.S3741

def slice : Slice := ⟨13361369134, 13364775789, 43546521248, 43558166255, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212916 := by decide +kernel

def plan : Schedule 13361369134 13364775789 43546521248 43558166255 :=
  .leaf slice bounds.1

end Direct300.S3741
