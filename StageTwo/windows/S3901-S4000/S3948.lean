import Direct300.Schedule

namespace Direct300.S3948

def slice : Slice := ⟨14065701474, 14069100002, 45957038199, 45968683208, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212408 := by decide +kernel

def plan : Schedule 14065701474 14069100002 45957038199 45968683208 :=
  .leaf slice bounds.1

end Direct300.S3948
