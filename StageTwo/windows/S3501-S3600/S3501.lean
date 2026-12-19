import Direct300.Schedule

namespace Direct300.S3501

def slice : Slice := ⟨12542574231, 12545990945, 40751718985, 40763363994, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213545 := by decide +kernel

def plan : Schedule 12542574231 12545990945 40751718985 40763363994 :=
  .leaf slice bounds.1

end Direct300.S3501
