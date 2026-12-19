import Direct300.Schedule

namespace Direct300.S3999

def slice : Slice := ⟨14238977995, 14242374591, 46550933680, 46562578688, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212288 := by decide +kernel

def plan : Schedule 14238977995 14242374591 46550933680 46562578688 :=
  .leaf slice bounds.1

end Direct300.S3999
