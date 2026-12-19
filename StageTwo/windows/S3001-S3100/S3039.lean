import Direct300.Schedule

namespace Direct300.S3039

def slice : Slice := ⟨10959165141, 10962603520, 35371724627, 35383369636, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214899 := by decide +kernel

def plan : Schedule 10959165141 10962603520 35371724627 35383369636 :=
  .leaf slice bounds.1

end Direct300.S3039
