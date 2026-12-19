import Direct300.Schedule

namespace Direct300.S3104

def slice : Slice := ⟨11182555161, 11185990284, 36128650239, 36140295251, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214696 := by decide +kernel

def plan : Schedule 11182555161 11185990284 36128650239 36140295251 :=
  .leaf slice bounds.1

end Direct300.S3104
