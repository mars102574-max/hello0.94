import Direct300.Schedule

namespace Direct300.S3113

def slice : Slice := ⟨11213469481, 11216904158, 36233455326, 36245100335, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214668 := by decide +kernel

def plan : Schedule 11213469481 11216904158 36233455326 36245100335 :=
  .leaf slice bounds.1

end Direct300.S3113
