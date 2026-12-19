import Direct300.Schedule

namespace Direct300.S3112

def slice : Slice := ⟨11210034754, 11213469481, 36221810317, 36233455326, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214671 := by decide +kernel

def plan : Schedule 11210034754 11213469481 36221810317 36233455326 :=
  .leaf slice bounds.1

end Direct300.S3112
