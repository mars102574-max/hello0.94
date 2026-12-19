import Direct300.Schedule

namespace Direct300.S3103

def slice : Slice := ⟨11179119990, 11182555161, 36117005232, 36128650239, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 214699 := by decide +kernel

def plan : Schedule 11179119990 11182555161 36117005232 36128650239 :=
  .leaf slice bounds.1

end Direct300.S3103
