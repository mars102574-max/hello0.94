import Direct300.Schedule

namespace Direct300.S3158

def slice : Slice := ⟨11367981322, 11371413794, 36757480751, 36769125759, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214530 := by decide +kernel

def plan : Schedule 11367981322 11371413794 36757480751 36769125759 :=
  .leaf slice bounds.1

end Direct300.S3158
