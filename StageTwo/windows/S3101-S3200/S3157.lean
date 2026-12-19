import Direct300.Schedule

namespace Direct300.S3157

def slice : Slice := ⟨11364548801, 11367981322, 36745835742, 36757480751, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214533 := by decide +kernel

def plan : Schedule 11364548801 11367981322 36745835742 36757480751 :=
  .leaf slice bounds.1

end Direct300.S3157
