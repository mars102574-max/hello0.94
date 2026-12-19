import Direct300.Schedule

namespace Direct300.S3082

def slice : Slice := ⟨11106969906, 11110406122, 35872460033, 35884105042, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214764 := by decide +kernel

def plan : Schedule 11106969906 11110406122 35872460033 35884105042 :=
  .leaf slice bounds.1

end Direct300.S3082
