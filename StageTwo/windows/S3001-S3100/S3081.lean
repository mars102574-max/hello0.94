import Direct300.Schedule

namespace Direct300.S3081

def slice : Slice := ⟨11103533640, 11106969906, 35860815024, 35872460033, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214767 := by decide +kernel

def plan : Schedule 11103533640 11106969906 35860815024 35872460033 :=
  .leaf slice bounds.1

end Direct300.S3081
