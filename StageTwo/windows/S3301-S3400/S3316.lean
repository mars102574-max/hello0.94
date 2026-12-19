import Direct300.Schedule

namespace Direct300.S3316

def slice : Slice := ⟨11909719653, 11913144646, 38597392241, 38609037248, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 214063 := by decide +kernel

def plan : Schedule 11909719653 11913144646 38597392241 38609037248 :=
  .leaf slice bounds.1

end Direct300.S3316
