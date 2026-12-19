import Direct300.Schedule

namespace Direct300.S3730

def slice : Slice := ⟨13323893251, 13327300352, 43418426143, 43430071153, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212944 := by decide +kernel

def plan : Schedule 13323893251 13327300352 43418426143 43430071153 :=
  .leaf slice bounds.1

end Direct300.S3730
