import Direct300.Schedule

namespace Direct300.S3788

def slice : Slice := ⟨13521438429, 13524843197, 44093836688, 44105481698, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212798 := by decide +kernel

def plan : Schedule 13521438429 13524843197 44093836688 44105481698 :=
  .leaf slice bounds.1

end Direct300.S3788
